import LeanSVM.Verify.OfferCallFrame

/-!
# What a write leaves as it was (for the parts of the proof about `OfferCall`)

`Fixed.keep`: `Fixed` survives every write into the data of accounts and into the changing words of the frame.
-/
set_option autoImplicit false
namespace LeanSVM.Verify.OfferCall.Rep
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.PassedWalk (Window Table DataRegion data_bounds header_span header_apart)
open LeanSVM.Verify.OfferCall.OfferCall

/-! ## Reads of the same bytes -/

/-- The `k` bytes at `p` are the same in both states. -/
def Same (s s' : SvmState) (p : Ptr) (k : Nat) : Prop := ∀ y : Ptr, inSpanNat p k y → s'.mem y = s.mem y

variable {s s' : SvmState} {p : Ptr}

theorem Same.word (e : Same s s' p 8) (fit : p.toNat + 8 ≤ 2 ^ 64) : s'.readU64 p = s.readU64 p :=
  readU64_eq_of_mem_agree fit e

theorem Same.pubkey (e : Same s s' p 32) (fit : p.toNat + 32 ≤ 2 ^ 64) : readPubkey s' p = readPubkey s p :=
  readPubkey_eq_of_memEqRange fit fun y at_ => e y ⟨at_.1, at_.2⟩

theorem Same.bytes {k : Nat} (e : Same s s' p k) (fit : p.toNat + k ≤ 2 ^ 64) :
    readByteArray s' p k = readByteArray s p k := by
  refine ext_read (by simp only [readByteArray_size]) fun i lt => ?_
  rw [readByteArray_size] at lt
  rw [byteArrayRead_readByteArray _ _ _ _ lt, byteArrayRead_readByteArray _ _ _ _ lt]
  have at_ : (p + UInt64.ofNat i).toNat = p.toNat + i := u64_add_ofNat_toNat_noWrap (by omega)
  exact e _ ⟨by omega, by omega⟩

theorem Same.window {T : ByteArray} (e : Same s s' p T.size) (w : Window s p T) : Window s' p T :=
  ⟨w.fit, (e.bytes (Nat.le_of_lt w.fit)).trans w.held⟩

theorem Same.value {β : Type} [InMemory β] (e : Same s s' p (InMemory.bytes β))
    (fit : p.toNat + InMemory.bytes β < 2 ^ 64) : InMemory.read s' p = (InMemory.read s p : β) :=
  InMemory.read_local _ _ _ fit fun y lo hi => e y ⟨lo, hi⟩

/-! ## The slots -/

variable {n : Nat} {len : UInt64} {la lr lm ll : Nat} {α M P L A γ σ o ρ τ φ π μ κ : Type}
  [InMemory α] [InMemory σ] [InMemory γ]
  (h : OfferCall n len la lr lm ll α M P L A γ σ o ρ τ φ π μ κ)
  {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  (C : Ctx n c ms sg ix pid)

theorem mark_iff (acc : AccountView) (err : UInt64) (dup : Bool) (s : SvmState) :
    AccountView.requireNonDup acc err s = (if dup then .err err s else .ok () s) ↔
      (s.readU8 acc == ABI.nonDupMarker) = !dup := by
  have run : AccountView.requireNonDup acc err s = SolanaM.require (s.readU8 acc == ABI.nonDupMarker) err s := rfl
  rw [run]
  unfold SolanaM.require
  cases (s.readU8 acc == ABI.nonDupMarker) with
  | false => cases dup with
    | false => simp [SolanaM.fail]
    | true => simp [SolanaM.fail]
  | true => cases dup with
    | false => simp [SolanaM.pure]
    | true => simp [SolanaM.pure]

/-- The bytes at `p` are above the stack and in no account's data. -/
def Clear (p : Ptr) (k : Nat) : Prop :=
  p.toNat + k < 2 ^ 64 ∧ ∀ y : Ptr, inSpanNat p k y → STACK_MEM_HI.toNat ≤ y.toNat ∧ ¬ DataRegion C.b y

/-- The words of the frame that the set-up writes and nothing changes later. -/
def Settled (y : Ptr) : Prop :=
  (C.run.toNat ≤ y.toNat ∧ y.toNat < C.run.toNat + 24) ∨
  (C.run.toNat + 40 ≤ y.toNat ∧ y.toNat < C.run.toNat + 48) ∨
  (C.run.toNat + 64 ≤ y.toNat ∧ y.toNat < C.run.toNat + 96) ∨
  (C.run.toNat + zeroAt h ≤ y.toNat ∧ y.toNat < C.run.toNat + zeroAt h + lr)

/-- Between `s` and `s'` only account data and the changing words of the frame are written. -/
structure Keeps (s s' : SvmState) : Prop where
  settled : ∀ y, Settled h C y → s'.mem y = s.mem y
  above : ∀ y : Ptr, STACK_MEM_HI.toNat ≤ y.toNat → ¬ DataRegion C.b y → s'.mem y = s.mem y

variable {h C} {room : Nat}

omit [InMemory α] [InMemory σ] [InMemory γ] in
theorem Fixed.top (F : Fixed h C room s) : C.run.toNat + zeroAt h + lr ≤ STACK_MEM_HI.toNat ∧ 384 ≤ zeroAt h := by
  have := F.onStack
  unfold stackSize at this
  refine ⟨by omega, ?_⟩
  unfold zeroAt
  omega

theorem stack_small : STACK_MEM_HI.toNat < 2 ^ 63 := by decide

omit [InMemory α] [InMemory σ] [InMemory γ] in
/-- An address in the frame. -/
theorem Fixed.at_ (F : Fixed h C room s) (k : Nat) (lt : k ≤ 384) :
    (C.run + UInt64.ofNat k).toNat = C.run.toNat + k := by
  have := F.top
  have := stack_small
  exact u64_add_ofNat_toNat_noWrap (by omega)

omit [InMemory α] [InMemory σ] [InMemory γ] in
theorem Keeps.clear (K : Keeps h C s s') {k : Nat} (clear : Clear C p k) : Same s s' p k :=
  fun y at_ => K.above y (clear.2 y at_).1 (clear.2 y at_).2

omit [InMemory α] [InMemory σ] [InMemory γ] in
theorem Keeps.word (K : Keeps h C s s') (F : Fixed h C room s) (k : Nat)
    (which : k + 8 ≤ 24 ∨ k = 40 ∨ (64 ≤ k ∧ k + 8 ≤ 96)) :
    s'.readU64 (C.run + UInt64.ofNat k) = s.readU64 (C.run + UInt64.ofNat k) := by
  have start := F.at_ k (by omega)
  have := F.top
  have := stack_small
  refine Same.word (fun y at_ => K.settled y ?_) (by omega)
  unfold inSpanNat at at_
  unfold Settled
  omega

omit [InMemory α] [InMemory σ] [InMemory γ] in
/-- The record of a passed account that is no duplicate, before its data. -/
theorem Fixed.header (F : Fixed h C room s) {q : Nat} (lt : q < C.x.rest.length) (once : C.x.rest[q].dup = false) :
    Clear C (C.b.slotPtr (n + q)) 88 := by
  have full := ((F.passed q lt).2 once).1
  have span := header_span (b := C.b) full
  refine ⟨span.2, fun y at_ => ⟨Nat.le_trans (stackHi_le_of_accLo span.1) at_.1,
    header_apart (b := C.b) full y at_.1 at_.2⟩⟩

omit [InMemory α] [InMemory σ] [InMemory γ] in
/-- The record of a declared account, before its data. -/
theorem Fixed.declHeader (F : Fixed h C room s) (a : Fin n) : Clear C (C.b.slotPtr (C.decl a)) 88 := by
  have full := F.static.declFull a
  have span := header_span (b := C.b) full
  exact ⟨span.2, fun y at_ => ⟨Nat.le_trans (stackHi_le_of_accLo span.1) at_.1,
    header_apart (b := C.b) full y at_.1 at_.2⟩⟩

/-- A key lies in its record. -/
theorem Clear.key (clear : Clear C p 88) : Clear C (AccountView.keyPtr p) 32 := by
  have at8 : (AccountView.keyPtr p).toNat = p.toNat + 8 :=
    u64_add_toNat_noWrap (Nat.lt_of_le_of_lt
      (Nat.add_le_add_left (show (8 : UInt64).toNat ≤ 88 by decide) _) clear.1)
  have := clear.1
  refine ⟨by omega, fun y at_ => clear.2 y ?_⟩
  unfold inSpanNat at at_ ⊢
  omega

omit [InMemory α] [InMemory σ] [InMemory γ] in
/-- `Fixed` survives writes into account data and into the changing words of the frame. A duplicate has no header
of its own to look at, so its marker is a premise. -/
theorem Fixed.keep (F : Fixed h C room s) (few : h.reads.backRefs.length ≤ 4) (K : Keeps h C s s')
    (dups : ∀ q (lt : q < C.x.rest.length), C.x.rest[q].dup = true →
      s'.mem (C.b.slotPtr (n + q)) = s.mem (C.b.slotPtr (n + q))) :
    Fixed h C room s' := by
  have top := F.top
  have small := stack_small
  -- the marker of every passed account
  have marker : ∀ q, q < C.x.rest.length → s'.readU8 (C.b.slotPtr (n + q)) = s.readU8 (C.b.slotPtr (n + q)) := by
    intro q lt
    cases once : C.x.rest[q].dup with
    | true => exact dups q lt once
    | false => exact K.clear (F.header lt once) _ ⟨Nat.le_refl _, by omega⟩
  refine ⟨F.onStack, F.passed, fun q lt once => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, F.static, ?_, ?_, F.ixRoom⟩
  · exact ((K.clear (F.header lt once).key).pubkey (Nat.le_of_lt (F.header lt once).key.1)).trans (F.keys q lt once)
  · intro q lt err
    refine (mark_iff ..).mpr ?_
    rw [marker q lt]
    exact (mark_iff ..).mp (F.mark q lt err)
  · intro q lt
    have before := (nextCursor_ok_iff ..).mp (F.next q lt)
    refine (nextCursor_ok_iff ..).mpr ⟨rfl, before.2.trans ?_⟩
    rw [marker q lt]
    have is := (mark_iff ..).mp (F.mark q lt 0)
    cases once : C.x.rest[q].dup with
    | true => simp only [is, once, Bool.not_true, Bool.false_eq_true, ite_false]
    | false =>
      have clear := F.header lt once
      have at80 : (C.b.slotPtr (n + q) + ABI.accDataLenOffset).toNat = (C.b.slotPtr (n + q)).toNat + 80 :=
        u64_add_toNat_noWrap (Nat.lt_of_le_of_lt
          (Nat.add_le_add_left (show (80 : UInt64).toNat ≤ 88 by decide) _) clear.1)
      rw [Same.word (s := s) (s' := s') (p := C.b.slotPtr (n + q) + ABI.accDataLenOffset) (fun y at_ =>
        K.clear clear y (by
            unfold inSpanNat at at_ ⊢
            omega)) (by
                have := clear.1
                omega)]
  · exact (K.word F 0 (by omega)).trans F.pidWord
  · exact (K.word F 8 (by omega)).trans F.answers
  · exact (K.word F 16 (by omega)).trans F.count
  · exact (K.word F 40 (by omega)).trans F.ixWord
  · intro j lt
    rw [K.word F _ (by omega)]
    exact F.pointers j lt
  · intro a
    have clear := (F.declHeader a).key
    exact ((K.clear clear).pubkey (Nat.le_of_lt clear.1)).trans (F.declKeys a)
  · refine Eq.trans (Same.bytes (fun y at_ => K.settled y ?_) ?_) F.zero
    · have start : (C.run + UInt64.ofNat (zeroAt h)).toNat = C.run.toNat + zeroAt h :=
        u64_add_ofNat_toNat_noWrap (by omega)
      unfold inSpanNat at at_
      unfold Settled
      omega
    · rw [u64_add_ofNat_toNat_noWrap (by omega)]
      omega
  · have clear : Clear C C.ixPtr C.x.ix.size := ⟨F.static.ixFit, F.static.ixClear⟩
    exact (K.clear clear).window F.ix
  · have clear : Clear C C.pidPtr 32 := ⟨F.static.pidFit, F.static.pidClear⟩
    exact ((K.clear clear).pubkey (Nat.le_of_lt clear.1)).trans F.pid

/-! ## Writes into one account, and the state in the frame -/

/-- `s'` differs from `s` in memory only, and there only in the data of account `j` and in the state. -/
structure Wrote (σ : Type) [InMemory σ] (C : Ctx n c ms sg ix pid) (j : Fin ms.length) (s s' : SvmState) : Prop where
  same : s' = { s with mem := s'.mem }
  mem : ∀ y : Ptr, ¬ inSpanNat (C.b.dataPtr j) (C.b.acct j).data.size y →
    ¬ inSpanNat (C.run + 192) (InMemory.bytes σ) y → s'.mem y = s.mem y

variable {j : Fin ms.length}

omit [InMemory α] [InMemory γ] in
theorem Fixed.inState (F : Fixed h C room s) (few : InMemory.bytes σ ≤ 96) {y : Ptr}
    (at_ : inSpanNat (C.run + 192) (InMemory.bytes σ) y) :
    C.run.toNat + 192 ≤ y.toNat ∧ y.toNat < C.run.toNat + 288 := by
  have start : (C.run + 192).toNat = C.run.toNat + 192 := F.at_ 192 (by omega)
  unfold inSpanNat at at_
  omega

omit [InMemory α] [InMemory γ] in
/-- What lies in the frame outside the state stays. -/
theorem Wrote.frame (W : Wrote σ C j s s') (F : Fixed h C room s) (few : InMemory.bytes σ ≤ 96)
    (full : C.b.nonDup j = true) {y : Ptr} (low : y.toNat < STACK_MEM_HI.toNat)
    (apart : y.toNat < C.run.toNat + 192 ∨ C.run.toNat + 288 ≤ y.toNat) : s'.mem y = s.mem y := by
  have above := (data_bounds (b := C.b) full).1
  refine W.mem y (fun at_ => ?_) (fun at_ => ?_)
  · unfold inSpanNat at at_
    omega
  · have := F.inState few at_
    omega

omit [InMemory α] [InMemory γ] in
theorem Wrote.keeps (W : Wrote σ C j s s') (F : Fixed h C room s) (few : InMemory.bytes σ ≤ 96)
    (full : C.b.nonDup j = true) : Keeps h C s s' := by
  have top := F.top
  refine ⟨fun y at_ => W.frame F few full ?_ ?_, fun y high no => W.mem y (fun at_ => no ⟨j, full, at_⟩) fun at_ => ?_⟩
  · unfold Settled at at_
    omega
  · unfold Settled at at_
    omega
  · have := F.inState few at_
    omega

omit [InMemory α] [InMemory γ] in
/-- Another account's data stays, also what a call added to it. -/
theorem Wrote.other (W : Wrote σ C j s s') (F : Fixed h C room s) (few : InMemory.bytes σ ≤ 96)
    (full : C.b.nonDup j = true) {i : Fin ms.length} (ne : i ≠ j) (full' : C.b.nonDup i = true) {T : ByteArray}
    (grown : T.size ≤ (C.b.acct i).data.size + 10240) (w : Window s (C.b.dataPtr i) T) :
    Window s' (C.b.dataPtr i) T := by
  have top := F.top
  have above := (data_bounds (b := C.b) full').1
  have apart := C.b.disj_data ne full' full
  have room (l : Fin ms.length) (once : C.b.nonDup l = true) :
      (UInt64.ofNat (C.b.acct l).data.size + ABI.maxPermittedDataIncrease).toNat = (C.b.acct l).data.size + 10240 := by
    have lim := (C.b.slot_info once).2.1
    change (C.b.slotPtr l.val).toNat + 88 + (C.b.acct l).data.size + 10240 < 2 ^ 64 at lim
    have small : (UInt64.ofNat (C.b.acct l).data.size).toNat = (C.b.acct l).data.size :=
      UInt64.toNat_ofNat_of_lt' (show _ < 2 ^ 64 by omega)
    rw [u64_add_toNat_noWrap, small]
    · rfl
    · rw [small]
      change _ + 10240 < 2 ^ 64
      omega
  unfold spansDisjoint at apart
  rw [room i full', room j full] at apart
  refine Same.window (fun y at_ => W.mem y (fun inJ => ?_) fun inState => ?_) w
  · unfold inSpanNat at at_ inJ
    omega
  · have := F.inState few inState
    unfold inSpanNat at at_
    omega

/-! ## `Rep` after a write into a table -/

variable {y : Query.Inputs (Fin n)} {base : SvmState} {a : α} {g : γ} {d d' : Done σ}

theorem Ctx.decl_ne {a a' : Fin n} (ne : a ≠ a') : C.decl a ≠ C.decl a' :=
  fun e => ne (Fin.ext (Fin.mk.inj e))

theorem Ctx.passed_ne (a : Fin n) (q : Nat) (lt : q < C.x.rest.length) : C.passed q lt ≠ C.decl a := fun e => by
  have : n + q = a.val := congrArg Fin.val e
  omega

theorem Rep.wrote (R : Rep h C room y base s a g d) (F : Fits h room)
    (W : Wrote σ C j s s') (which : j = C.decl h.reads.taker.acc ∨ j = C.decl h.reads.maker.acc)
    (markets : d'.markets = d.markets) (used : d'.used = d.used)
    (state : InMemory.read s' (C.run + 192) = d'.state)
    (taker : Holds C s' (C.decl h.reads.taker.acc) d'.taker) (maker : Holds C s' (C.decl h.reads.maker.acc) d'.maker)
    (sizes : d'.taker.size = d.taker.size ∧ d'.maker.size = d.maker.size) :
    Rep h C room y base s' a g d' := by
  have fixed := R.fixed
  have top := fixed.top
  have small := stack_small
  have full : C.b.nonDup j = true := by
    rcases which with rfl | rfl
    · exact R.taker.1
    · exact R.maker.1
  have once (q : Nat) (lt : q < C.x.rest.length) : ¬ C.x.rest[q].dup = true := by
    rw [R.full q lt]
    exact Bool.false_ne_true
  have keeps := W.keeps fixed F.state full
  -- a value in the frame outside the state
  have value (k size : Nat) (le : k + size ≤ 192 ∨ (288 ≤ k ∧ k + size ≤ 384)) :
      Same s s' (C.run + UInt64.ofNat k) size ∧ (C.run + UInt64.ofNat k).toNat + size < 2 ^ 64 := by
    have start := fixed.at_ k (by omega)
    refine ⟨fun y at_ => W.frame fixed F.state full ?_ ?_, by omega⟩
    · unfold inSpanNat at at_
      omega
    · unfold inSpanNat at at_
      omega
  have now : ∀ e, marketNow d' e = marketNow d e := fun e => by
      unfold marketNow
      rw [markets]
  have other : ∀ a : Fin n, a ≠ h.reads.taker.acc → a ≠ h.reads.maker.acc → C.decl a ≠ j := by
    intro a one two
    rcases which with rfl | rfl
    · exact Ctx.decl_ne one
    · exact Ctx.decl_ne two
  refine ⟨?_, R.full, R.nodup, R.sized, R.answerGrown, ?_, used ▸ R.few, ?_, state, ?_, taker, maker, ?_,
    fun q lt single => ?_, fun e mem => ?_, ?_, ?_⟩
  · exact fixed.keep F.backRefs keeps (fun q lt dup => absurd dup (once q lt))
  · have := value 32 8 (by omega)
    exact (this.1.word (Nat.le_of_lt this.2)).trans (used ▸ R.used)
  · have := value 96 (InMemory.bytes α) (by
        have := F.read
        omega)
    exact (this.1.value this.2).trans R.read
  · have := value 288 (InMemory.bytes γ) (by
        have := F.answer
        omega)
    exact (this.1.value this.2).trans R.answer
  · rw [sizes.1, sizes.2]
    exact R.sizes
  · have was := R.markets q lt single
    have there := (fixed.passed q lt).2 single
    refine ⟨was.1, now _ ▸ W.other fixed F.state full ?_ was.1 ?_ was.2⟩
    · rcases which with rfl | rfl
      · exact Ctx.passed_ne _ q lt
      · exact Ctx.passed_ne _ q lt
    · rw [(R.kept _ (List.getElem_mem lt)).1, there.2]
      omega
  · rw [now]
    exact R.kept e mem
  · exact fun some => W.other fixed F.state full
      (other _ (Ne.symm (F.tables.2 some).1) (Ne.symm (F.tables.2 some).2))
      (fixed.static.declFull _) R.answerGrown (R.records some)
  · refine ⟨by rw [W.same, R.only.same], fun y high far => (W.mem y (fun at_ => ?_) fun at_ => ?_).trans
      (R.only.mem y high far)⟩
    · have := far j (which.imp_right Or.inl)
      unfold inSpanNat at at_
      omega
    · have := fixed.inState F.state at_
      omega

end LeanSVM.Verify.OfferCall.Rep
