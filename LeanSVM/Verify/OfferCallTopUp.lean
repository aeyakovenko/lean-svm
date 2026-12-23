import LeanSVM.Verify.OfferCallFrame
import LeanSVM.Verify.PassedWalkBody
import LeanSVM.Verify.PassedWalkPass
import LeanSVM.Verify.PassedWalkRuns

/-!
# The top-ups of an `OfferCall`: the compiled loop is the model's fold

`topOne_run`: one position. It reads the record, computes, writes the record, clears it if it is empty now, and keeps
the state for the next position.
-/
set_option autoImplicit false
namespace LeanSVM.Verify.OfferCall
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.DslLifecycle LeanSVM.Verify.Query
open LeanSVM.Verify.PassedWalk (Table Window emit_run zeroWords_run writeWords_calls View.run_window)
open LeanSVM.Verify.OfferCall.OfferCall (recAt record inUse put topOne topBoth)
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
    refine (read_set _ _ _ _ (by rw [size]; exact lt)).trans ?_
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
    · rw [read8_in _ _ _ _ ⟨here.1, here.2, by rw [put_size]; omega⟩, ite_eq_left (by omega)]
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
      have yes : UInt64.ofNat j < t.count := UInt64.lt_iff_toNat_lt.mpr (by rw [jj]; exact lt)
      have le := rec_le inside lt
      have ptr : head + t.first + UInt64.ofNat j * t.size = head + UInt64.ofNat (recAt t j) := by
        rw [record_ptr, jj]
      have start := w.toNat_at (recAt t j) (by omega)
      have row : Window s (head + UInt64.ofNat (recAt t j)) (record t d j) := w.sub (recAt t j) t.size.toNat le
      have rowSize : (record t d j).size = t.size.toNat := by
        unfold record
        rw [ByteArray.size_extract]
        omega
      have view := View.run_window u.view row (by rw [rowSize, long]; exact Nat.le_refl _)
      have load : InMemory.load (run + 192) s = .ok st s := by rw [InMemory.load_eq, state]
      simp only [Bind.bind, SolanaM.bind, found, yes, ite_true, ptr, view, load, Scalar.valid, Except.bind]
      cases made : (u.compute maker st (u.view.eval (record t d j))).eval with
      | error e => exact ⟨e, s, rfl⟩
      | ok v =>
        obtain ⟨w1, out1⟩ := window_put w inside lt (u.words v) (fits v)
        have size1 := put_size d (recAt t j) (u.words v)
        simp only [result, emit_run]
        -- the rest, once the record is what the model says
        have finish : ∀ (s1 : SvmState) (d1 : ByteArray), Window s1 head d1 → d1.size = d.size →
            s1 = { s with mem := s1.mem } → (∀ y, ¬ inSpanNat head d.size y → s1.mem y = s.mem y) →
            ∃ (r : Unit) (s' : SvmState), InMemory.store (run + 192) (u.next v) s1 = .ok r s' ∧
              Window s' head d1 ∧ d1.size = d.size ∧ InMemory.read s' (run + 192) = u.next v ∧
              TopOnly σ s s' head run d.size := by
          intro s1 d1 w' size same out
          refine ⟨(), _, InMemory.store_eq .., ⟨size ▸ fit, ?_⟩, size,
            InMemory.read_write _ _ _ room, ?_, ?_⟩
          · refine Eq.trans ?_ w'.held
            refine ext_read (by simp only [readByteArray_size]) fun i hi => ?_
            rw [readByteArray_size] at hi
            rw [byteArrayRead_readByteArray _ _ _ _ hi, byteArrayRead_readByteArray _ _ _ _ hi]
            refine InMemory.outside _ _ _ _ room (Or.inr ?_)
            rw [w'.toNat_at i (by omega)]
            omega
          · rw [InMemory.frame, same]
          · exact fun y table stack => (InMemory.outside _ _ _ _ room (by unfold inSpanNat at stack; omega)).trans
              (out y table)
        have outer : ∀ y, ¬ inSpanNat head d.size y → ¬ inSpanNat (head + UInt64.ofNat (recAt t j)) t.size.toNat y := by
          intro y no yes
          unfold inSpanNat at no yes
          omega
        by_cases empty : u.empty v = true
        · obtain ⟨w2, out2⟩ := window_put w1 (by unfold Inside; rw [size1]; exact inside) lt
            (zeroWrites (t.size.toNat / 8)) (zeroWrites_fits (by omega) t.size.toNat_lt)
          have eighth : (t.size >>> 3).toNat = t.size.toNat / 8 := by
            rw [UInt64.toNat_shiftRight]
            exact Nat.shiftRight_eq_div_pow _ 3
          have model := put_zero (put d (recAt t j) (u.words v)) (recAt t j) t.size.toNat (by omega) words (by omega)
          have clear := zeroWords_run (head + UInt64.ofNat (recAt t j)) (t.size >>> 3)
            (Contract.writeWords (head + UInt64.ofNat (recAt t j)) s (u.words v).words)
          rw [eighth] at clear
          rw [model] at w2
          simp only [empty, ite_true, SolanaM.bind, clear]
          refine finish _ _ w2 (by rw [← model, put_size, size1]) ?_ fun y no => ?_
          · refine (writeWords_same ..).trans ?_
            rw [writeWords_same _ (u.words v).words s]
          · exact (out2 y (outer y no)).trans (out1 y (outer y no))
        · simp only [empty, Bool.false_eq_true, ite_false]
          exact finish _ _ w1 size1 (writeWords_same ..) fun y no => out1 y (outer y no)

end LeanSVM.Verify.OfferCall
