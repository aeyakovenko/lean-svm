import LeanSVM.Verify.OfferCallRun
import LeanSVM.Verify.PassedWalkWrite
import LeanSVM.Verify.TypedRecordLemmas
import LeanSVM.Verify.DslCreateRecordChain

/-!
# The position tables of an `OfferCall` in memory

Everything here is about one table whose account data `d` is at `head` (`Window s head d`), so it does not depend on
how a pass keeps its values. `findAt` is `find`, `findFree` is the first record not in use, `placeAt` is `place`, and
words written into one record change that record only.
-/
set_option autoImplicit false
namespace LeanSVM.Verify.OfferCall
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.DslLifecycle
open LeanSVM.Verify.PassedWalk (Table Window findId layout)
open LeanSVM.Verify.OfferCall.OfferCall (recAt record inUse put)
open LeanSVM.Verify.TypedRecord (store store_size read8_in read8_out read64_out)

/-- What the layout of a table must satisfy. All fields are decidable. -/
structure Shape {n : Nat} (t : Table n) : Prop where
  size : t.size.toNat < 65536
  used : t.used.toNat + 1 ≤ t.size.toNat
  id : t.id.toNat + 8 ≤ t.size.toNat
  key : t.key.toNat + 32 ≤ t.size.toNat
  usedId : t.used.toNat < t.id.toNat ∨ t.id.toNat + 8 ≤ t.used.toNat
  usedKey : t.used.toNat < t.key.toNat ∨ t.key.toNat + 32 ≤ t.used.toNat
  idKey : t.id.toNat + 8 ≤ t.key.toNat ∨ t.key.toNat + 32 ≤ t.id.toNat

variable {n : Nat}

/-- Every record lies in the account data. -/
def Inside (t : Table n) (d : ByteArray) : Prop := t.first.toNat + t.count.toNat * t.size.toNat ≤ d.size

theorem rec_le {t : Table n} {d : ByteArray} (h : Inside t d) {j : Nat} (lt : j < t.count.toNat) :
    recAt t j + t.size.toNat ≤ d.size := by
  have := Nat.mul_le_mul_right t.size.toNat (show j + 1 ≤ t.count.toNat by omega)
  rw [Nat.add_one_mul] at this
  unfold Inside at h
  unfold recAt
  omega

/-- Two records do not overlap. -/
theorem rec_apart (t : Table n) {j k : Nat} (ne : j ≠ k) :
    recAt t j + t.size.toNat ≤ recAt t k ∨ recAt t k + t.size.toNat ≤ recAt t j := by
  unfold recAt
  rcases Nat.lt_or_gt_of_ne ne with lt | gt
  · left
    have := Nat.mul_le_mul_right t.size.toNat (show j + 1 ≤ k from lt)
    rw [Nat.add_one_mul] at this
    omega
  · right
    have := Nat.mul_le_mul_right t.size.toNat (show k + 1 ≤ j from gt)
    rw [Nat.add_one_mul] at this
    omega

theorem record_ptr (t : Table n) (head : Ptr) (j : UInt64) :
    head + t.first + j * t.size = head + UInt64.ofNat (recAt t j.toNat) := by
  simp only [recAt, UInt64.ofNat_add, UInt64.ofNat_mul, UInt64.ofNat_toNat, UInt64.add_assoc]

/-! ## Bytes of account data -/

theorem read_set (a : ByteArray) (o i : Nat) (v : UInt8) (lt : i < a.size) :
    byteArrayRead (a.set! o v) i = if o = i then v else byteArrayRead a i := by
  have size : (a.set! o v).size = a.size := by
    show (a.data.set! o v).size = a.data.size
    simp
  simp only [byteArrayRead, size, lt, dite_true]
  show (a.data.set! o v)[i]'(by simpa using lt) = _
  simp only [Array.set!_eq_setIfInBounds]
  rw [Array.getElem_setIfInBounds]
  rfl

@[simp] theorem size_set (a : ByteArray) (o : Nat) (v : UInt8) : (a.set! o v).size = a.size := by
  show (a.data.set! o v).size = a.data.size
  simp

theorem ext_read {a b : ByteArray} (size : a.size = b.size)
    (same : ∀ i, i < a.size → byteArrayRead a i = byteArrayRead b i) : a = b :=
  byteArray_ext_of_read_eq size same

theorem store_store (a : ByteArray) (o p : Nat) (v w : UInt64) (apart : o + 8 ≤ p ∨ p + 8 ≤ o)
    (first : o + 8 ≤ a.size) (second : p + 8 ≤ a.size) :
    store (store a o v) p w = store (store a p w) o v := by
  refine ext_read (by simp) fun i lt => ?_
  by_cases inP : p ≤ i ∧ i < p + 8
  · rw [read8_in _ _ _ _ ⟨inP.1, inP.2, by simpa using second⟩, read8_out _ o _ _ (by omega),
      read8_in _ _ _ _ ⟨inP.1, inP.2, second⟩]
  · by_cases inO : o ≤ i ∧ i < o + 8
    · rw [read8_out _ p _ _ (by omega), read8_in _ _ _ _ ⟨inO.1, inO.2, first⟩,
        read8_in _ _ _ _ ⟨inO.1, inO.2, by simpa using first⟩]
    · rw [read8_out _ p _ _ (by omega), read8_out _ o _ _ (by omega), read8_out _ o _ _ (by omega),
        read8_out _ p _ _ (by omega)]

theorem set_store (a : ByteArray) (o p : Nat) (v : UInt8) (w : UInt64) (apart : o < p ∨ p + 8 ≤ o)
    (second : p + 8 ≤ a.size) : (store a p w).set! o v = store (a.set! o v) p w := by
  refine ext_read (by simp) fun i lt => ?_
  have lt' : i < a.size := by simpa using lt
  rw [read_set _ _ _ _ (by simpa using lt')]
  by_cases inP : p ≤ i ∧ i < p + 8
  · rw [ite_eq_right (by omega), read8_in _ _ _ _ ⟨inP.1, inP.2, second⟩,
      read8_in _ _ _ _ ⟨inP.1, inP.2, by simpa using second⟩]
  · rw [read8_out _ p _ _ (by omega), read8_out _ p _ _ (by omega), read_set _ _ _ _ lt']

/-! ## Stores into an account's data -/

variable {s : SvmState} {head : Ptr} {d : ByteArray}

theorem window_byte (w : Window s head d) (off : Nat) (lt : off < d.size) (v : UInt8) :
    Window (s.writeU8 (head + UInt64.ofNat off) v) head (d.set! off v) := by
  have fit := w.fit
  refine ⟨by simpa using fit, ?_⟩
  refine ext_read (by rw [readByteArray_size]) fun i hi => ?_
  rw [readByteArray_size, size_set] at hi
  rw [byteArrayRead_readByteArray _ _ _ _ (by simpa using hi), read_set _ _ _ _ hi]
  show (if head + UInt64.ofNat i == head + UInt64.ofNat off then v else s.mem (head + UInt64.ofNat i)) = _
  have same : (head + UInt64.ofNat i = head + UInt64.ofNat off) ↔ off = i := by
    constructor
    · intro eq
      have := congrArg UInt64.toNat eq
      rw [w.toNat_at i (by omega), w.toNat_at off (by omega)] at this
      omega
    · intro eq
      rw [eq]
  by_cases at_ : off = i
  · simp [at_]
  · simp only [beq_iff_eq, same, at_, ite_false, w.byte i hi]

theorem window_word (w : Window s head d) (off : Nat) (le : off + 8 ≤ d.size) (v : UInt64) :
    Window (s.writeU64 (head + UInt64.ofNat off) v) head (store d off v) := by
  have fit := w.fit
  have val : (UInt64.ofNat off).toNat = off := UInt64.toNat_ofNat_of_lt' (by
      change off < 2 ^ 64
      omega)
  have written := DslCreateRecord.writeWords_read (p := head) [(UInt64.ofNat off, v)] s d fit
    (fun f m => by
      rw [List.mem_singleton] at m
      subst m
      simpa [val] using le) w.held
  refine ⟨by simpa using fit, ?_⟩
  rw [store_size]
  refine written.trans ?_
  show patch d (UInt64.ofNat off).toNat (u64ToLeBytes v) = _
  rw [val]
  rfl

/-- A byte or word stored inside `[at_, at_ + size)` leaves the rest of the memory. -/
theorem byte_outside (s : SvmState) (a x : Ptr) (size off : Nat) (lt : off < size) (small : a.toNat + size < 2 ^ 64)
    (v : UInt8) (out : ¬ inSpanNat a size x) : (s.writeU8 (a + UInt64.ofNat off) v).mem x = s.mem x := by
  show (if x == a + UInt64.ofNat off then v else s.mem x) = s.mem x
  have val : (a + UInt64.ofNat off).toNat = a.toNat + off := u64_add_ofNat_toNat_noWrap (by omega)
  have ne : x ≠ a + UInt64.ofNat off := by
    intro eq
    subst eq
    exact out ⟨by omega, by omega⟩
  simp [ne]

theorem word_outside (s : SvmState) (a x : Ptr) (size off : Nat) (le : off + 8 ≤ size) (small : a.toNat + size < 2 ^ 64)
    (v : UInt64) (out : ¬ inSpanNat a size x) : (s.writeU64 (a + UInt64.ofNat off) v).mem x = s.mem x := by
  have val : (UInt64.ofNat off).toNat = off := UInt64.toNat_ofNat_of_lt' (by
      change off < 2 ^ 64
      omega)
  exact DslCreateRecord.writeWords_outside small out [(UInt64.ofNat off, v)] s (fun f m => by
    rw [List.mem_singleton] at m
    subst m
    simpa [val] using le)

/-! ## Finding a record -/

theorem findFree_run {t : Table n} (w : Window s head d) (holds : Inside t d) (z : Shape t) :
    findFree (head + t.first) t.size t.used t.count 0 s =
      .ok (match (List.range t.count.toNat).find? (fun j => !inUse t d j) with
        | some j => UInt64.ofNat j
        | none => t.count) s := by
  have all : ∀ (k : Nat) (i : UInt64), t.count.toNat - i.toNat = k →
      findFree (head + t.first) t.size t.used t.count i s =
        .ok (match ((List.range t.count.toNat).drop i.toNat).find? (fun j => !inUse t d j) with
          | some j => UInt64.ofNat j
          | none => t.count) s := by
    intro k
    induction k with
    | zero =>
      intro i hk
      have done : i ≥ t.count := UInt64.le_iff_toNat_le.mpr (by omega)
      rw [findFree]
      simp only [done, dite_eq_left]
      rw [List.drop_eq_nil_of_le (by
          simp
          omega)]
      rfl
    | succ k ih =>
      intro i hk
      have more : ¬ i ≥ t.count := fun h => by
          have := UInt64.le_iff_toNat_le.mp h
          omega
      have lt : i.toNat < t.count.toNat := by omega
      have step : (i + 1).toNat = i.toNat + 1 := by
        have := t.count.toNat_lt
        rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
      have rest := ih (i + 1) (by omega)
      rw [step] at rest
      have inside := rec_le holds lt
      have used := z.used
      have load : loadU8 (head + t.first + i * t.size) t.used s =
          .ok (byteArrayRead d (recAt t i.toNat + t.used.toNat)) s := by
        have at_ : head + t.first + i * t.size + t.used =
            head + UInt64.ofNat (recAt t i.toNat + t.used.toNat) := by
          rw [record_ptr, UInt64.ofNat_add (recAt t i.toNat), UInt64.ofNat_toNat, UInt64.add_assoc]
        rw [(TxForward.fwd_loadU8 _ _ s).run]
        simp only [SvmState.readU8, at_, w.byte _ (show recAt t i.toNat + t.used.toNat < d.size by omega)]
      rw [findFree, dite_eq_right more, List.drop_eq_getElem_cons (by simpa using lt), List.getElem_range,
        List.find?_cons]
      rw [CheckedDispatch.bind_ok load]
      unfold inUse at rest ⊢
      by_cases free : byteArrayRead d (recAt t i.toNat + t.used.toNat) = 0
      · simp only [free, beq_self_eq_true, ↓reduceIte, bne_self_eq_false, Bool.not_false,
          UInt64.ofNat_toNat]
        rfl
      · have a : (byteArrayRead d (recAt t i.toNat + t.used.toNat) == 0) = false := by simpa using free
        have b : (!(byteArrayRead d (recAt t i.toNat + t.used.toNat) != 0)) = false := by simp [bne, a]
        simp only [a, b, Bool.false_eq_true, ↓reduceIte]
        exact rest
  simpa using all _ 0 rfl

variable {len : UInt64} {la lr lm ll : Nat} {α M P L A γ σ o ρ τ φ π μ κ : Type}
  (h : OfferCall n len la lr lm ll α M P L A γ σ o ρ τ φ π μ κ)

/-- `findAt` is `find`, with `count` for "none". -/
theorem findAt_run {t : Table n} (w : Window s head d) (holds : Inside t d) (z : Shape t) (id : UInt64)
    {acc : AccountView} {key : Pubkey} (keyAt : readPubkey s (AccountView.keyPtr acc) = key) :
    findAt h t (head + t.first) id acc s =
      match h.find t d id key with
      | .ok (some j) => .ok (UInt64.ofNat j) s
      | .ok none => .ok t.count s
      | .error e => .err e s := by
  have found := PassedWalk.findId_table t w holds z.size z.used z.id id
  unfold findAt OfferCall.find inUse recAt
  rw [CheckedDispatch.bind_ok found]
  cases search : (List.range t.count.toNat).find? (fun j =>
      byteArrayRead d (t.first.toNat + j * t.size.toNat + t.used.toNat) != 0 &&
        byteArrayReadU64 d (t.first.toNat + j * t.size.toNat + t.id.toNat) == id) with
  | none =>
    have no : ¬ t.count < t.count := fun x => by
        have := UInt64.lt_iff_toNat_lt.mp x
        omega
    simp only [no, ↓reduceIte]
    rfl
  | some j =>
    have lt : j < t.count.toNat := List.mem_range.mp (List.mem_of_find?_eq_some search)
    have small : j < 2 ^ 64 := Nat.lt_trans lt t.count.toNat_lt
    have val : (UInt64.ofNat j).toNat = j := UInt64.toNat_ofNat_of_lt' small
    have less : UInt64.ofNat j < t.count := UInt64.lt_iff_toNat_lt.mpr (by omega)
    have inside := rec_le holds lt
    have key' := z.key
    have at_ : head + t.first + UInt64.ofNat j * t.size + t.key =
        head + UInt64.ofNat (recAt t j + t.key.toNat) := by
      rw [record_ptr, val, UInt64.ofNat_add (recAt t j), UInt64.ofNat_toNat, UInt64.add_assoc]
    have held : readPubkey s (head + t.first + UInt64.ofNat j * t.size + t.key) =
        byteArrayReadPubkey d (recAt t j + t.key.toNat) := by
      rw [at_, w.pubkey _ (by omega)]
    simp only [less, ↓reduceIte]
    rw [CheckedDispatch.bind_ok (TxForward.fwd_pubkeyEq _ _ s).run, held, keyAt]
    unfold recAt
    by_cases same : byteArrayReadPubkey d (t.first.toNat + j * t.size.toNat + t.key.toNat) = key
    · simp only [same, decide_true, PassedWalk.key_beq, ↓reduceIte]
      rw [CheckedDispatch.bind_ok (TxForward.fwd_require true _ s rfl).run]
      rfl
    · simp only [same, decide_false, PassedWalk.key_beq, Bool.false_eq_true, ↓reduceIte]
      rfl

private theorem off_val {p : UInt64} {at_ : Nat} (small : p.toNat + at_ < 2 ^ 64) :
    (p + UInt64.ofNat at_).toNat = at_ + p.toNat := by
  rw [u64_add_ofNat_toNat_noWrap small, Nat.add_comm]

theorem apply_at_cons (d : ByteArray) (at_ : Nat) (off v : UInt64) (rest : Contract.Words)
    (small : off.toNat + at_ < 2 ^ 64) :
    applyWordsBytes d (((off, v) :: rest).map fun p => (p.1 + UInt64.ofNat at_, p.2)) =
      applyWordsBytes (store d (at_ + off.toNat) v) (rest.map fun p => (p.1 + UInt64.ofNat at_, p.2)) := by
  change applyWordsBytes (store d (off + UInt64.ofNat at_).toNat v) _ = _
  rw [off_val small]

/-! ## Taking a record -/

theorem find_lt {t : Table n} {d : ByteArray} {id : UInt64} {key : Pubkey} {j : Nat}
    (found : h.find t d id key = .ok (some j)) : j < t.count.toNat := by
  unfold OfferCall.find at found
  cases search : (List.range t.count.toNat).find? (fun j =>
      inUse t d j && byteArrayReadU64 d (recAt t j + t.id.toNat) == id) with
  | none =>
    rw [search] at found
    cases found
  | some k =>
    rw [search] at found
    have lt := List.mem_range.mp (List.mem_of_find?_eq_some search)
    dsimp only at found
    split at found
    all_goals cases found
    exact lt

/-- A word of bytes that are those of `v`. -/
theorem read64_of_bytes (K : ByteArray) (o : Nat) (v : UInt64)
    (same : ∀ i, i < 8 → byteArrayRead K (o + i) = (v >>> UInt64.ofNat (8 * i)).toUInt8) :
    byteArrayReadU64 K o = v := by
  let P : ByteArray := ⟨Array.replicate (o + 8) 0⟩
  have size : P.size = o + 8 := Array.size_replicate ..
  have stored : byteArrayReadU64 (store P o v) o = v := Contract.byteArrayReadU64_patch_u64 (by omega)
  have bytes : ∀ i, i < 8 → byteArrayRead K (o + i) = byteArrayRead (store P o v) (o + i) := fun i lt => by
    rw [same i lt, read8_in P o (o + i) v ⟨by omega, by omega, by omega⟩, Nat.add_sub_cancel_left]
  refine Eq.trans ?_ stored
  unfold byteArrayReadU64 byteArrayReadU32
  simp only [Nat.add_assoc, Nat.reduceAdd]
  rw [show byteArrayRead K o = byteArrayRead (store P o v) o from bytes 0 (by omega),
    bytes 1 (by omega), bytes 2 (by omega), bytes 3 (by omega), bytes 4 (by omega), bytes 5 (by omega),
    bytes 6 (by omega), bytes 7 (by omega)]

/-- The four words `place` takes from a key. -/
theorem key_words (key : Pubkey) :
    let K : ByteArray := ⟨(pubkeyToBytes key).toArray⟩
    byteArrayReadU64 K 0 = key.w0 ∧ byteArrayReadU64 K 8 = key.w1 ∧ byteArrayReadU64 K 16 = key.w2 ∧
      byteArrayReadU64 K 24 = key.w3 := by
  refine ⟨read64_of_bytes _ _ _ fun i lt => ?_, read64_of_bytes _ _ _ fun i lt => ?_,
    read64_of_bytes _ _ _ fun i lt => ?_, read64_of_bytes _ _ _ fun i lt => ?_⟩
  all_goals
    match i, lt with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

theorem put_one (d : ByteArray) (at_ : Nat) (off v : UInt64) (small : off.toNat + at_ < 2 ^ 64) :
    put d at_ (.put off v .nil) = store d (at_ + off.toNat) v :=
  apply_at_cons d at_ off v [] small

/-- A new record's bytes, in the order the compiled code writes them: used byte, id, key. -/
def newRecord (t : Table n) (d : ByteArray) (a : Nat) (id : UInt64) (key : Pubkey) : ByteArray :=
  store (store (store (store (store (d.set! (a + t.used.toNat) 1) (a + t.id.toNat) id) (a + t.key.toNat) key.w0)
    (a + (t.key.toNat + 8)) key.w1) (a + (t.key.toNat + 16)) key.w2) (a + (t.key.toNat + 24)) key.w3

/-- `place` writes the key, then the id, then the used byte: the same bytes. -/
theorem new_record {t : Table n} {d : ByteArray} (z : Shape t) {a : Nat}
    (inside : a + t.size.toNat ≤ d.size ∧ d.size < 2 ^ 64) (id : UInt64) (key : Pubkey) :
    (put ((List.range 4).foldl (fun d k => put d (a + t.key.toNat)
        (.put (UInt64.ofNat (8 * k)) (byteArrayReadU64 ⟨(pubkeyToBytes key).toArray⟩ (8 * k)) .nil)) d)
      (a + t.id.toNat) (.put 0 id .nil)).set! (a + t.used.toNat) 1 = newRecord t d a id key := by
  obtain ⟨inside, fit⟩ := inside
  have used := z.used
  have idIn := z.id
  have keyIn := z.key
  have words := key_words key
  have put4 : (List.range 4).foldl (fun d k => put d (a + t.key.toNat)
      (.put (UInt64.ofNat (8 * k)) (byteArrayReadU64 ⟨(pubkeyToBytes key).toArray⟩ (8 * k)) .nil)) d =
      store (store (store (store d (a + t.key.toNat) key.w0) (a + (t.key.toNat + 8)) key.w1)
        (a + (t.key.toNat + 16)) key.w2) (a + (t.key.toNat + 24)) key.w3 := by
    have := z.size
    rw [show List.range 4 = [0, 1, 2, 3] from rfl]
    simp only [List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.mul_one, Nat.reduceMul]
    rw [words.1, words.2.1, words.2.2.1, words.2.2.2,
      put_one _ _ _ _ (by
          rw [UInt64.toNat_ofNat']
          omega),
      put_one _ _ _ _ (by
          rw [UInt64.toNat_ofNat']
          omega),
      put_one _ _ _ _ (by
          rw [UInt64.toNat_ofNat']
          omega),
      put_one _ _ _ _ (by
          rw [UInt64.toNat_ofNat']
          omega)]
    simp only [UInt64.toNat_ofNat', Nat.reducePow, Nat.reduceMod, Nat.add_zero, Nat.add_assoc]
  rw [put4, put_one _ _ _ _ (by
      rw [show (0 : UInt64).toNat = 0 from rfl]
      omega),
    show (0 : UInt64).toNat = 0 from rfl]
  simp only [Nat.add_zero]
  have same : (store (store (store (store (store d (a + t.key.toNat) key.w0)
      (a + (t.key.toNat + 8)) key.w1) (a + (t.key.toNat + 16)) key.w2) (a + (t.key.toNat + 24)) key.w3)
      (a + t.id.toNat) id).set! (a + t.used.toNat) 1 = newRecord t d a id key := by
    unfold newRecord
    have uk := z.usedKey
    have ui := z.usedId
    have ik := z.idKey
    rw [set_store _ _ _ _ _ (by omega) (by
        (try simp)
        omega),
      set_store _ _ _ _ _ (by omega) (by
          (try simp)
          omega), set_store _ _ _ _ _ (by omega) (by
              (try simp)
              omega),
      set_store _ _ _ _ _ (by omega) (by
          (try simp)
          omega), set_store _ _ _ _ _ (by omega) (by
              (try simp)
              omega)]
    change _ = store (store (store (store (store (d.set! (a + t.used.toNat) 1) (a + t.id.toNat) id)
      (a + t.key.toNat) key.w0) (a + (t.key.toNat + 8)) key.w1) (a + (t.key.toNat + 16)) key.w2)
      (a + (t.key.toNat + 24)) key.w3
    have size1 : (d.set! (a + t.used.toNat) 1).size = d.size := size_set ..
    generalize d.set! (a + t.used.toNat) 1 = d1 at size1 ⊢
    rw [store_store d1 (a + t.id.toNat) (a + t.key.toNat) id key.w0 (by omega) (by omega) (by omega),
      store_store (store d1 (a + t.key.toNat) key.w0) (a + t.id.toNat) (a + (t.key.toNat + 8)) id key.w1
        (by omega) (by
            simp
            omega) (by
                simp
                omega),
      store_store (store (store d1 (a + t.key.toNat) key.w0) (a + (t.key.toNat + 8)) key.w1)
        (a + t.id.toNat) (a + (t.key.toNat + 16)) id key.w2 (by omega) (by
            simp
            omega) (by
                simp
                omega),
      store_store (store (store (store d1 (a + t.key.toNat) key.w0) (a + (t.key.toNat + 8)) key.w1)
        (a + (t.key.toNat + 16)) key.w2) (a + t.id.toNat) (a + (t.key.toNat + 24)) id key.w3
        (by omega) (by
            simp
            omega) (by
                simp
                omega)]
  exact same

theorem newRecord_size (t : Table n) (d : ByteArray) (a : Nat) (id : UInt64) (key : Pubkey) :
    (newRecord t d a id key).size = d.size := by
  simp only [newRecord, store_size, size_set]

/-- What `place` returns: a record of the table that is in use, with this id and key. Outside that record the data
stay, byte for byte. -/
theorem place_ok {t : Table n} {d d' : ByteArray} (holds : Inside t d) (z : Shape t) (small : d.size < 2 ^ 64)
    {id : UInt64} {key : Pubkey} {j : Nat} (placed : h.place t d id key = .ok (j, d')) :
    j < t.count.toNat ∧ d'.size = d.size ∧ inUse t d' j = true ∧
      byteArrayReadU64 d' (recAt t j + t.id.toNat) = id ∧
      byteArrayReadPubkey d' (recAt t j + t.key.toNat) = key ∧
      ∀ i, i < d.size → i < recAt t j ∨ recAt t j + t.size.toNat ≤ i → byteArrayRead d' i = byteArrayRead d i := by
  unfold OfferCall.place at placed
  cases looked : h.find t d id key with
  | error e =>
    rw [looked] at placed
    cases placed
  | ok at? =>
    rw [looked] at placed
    cases at? with
    | some k =>
      cases placed
      have lt := find_lt h looked
      unfold OfferCall.find at looked
      cases search : (List.range t.count.toNat).find? (fun j =>
          inUse t d j && byteArrayReadU64 d (recAt t j + t.id.toNat) == id) with
      | none =>
        rw [search] at looked
        cases looked
      | some m =>
        rw [search] at looked
        have was := List.find?_some search
        simp only [Bool.and_eq_true, beq_iff_eq] at was
        dsimp only at looked
        split at looked
        · next same =>
          cases looked
          exact ⟨lt, rfl, was.1, was.2, by simpa only [PassedWalk.key_beq, decide_eq_true_eq] using same,
            fun _ _ _ => rfl⟩
        · cases looked
    | none =>
      simp only [Bind.bind, Except.bind] at placed
      cases search : (List.range t.count.toNat).find? (fun j => !inUse t d j) with
      | none =>
        rw [search] at placed
        cases placed
      | some f =>
        rw [search] at placed
        have lt : f < t.count.toNat := List.mem_range.mp (List.mem_of_find?_eq_some search)
        have inside := rec_le holds lt
        have new := new_record z (d := d) (a := recAt t f) ⟨inside, small⟩ id key
        have same : d' = newRecord t d (recAt t f) id key ∧ j = f := by
          cases placed
          exact ⟨new, rfl⟩
        obtain ⟨rfl, rfl⟩ := same
        have used := z.used
        have idIn := z.id
        have keyIn := z.key
        have uk := z.usedKey
        have ui := z.usedId
        have ik := z.idKey
        refine ⟨lt, newRecord_size .., ?_, ?_, ?_, fun i hi out => ?_⟩
        · unfold inUse newRecord
          rw [read8_out _ _ _ _ (by omega), read8_out _ _ _ _ (by omega), read8_out _ _ _ _ (by omega),
            read8_out _ _ _ _ (by omega), read8_out _ _ _ _ (by omega), read_set _ _ _ _ (by omega), ite_eq_left rfl]
          rfl
        · unfold newRecord
          rw [read64_out _ _ _ _ (by omega), read64_out _ _ _ _ (by omega), read64_out _ _ _ _ (by omega),
            read64_out _ _ _ _ (by omega)]
          exact Contract.byteArrayReadU64_patch_u64 (by
              rw [size_set]
              omega)
        · unfold byteArrayReadPubkey newRecord
          simp only [Nat.add_assoc]
          congr 1
          · rw [read64_out _ _ _ _ (by omega), read64_out _ _ _ _ (by omega), read64_out _ _ _ _ (by omega)]
            exact Contract.byteArrayReadU64_patch_u64 (by
                simp only [store_size, size_set]
                omega)
          · rw [read64_out _ _ _ _ (by omega), read64_out _ _ _ _ (by omega)]
            exact Contract.byteArrayReadU64_patch_u64 (by
                simp only [store_size, size_set]
                omega)
          · rw [read64_out _ _ _ _ (by omega)]
            exact Contract.byteArrayReadU64_patch_u64 (by
                simp only [store_size, size_set]
                omega)
          · exact Contract.byteArrayReadU64_patch_u64 (by
              simp only [store_size, size_set]
              omega)
        · unfold newRecord
          rw [read8_out _ _ _ _ (by omega), read8_out _ _ _ _ (by omega), read8_out _ _ _ _ (by omega),
            read8_out _ _ _ _ (by omega), read8_out _ _ _ _ (by omega), read_set _ _ _ _ hi,
            ite_eq_right (by omega)]

theorem put_size (d : ByteArray) (at_ : Nat) (ws : LeanSVM.Writes) : (put d at_ ws).size = d.size :=
  applyWordsBytes_size ..

/-- `placeAt` is `place`: it returns the record, and the account data become the new data. Only that record changes. -/
theorem placeAt_run {t : Table n} (w : Window s head d) (holds : Inside t d) (z : Shape t) (id : UInt64)
    {acc : AccountView} {key : Pubkey} (keyAt : readPubkey s (AccountView.keyPtr acc) = key)
    (keyFit : (AccountView.keyPtr acc).toNat + 32 < 2 ^ 64)
    (apart : ∀ x, inSpanNat (AccountView.keyPtr acc) 32 x → ¬ inSpanNat head d.size x) :
    match h.place t d id key with
    | .error e => placeAt h t (head + t.first) id acc s = .err e s
    | .ok (j, d') => j < t.count.toNat ∧ ∃ s',
        placeAt h t (head + t.first) id acc s = .ok (head + UInt64.ofNat (recAt t j)) s' ∧ Window s' head d' ∧
        s' = { s with mem := s'.mem } ∧
        ∀ x, ¬ inSpanNat (head + UInt64.ofNat (recAt t j)) t.size.toNat x → s'.mem x = s.mem x := by
  have found := findAt_run h w holds z id keyAt
  unfold OfferCall.place
  cases looked : h.find t d id key with
  | error e =>
    rw [looked] at found
    show placeAt h t (head + t.first) id acc s = .err e s
    unfold placeAt
    simp only [Bind.bind, SolanaM.bind, found]
  | ok at? =>
    rw [looked] at found
    cases at? with
    | some j =>
      have lt := find_lt h looked
      have val : (UInt64.ofNat j).toNat = j := UInt64.toNat_ofNat_of_lt' (Nat.lt_trans lt t.count.toNat_lt)
      have less : UInt64.ofNat j < t.count := UInt64.lt_iff_toNat_lt.mpr (by omega)
      refine ⟨lt, s, ?_, w, rfl, fun _ _ => rfl⟩
      unfold placeAt
      rw [CheckedDispatch.bind_ok found]
      simp only [less, ↓reduceIte, record_ptr, val]
      rfl
    | none =>
      have no : ¬ t.count < t.count := fun x => by
          have := UInt64.lt_iff_toNat_lt.mp x
          omega
      have free := findFree_run w holds z
      simp only [Bind.bind, Except.bind]
      cases search : (List.range t.count.toNat).find? (fun j => !inUse t d j) with
      | none =>
        rw [search] at free
        dsimp only at free ⊢
        unfold placeAt
        rw [CheckedDispatch.bind_ok found]
        simp only [no, ↓reduceIte]
        rw [CheckedDispatch.bind_ok free]
        simp only [no, decide_false]
        rfl
      | some f =>
        rw [search] at free
        dsimp only at free ⊢
        have lt : f < t.count.toNat := List.mem_range.mp (List.mem_of_find?_eq_some search)
        have val : (UInt64.ofNat f).toNat = f := UInt64.toNat_ofNat_of_lt' (Nat.lt_trans lt t.count.toNat_lt)
        have less : UInt64.ofNat f < t.count := UInt64.lt_iff_toNat_lt.mpr (by omega)
        refine ⟨lt, ?_⟩
        have inside := rec_le holds lt
        have fit := w.fit
        have used := z.used
        have idIn := z.id
        have keyIn := z.key
        -- the record, as an address
        generalize at_def : recAt t f = a at inside ⊢
        have start : (head + UInt64.ofNat a).toNat = head.toNat + a := w.toNat_at a (by omega)
        have small : (head + UInt64.ofNat a).toNat + t.size.toNat < 2 ^ 64 := by omega
        have field : ∀ off : UInt64, head + UInt64.ofNat a + off = head + UInt64.ofNat (a + off.toNat) :=
          fun off => by rw [UInt64.ofNat_add a, UInt64.ofNat_toNat, UInt64.add_assoc]
        have keyOff : ∀ k : UInt64, k.toNat ≤ 24 → (t.key + k).toNat = t.key.toNat + k.toNat := fun k le => by
          have := z.size
          rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
        have k8 := keyOff 8 (by decide)
        have k16 := keyOff 16 (by decide)
        have k24 := keyOff 24 (by decide)
        rw [show (8 : UInt64).toNat = 8 from rfl] at k8
        rw [show (16 : UInt64).toNat = 16 from rfl] at k16
        rw [show (24 : UInt64).toNat = 24 from rfl] at k24
        -- the six stores, and what each leaves
        let s1 := s.writeU8 (head + UInt64.ofNat (a + t.used.toNat)) 1
        let s2 := s1.writeU64 (head + UInt64.ofNat (a + t.id.toNat)) id
        let s3 := s2.writeU64 (head + UInt64.ofNat (a + t.key.toNat)) key.w0
        let s4 := s3.writeU64 (head + UInt64.ofNat (a + (t.key.toNat + 8))) key.w1
        let s5 := s4.writeU64 (head + UInt64.ofNat (a + (t.key.toNat + 16))) key.w2
        let s6 := s5.writeU64 (head + UInt64.ofNat (a + (t.key.toNat + 24))) key.w3
        let d1 := d.set! (a + t.used.toNat) 1
        let d2 := store d1 (a + t.id.toNat) id
        let d3 := store d2 (a + t.key.toNat) key.w0
        let d4 := store d3 (a + (t.key.toNat + 8)) key.w1
        let d5 := store d4 (a + (t.key.toNat + 16)) key.w2
        let d6 := store d5 (a + (t.key.toNat + 24)) key.w3
        have w1 : Window s1 head d1 := window_byte w _ (by omega) _
        have w2 : Window s2 head d2 := window_word w1 _ (by
            simp [d1]
            omega) _
        have w3 : Window s3 head d3 := window_word w2 _ (by
            simp [d2, d1]
            omega) _
        have w4 : Window s4 head d4 := window_word w3 _ (by
            simp [d3, d2, d1]
            omega) _
        have w5 : Window s5 head d5 := window_word w4 _ (by
            simp [d4, d3, d2, d1]
            omega) _
        have w6 : Window s6 head d6 := window_word w5 _ (by
            simp [d5, d4, d3, d2, d1]
            omega) _
        have out : ∀ x, ¬ inSpanNat (head + UInt64.ofNat a) t.size.toNat x →
            s1.mem x = s.mem x ∧ s2.mem x = s.mem x ∧ s3.mem x = s.mem x ∧ s4.mem x = s.mem x ∧
              s5.mem x = s.mem x ∧ s6.mem x = s.mem x := by
          intro x hx
          have word : ∀ (st : SvmState) (off : Nat) (v : UInt64), off + 8 ≤ t.size.toNat →
              (st.writeU64 (head + UInt64.ofNat (a + off)) v).mem x = st.mem x := fun st off v le => by
            rw [show head + UInt64.ofNat (a + off) = head + UInt64.ofNat a + UInt64.ofNat off by
              rw [UInt64.ofNat_add, UInt64.add_assoc]]
            exact word_outside st _ x _ _ le small v hx
          have h1 : s1.mem x = s.mem x := by
            show (s.writeU8 (head + UInt64.ofNat (a + t.used.toNat)) 1).mem x = _
            rw [show head + UInt64.ofNat (a + t.used.toNat) =
                head + UInt64.ofNat a + UInt64.ofNat t.used.toNat by rw [UInt64.ofNat_add, UInt64.add_assoc]]
            exact byte_outside s _ x _ _ (by omega) small 1 hx
          have h2 : s2.mem x = s.mem x := (word s1 _ _ idIn).trans h1
          have h3 : s3.mem x = s.mem x := (word s2 _ _ (by omega)).trans h2
          have h4 : s4.mem x = s.mem x := (word s3 _ _ (by omega)).trans h3
          have h5 : s5.mem x = s.mem x := (word s4 _ _ (by omega)).trans h4
          exact ⟨h1, h2, h3, h4, h5, (word s5 _ _ (by omega)).trans h5⟩
        -- the key stays where it is read from
        have keyHeld : Window s (AccountView.keyPtr acc) (readByteArray s (AccountView.keyPtr acc) 32) :=
          ⟨by
              rw [readByteArray_size]
              exact keyFit, by rw [readByteArray_size]⟩
        have keyStays : ∀ st : SvmState,
            (∀ x, ¬ inSpanNat (head + UInt64.ofNat a) t.size.toNat x → st.mem x = s.mem x) →
            ∀ k : Nat, k + 8 ≤ 32 → st.readU64 (AccountView.keyPtr acc + UInt64.ofNat k) =
              s.readU64 (AccountView.keyPtr acc + UInt64.ofNat k) := by
          intro st same k le
          have held : Window st (AccountView.keyPtr acc) (readByteArray s (AccountView.keyPtr acc) 32) := by
            refine ⟨keyHeld.fit, ?_⟩
            refine ext_read (by simp only [readByteArray_size]) fun i lt => ?_
            simp only [readByteArray_size] at lt
            rw [byteArrayRead_readByteArray _ _ _ _ (by simpa only [readByteArray_size] using lt),
              byteArrayRead_readByteArray _ _ _ _ (by simpa only [readByteArray_size] using lt)]
            refine same _ fun hit => apart (AccountView.keyPtr acc + UInt64.ofNat i) ?_ ?_
            · have := keyHeld.toNat_at i (by
                rw [readByteArray_size]
                omega)
              exact ⟨by omega, by omega⟩
            · unfold inSpanNat at hit ⊢
              exact ⟨by omega, by omega⟩
          rw [held.word k (by simpa only [readByteArray_size] using le),
            keyHeld.word k (by simpa only [readByteArray_size] using le)]
        have words : s.readU64 (AccountView.keyPtr acc + UInt64.ofNat 0) = key.w0 ∧
            s.readU64 (AccountView.keyPtr acc + UInt64.ofNat 8) = key.w1 ∧
            s.readU64 (AccountView.keyPtr acc + UInt64.ofNat 16) = key.w2 ∧
            s.readU64 (AccountView.keyPtr acc + UInt64.ofNat 24) = key.w3 := by
          rw [← keyAt, show AccountView.keyPtr acc + UInt64.ofNat 0 = AccountView.keyPtr acc from
            UInt64.add_zero _]
          exact ⟨rfl, rfl, rfl, rfl⟩
        have load : ∀ (st : SvmState) (k : UInt64), loadU64 (AccountView.keyPtr acc) k st =
            .ok (st.readU64 (AccountView.keyPtr acc + k)) st := fun st k => (TxForward.fwd_loadU64 _ _ st).run
        have l0 : loadU64 (AccountView.keyPtr acc) 0 s2 = .ok key.w0 s2 := by
          rw [load]
          exact congrArg (fun v => SvmStep.ok v s2)
            ((keyStays s2 (fun x hx => (out x hx).2.1) 0 (by omega)).trans words.1)
        have l1 : loadU64 (AccountView.keyPtr acc) 8 s3 = .ok key.w1 s3 := by
          rw [load]
          exact congrArg (fun v => SvmStep.ok v s3)
            ((keyStays s3 (fun x hx => (out x hx).2.2.1) 8 (by omega)).trans words.2.1)
        have l2 : loadU64 (AccountView.keyPtr acc) 16 s4 = .ok key.w2 s4 := by
          rw [load]
          exact congrArg (fun v => SvmStep.ok v s4)
            ((keyStays s4 (fun x hx => (out x hx).2.2.2.1) 16 (by omega)).trans words.2.2.1)
        have l3 : loadU64 (AccountView.keyPtr acc) 24 s5 = .ok key.w3 s5 := by
          rw [load]
          exact congrArg (fun v => SvmStep.ok v s5)
            ((keyStays s5 (fun x hx => (out x hx).2.2.2.2.1) 24 (by omega)).trans words.2.2.2)
        have st0 : storeU8 (head + UInt64.ofNat a) t.used 1 s = .ok () s1 := by
          rw [(TxForward.fwd_storeU8 _ _ _ s).run, field]
        have st : ∀ (st : SvmState) (off v : UInt64), a + off.toNat + 8 ≤ d.size →
            storeU64 (head + UInt64.ofNat a) off v st =
              .ok () (st.writeU64 (head + UInt64.ofNat (a + off.toNat)) v) := fun st off v le => by
          rw [(TxForward.fwd_storeU64 _ _ _ st (by
            rw [field, w.toNat_at _ (by omega)]
            omega)).run, field]
        refine ⟨s6, ?_, ?_, rfl, fun x hx => (out x hx).2.2.2.2.2⟩
        · unfold placeAt
          rw [CheckedDispatch.bind_ok found]
          simp only [no, ↓reduceIte]
          rw [CheckedDispatch.bind_ok free]
          rw [CheckedDispatch.bind_ok (TxForward.fwd_require (decide (UInt64.ofNat f < t.count)) _ s
            (decide_eq_true less)).run]
          rw [record_ptr, val, at_def]
          rw [CheckedDispatch.bind_ok st0, CheckedDispatch.bind_ok (st s1 _ _ (by omega)),
            CheckedDispatch.bind_ok l0, CheckedDispatch.bind_ok (st s2 _ _ (by omega)),
            CheckedDispatch.bind_ok l1, CheckedDispatch.bind_ok (st s3 _ _ (by omega))]
          rw [k8, CheckedDispatch.bind_ok l2, CheckedDispatch.bind_ok (st s4 _ _ (by omega)), k16,
            CheckedDispatch.bind_ok l3, CheckedDispatch.bind_ok (st s5 _ _ (by omega)), k24]
          rfl
        · rw [new_record z (a := a) ⟨inside, by omega⟩ id key]
          exact w6

/-! ## Writing words into one record -/

/-- The words go to their places in record `j`. -/
theorem window_put {t : Table n} (w : Window s head d) (holds : Inside t d) {j : Nat} (lt : j < t.count.toNat)
    (ws : LeanSVM.Writes) (fits : Contract.Fits t.size.toNat ws.words) :
    Window (Contract.writeWords (head + UInt64.ofNat (recAt t j)) s ws.words) head (put d (recAt t j) ws) ∧
      ∀ x, ¬ inSpanNat (head + UInt64.ofNat (recAt t j)) t.size.toNat x →
        (Contract.writeWords (head + UInt64.ofNat (recAt t j)) s ws.words).mem x = s.mem x := by
  have inside := rec_le holds lt
  have fit := w.fit
  have start := w.toNat_at (recAt t j) (by omega)
  have outside : ∀ x, ¬ inSpanNat (head + UInt64.ofNat (recAt t j)) t.size.toNat x →
      (Contract.writeWords (head + UInt64.ofNat (recAt t j)) s ws.words).mem x = s.mem x :=
    fun x hx => DslCreateRecord.writeWords_outside (by omega) hx ws.words s fits
  refine ⟨?_, outside⟩
  have size : (put d (recAt t j) ws).size = d.size := by
      unfold put
      rw [applyWordsBytes_size]
  refine ⟨by
      rw [size]
      exact fit, ?_⟩
  rw [size]
  have shifted : ∀ (fs : Contract.Words) (st : SvmState), Contract.writeWords (head + UInt64.ofNat (recAt t j)) st fs =
      Contract.writeWords head st (fs.map fun p => (p.1 + UInt64.ofNat (recAt t j), p.2)) := by
    intro fs
    induction fs with
    | nil => exact fun _ => rfl
    | cons p _ ih =>
      intro st
      have at_ : head + UInt64.ofNat (recAt t j) + p.1 = head + (p.1 + UInt64.ofNat (recAt t j)) := by
        rw [UInt64.add_assoc, UInt64.add_comm (UInt64.ofNat (recAt t j))]
      show Contract.writeWords _ (st.writeU64 (head + UInt64.ofNat (recAt t j) + p.1) p.2) _ = _
      rw [at_]
      exact ih _
  rw [shifted]
  exact DslCreateRecord.writeWords_read _ s d fit
    (PassedWalk.fits_shift fits inside (by omega)) w.held

theorem extract_size {d : ByteArray} {a k : Nat} (le : a + k ≤ d.size) : (d.extract a (a + k)).size = k := by
  rw [ByteArray.size_extract]
  omega

theorem read_extract {d : ByteArray} {a k i : Nat} (le : a + k ≤ d.size) (lt : i < k) :
    byteArrayRead (d.extract a (a + k)) i = byteArrayRead d (a + i) := by
  have x : i < (d.extract a (a + k)).size := by
      rw [extract_size le]
      exact lt
  have y : a + i < d.size := by omega
  simp only [byteArrayRead, x, y, dite_true, ByteArray.getElem_extract]

/-- A word stored inside a slice. -/
theorem extract_store_in {d : ByteArray} {a k off : Nat} (le : a + k ≤ d.size) (inside : off + 8 ≤ k) (v : UInt64) :
    (store d (a + off) v).extract a (a + k) = store (d.extract a (a + k)) off v := by
  have le' : a + k ≤ (store d (a + off) v).size := by simpa using le
  refine ext_read (by rw [extract_size le', store_size, extract_size le]) fun i lt => ?_
  rw [extract_size le'] at lt
  rw [read_extract le' lt]
  by_cases hit : off ≤ i ∧ i < off + 8
  · rw [read8_in _ _ _ _ ⟨by omega, by omega, by omega⟩,
      read8_in _ _ _ _ ⟨hit.1, hit.2, by
          rw [extract_size le]
          exact inside⟩,
      show a + i - (a + off) = i - off by omega]
  · rw [read8_out _ _ _ _ (by omega), read8_out _ _ _ _ (by omega), read_extract le lt]

/-- A word stored outside a slice. -/
theorem extract_store_out {d : ByteArray} {a k o : Nat} (le : a + k ≤ d.size) (out : o + 8 ≤ a ∨ a + k ≤ o)
    (v : UInt64) : (store d o v).extract a (a + k) = d.extract a (a + k) := by
  have le' : a + k ≤ (store d o v).size := by simpa using le
  refine ext_read (by rw [extract_size le', extract_size le]) fun i lt => ?_
  rw [extract_size le'] at lt
  rw [read_extract le' lt, read_extract le lt, read8_out _ _ _ _ (by omega)]

/-- What the record was, with the words written into it. -/
theorem record_put {t : Table n} {d : ByteArray} (holds : Inside t d) {j : Nat} (lt : j < t.count.toNat)
    (small : d.size < 2 ^ 64) (ws : LeanSVM.Writes) (fits : Contract.Fits t.size.toNat ws.words) :
    record t (put d (recAt t j) ws) j = put (record t d j) 0 ws := by
  have inside := rec_le holds lt
  unfold record put
  clear holds lt
  generalize recAt t j = a at inside ⊢
  generalize t.size.toNat = k at inside fits ⊢
  generalize ws.words = fs at fits ⊢
  induction fs generalizing d with
  | nil => rfl
  | cons f rest ih =>
    obtain ⟨off, v⟩ := f
    have here : off.toNat + 8 ≤ k := fits (off, v) List.mem_cons_self
    rw [apply_at_cons _ _ _ _ _ (by omega), apply_at_cons _ _ _ _ _ (by
        have := off.toNat_lt
        omega),
      Nat.zero_add, ← extract_store_in inside here]
    exact ih (d := store d (a + off.toNat) v) (by simpa using small) (by simpa using inside)
      (fun f m => fits f (List.mem_cons_of_mem _ m))

/-- The other records stay. -/
theorem record_put_other {t : Table n} {d : ByteArray} (holds : Inside t d) {j k : Nat} (lt : j < t.count.toNat)
    (other : k < t.count.toNat) (ne : j ≠ k) (small : d.size < 2 ^ 64) (ws : LeanSVM.Writes)
    (fits : Contract.Fits t.size.toNat ws.words) : record t (put d (recAt t j) ws) k = record t d k := by
  have insideJ := rec_le holds lt
  have insideK := rec_le holds other
  have apart := rec_apart t ne
  unfold record put
  clear holds lt other
  generalize recAt t j = a at insideJ apart ⊢
  generalize recAt t k = b at insideK apart ⊢
  generalize t.size.toNat = size at insideJ insideK apart fits ⊢
  generalize ws.words = fs at fits ⊢
  induction fs generalizing d with
  | nil => rfl
  | cons f rest ih =>
    obtain ⟨off, v⟩ := f
    have here : off.toNat + 8 ≤ size := fits (off, v) List.mem_cons_self
    rw [apply_at_cons _ _ _ _ _ (by omega),
      ih (d := store d (a + off.toNat) v) (by simpa using small) (by simpa using insideJ)
        (by simpa using insideK) (fun f m => fits f (List.mem_cons_of_mem _ m))]
    exact extract_store_out insideK (by omega) v

end LeanSVM.Verify.OfferCall
