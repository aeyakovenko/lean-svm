import LeanSVM.Verify.PassedWalkModel
import LeanSVM.Verify.PassedWalkRun
import LeanSVM.Verify.CommitLift

/-! What the four table loops of `PassedWalkRun` do on a table held in memory. -/
set_option autoImplicit false
namespace LeanSVM.Verify.PassedWalk
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract

/-- The memory at `p` holds the bytes of `T`. -/
structure Window (s : SvmState) (p : Ptr) (T : ByteArray) : Prop where
  fit : p.toNat + T.size < 2 ^ 64
  held : readByteArray s p T.size = T

namespace Window
variable {s : SvmState} {p : Ptr} {T : ByteArray}

theorem byte (h : Window s p T) (off : Nat) (lt : off < T.size)
    : s.mem (p + UInt64.ofNat off) = byteArrayRead T off := by
  conv => rhs; rw [← h.held]
  rw [byteArrayRead_readByteArray _ _ _ _ lt]

theorem word (h : Window s p T) (off : Nat) (le : off + 8 ≤ T.size) :
    s.readU64 (p + UInt64.ofNat off) = byteArrayReadU64 T off := by
  conv => rhs; rw [← h.held]
  rw [byteArrayReadU64_readByteArray _ _ _ _ le (by have := h.fit; omega)]

theorem pubkey (h : Window s p T) (off : Nat) (le : off + 32 ≤ T.size) :
    readPubkey s (p + UInt64.ofNat off) = byteArrayReadPubkey T off := by
  conv => rhs; rw [← h.held]
  rw [byteArrayReadPubkey_readByteArray _ _ _ _ le h.fit]

theorem toNat_at (h : Window s p T) (off : Nat) (le : off ≤ T.size) :
    (p + UInt64.ofNat off).toNat = p.toNat + off := by
  have := h.fit
  exact u64_add_ofNat_toNat_noWrap (by omega)

theorem sub (h : Window s p T) (at_ n : Nat) (le : at_ + n ≤ T.size) :
    Window s (p + UInt64.ofNat at_) (T.extract at_ (at_ + n)) := by
  have size : (T.extract at_ (at_ + n)).size = n := by
    rw [ByteArray.size_extract]
    omega
  have start := h.toNat_at at_ (by omega)
  have := h.fit
  refine ⟨by rw [size, start]; omega, ?_⟩
  rw [size]
  refine byteArray_ext_of_read_eq (by rw [readByteArray_size, size]) fun i lt => ?_
  rw [readByteArray_size] at lt
  rw [byteArrayRead_readByteArray _ _ _ _ lt]
  have read : byteArrayRead (T.extract at_ (at_ + n)) i = byteArrayRead T (at_ + i) := by
    have a : i < (T.extract at_ (at_ + n)).size := by omega
    have b : at_ + i < T.size := by omega
    simp only [byteArrayRead, a, b, dite_true, ByteArray.getElem_extract]
  rw [read, ← h.byte (at_ + i) (by omega), UInt64.ofNat_add, UInt64.add_assoc]

end Window

theorem layout_unpack (size used idOff : UInt64) (a : size.toNat < 65536) (b : used.toNat < 65536)
    (c : idOff.toNat < 65536) :
    layout size used idOff &&& 0xFFFF = size ∧ (layout size used idOff >>> 16) &&& 0xFFFF = used ∧
      layout size used idOff >>> 32 = idOff := by
  have shifted : ∀ (x : UInt64) (k : UInt64), x.toNat < 65536 → k.toNat ≤ 32 →
      (x <<< k).toNat = x.toNat * 2 ^ k.toNat := by
    intro x k hx hk
    rw [UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt (show k.toNat < 64 by omega), Nat.shiftLeft_eq]
    refine Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hx (Nat.two_pow_pos _)) ?_)
    calc 65536 * 2 ^ k.toNat ≤ 65536 * 2 ^ 32 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hk)
      _ ≤ 2 ^ 64 := by decide
  have total : (layout size used idOff).toNat = size.toNat + 2 ^ 16 * (used.toNat + 2 ^ 16 * idOff.toNat) := by
    unfold layout
    rw [UInt64.toNat_or, UInt64.toNat_or, shifted used 16 b (by decide), shifted idOff 32 c (by decide)]
    have low : size.toNat ||| used.toNat * 2 ^ (16 : UInt64).toNat = 2 ^ 16 * used.toNat + size.toNat := by
      rw [show (16 : UInt64).toNat = 16 from rfl, Nat.or_comm, Nat.mul_comm,
        ← Nat.two_pow_add_eq_or_of_lt (i := 16) a]
    rw [low, show (32 : UInt64).toNat = 32 from rfl, Nat.or_comm, Nat.mul_comm idOff.toNat,
      ← Nat.two_pow_add_eq_or_of_lt (i := 32) (by omega)]
    omega
  have mask : ∀ n : Nat, n &&& (0xFFFF : UInt64).toNat = n % 2 ^ 16 :=
    fun n => Nat.and_two_pow_sub_one_eq_mod n 16
  refine ⟨UInt64.toNat_inj.mp ?_, UInt64.toNat_inj.mp ?_, UInt64.toNat_inj.mp ?_⟩
  · rw [UInt64.toNat_and, mask, total]
    omega
  · rw [UInt64.toNat_and, mask, UInt64.toNat_shiftRight, show (16 : UInt64).toNat % 64 = 16 from rfl,
      Nat.shiftRight_eq_div_pow, total]
    omega
  · rw [UInt64.toNat_shiftRight, show (32 : UInt64).toNat % 64 = 32 from rfl, Nat.shiftRight_eq_div_pow, total]
    omega

private theorem next (i count : UInt64) (lt : ¬ i ≥ count) : (i + 1).toNat = i.toNat + 1 := by
  have : i.toNat < count.toNat := Nat.lt_of_not_ge fun h => lt (UInt64.le_iff_toNat_le.mpr h)
  have := count.toNat_lt
  rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]

private theorem drop_range {i count : Nat} (lt : i < count) :
    (List.range count).drop i = i :: (List.range count).drop (i + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa using lt), List.getElem_range]

/-- `findId` on a table held in memory: the first used record with this id, or `count`. -/
theorem findId_table {n : Nat} (t : Table n) {s : SvmState} {head : Ptr} {T : ByteArray} (window : Window s head T)
    (inside : t.first.toNat + t.count.toNat * t.size.toNat ≤ T.size) (size : t.size.toNat < 65536)
    (used : t.used.toNat + 1 ≤ t.size.toNat) (idIn : t.id.toNat + 8 ≤ t.size.toNat) (id : UInt64) :
    findId (head + t.first) t.count (layout t.size t.used t.id) id 0 s =
      .ok (match (List.range t.count.toNat).find? (fun j =>
          byteArrayRead T (t.first.toNat + j * t.size.toNat + t.used.toNat) != 0 &&
            byteArrayReadU64 T (t.first.toNat + j * t.size.toNat + t.id.toNat) == id) with
        | some j => UInt64.ofNat j
        | none => t.count) s := by
  obtain ⟨u1, u2, u3⟩ := layout_unpack t.size t.used t.id size (by omega) (by omega)
  have field : ∀ (i off : UInt64) (width : Nat), i.toNat < t.count.toNat → off.toNat + width ≤ t.size.toNat →
      t.first.toNat + i.toNat * t.size.toNat + off.toNat + width ≤ T.size ∧
        head + t.first + i * t.size + off =
          head + UInt64.ofNat (t.first.toNat + i.toNat * t.size.toNat + off.toNat) := by
    intro i off width lt le
    have := Nat.mul_le_mul_right t.size.toNat (show i.toNat + 1 ≤ t.count.toNat by omega)
    rw [Nat.add_one_mul] at this
    refine ⟨by omega, ?_⟩
    simp only [UInt64.ofNat_add, UInt64.ofNat_mul, UInt64.ofNat_toNat, UInt64.add_assoc]
  have all : ∀ (k : Nat) (i : UInt64), t.count.toNat - i.toNat = k →
      findId (head + t.first) t.count (layout t.size t.used t.id) id i s =
        .ok (match ((List.range t.count.toNat).drop i.toNat).find? (fun j =>
            byteArrayRead T (t.first.toNat + j * t.size.toNat + t.used.toNat) != 0 &&
              byteArrayReadU64 T (t.first.toNat + j * t.size.toNat + t.id.toNat) == id) with
          | some j => UInt64.ofNat j
          | none => t.count) s := by
    intro k
    induction k with
    | zero =>
      intro i hk
      have done : i ≥ t.count := UInt64.le_iff_toNat_le.mpr (by omega)
      rw [findId]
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
      have step := next i t.count more
      have rest := ih (i + 1) (by omega)
      rw [step] at rest
      have usedLoad : loadU8 (head + t.first + i * t.size) t.used s =
          .ok (byteArrayRead T (t.first.toNat + i.toNat * t.size.toNat + t.used.toNat)) s := by
        obtain ⟨fit, at_⟩ := field i t.used 1 lt used
        rw [(TxForward.fwd_loadU8 _ _ s).run]
        simp only [SvmState.readU8, at_, window.byte _
          (show t.first.toNat + i.toNat * t.size.toNat + t.used.toNat < T.size by omega)]
      have idLoad : loadU64 (head + t.first + i * t.size) t.id s =
          .ok (byteArrayReadU64 T (t.first.toNat + i.toNat * t.size.toNat + t.id.toNat)) s := by
        obtain ⟨fit, at_⟩ := field i t.id 8 lt idIn
        rw [(TxForward.fwd_loadU64 _ _ s).run]
        simp only [at_, window.word _ fit]
      rw [findId, dite_eq_right more, drop_range lt, List.find?_cons]
      simp only [u1, u2, u3]
      rw [CheckedDispatch.bind_ok usedLoad]
      cases usedByte : byteArrayRead T (t.first.toNat + i.toNat * t.size.toNat + t.used.toNat) != 0
      · simpa using rest
      · simp only [↓reduceIte, Bool.true_and]
        rw [CheckedDispatch.bind_ok idLoad]
        cases same : byteArrayReadU64 T (t.first.toNat + i.toNat * t.size.toNat + t.id.toNat) == id
        · simpa using rest
        · simp only [↓reduceIte, UInt64.ofNat_toNat]
          rfl
  simpa using all _ 0 rfl

section Table
variable {n : Nat} {len : UInt64} {la lr : Nat} {α γ δ ρ : Type} {w : Walk n len la lr α γ δ ρ}

/-- What the table loops need: the table account's data `T` at `head`, with every record inside it. -/
structure Records (w : Walk n len la lr α γ δ ρ) (s : SvmState) (head : Ptr) (T : ByteArray) : Prop where
  window : Window s head T
  inside : w.table.first.toNat + w.table.count.toNat * w.table.size.toNat ≤ T.size

namespace Records
variable {s : SvmState} {head : Ptr} {T : ByteArray}

theorem rec_le (h : Records w s head T) {j : Nat} (lt : j < w.table.count.toNat) :
    w.recAt j + w.table.size.toNat ≤ T.size := by
  have := Nat.mul_le_mul_right w.table.size.toNat (show j + 1 ≤ w.table.count.toNat by omega)
  have inside := h.inside
  rw [Nat.add_one_mul] at this
  unfold Walk.recAt
  omega

theorem ptr (w : Walk n len la lr α γ δ ρ) (head : Ptr) (i : UInt64) :
    head + w.table.first + i * w.table.size = head + UInt64.ofNat (w.recAt i.toNat) := by
  unfold Walk.recAt
  rw [UInt64.ofNat_add, UInt64.ofNat_mul, UInt64.ofNat_toNat, UInt64.ofNat_toNat, UInt64.ofNat_toNat,
    UInt64.add_assoc]

/-- One byte or word of record `i`. -/
theorem field (h : Records w s head T) (i off : UInt64) (lt : i.toNat < w.table.count.toNat)
    (width : Nat) (le : off.toNat + width ≤ w.table.size.toNat) :
    w.recAt i.toNat + off.toNat + width ≤ T.size ∧
      head + w.table.first + i * w.table.size + off = head + UInt64.ofNat (w.recAt i.toNat + off.toNat) := by
  have := h.rec_le lt
  refine ⟨by omega, ?_⟩
  rw [ptr, UInt64.ofNat_add (w.recAt i.toNat), UInt64.ofNat_toNat, UInt64.add_assoc]

theorem used (h : Records w s head T) (i : UInt64) (lt : i.toNat < w.table.count.toNat)
    (le : w.table.used.toNat + 1 ≤ w.table.size.toNat) :
    loadU8 (head + w.table.first + i * w.table.size) w.table.used s =
      .ok (byteArrayRead T (w.recAt i.toNat + w.table.used.toNat)) s := by
  obtain ⟨fit, at_⟩ := h.field i w.table.used lt 1 le
  rw [(TxForward.fwd_loadU8 _ _ s).run]
  simp only [SvmState.readU8, at_, h.window.byte _ (show w.recAt i.toNat + w.table.used.toNat < T.size by omega)]

theorem id (h : Records w s head T) (i : UInt64) (lt : i.toNat < w.table.count.toNat)
    (le : w.table.id.toNat + 8 ≤ w.table.size.toNat) :
    loadU64 (head + w.table.first + i * w.table.size) w.table.id s =
      .ok (byteArrayReadU64 T (w.recAt i.toNat + w.table.id.toNat)) s := by
  obtain ⟨fit, at_⟩ := h.field i w.table.id lt 8 le
  rw [(TxForward.fwd_loadU64 _ _ s).run]
  simp only [at_, h.window.word _ fit]

end Records

/-- The static sizes the loops over the table use. -/
structure Sizes (w : Walk n len la lr α γ δ ρ) : Prop where
  size : w.table.size.toNat < 65536
  used : w.table.used.toNat + 1 ≤ w.table.size.toNat
  id : w.table.id.toNat + 8 ≤ w.table.size.toNat

theorem Sizes.unpack (z : Sizes w) :
    layout w.table.size w.table.used w.table.id &&& 0xFFFF = w.table.size ∧
      (layout w.table.size w.table.used w.table.id >>> 16) &&& 0xFFFF = w.table.used ∧
      layout w.table.size w.table.used w.table.id >>> 32 = w.table.id := by
  have := z.size; have := z.used; have := z.id
  exact layout_unpack _ _ _ z.size (by omega) (by omega)

theorem countUsed_run (z : Sizes w) {s : SvmState} {head : Ptr} {T : ByteArray} (h : Records w s head T) :
    countUsed (head + w.table.first) w.table.count (layout w.table.size w.table.used w.table.id) 0 0 s =
      .ok (UInt64.ofNat ((List.range w.table.count.toNat).countP (w.inUse T))) s := by
  have all : ∀ (k : Nat) (i acc : UInt64), w.table.count.toNat - i.toNat = k →
      countUsed (head + w.table.first) w.table.count (layout w.table.size w.table.used w.table.id) i acc s =
        .ok (acc + UInt64.ofNat (((List.range w.table.count.toNat).drop i.toNat).countP (w.inUse T))) s := by
    intro k
    induction k with
    | zero =>
      intro i acc hk
      have done : i ≥ w.table.count := UInt64.le_iff_toNat_le.mpr (by omega)
      rw [countUsed]
      simp only [done, dite_eq_left]
      rw [List.drop_eq_nil_of_le (by simp; omega)]
      change SvmStep.ok acc s = _
      simp
    | succ k ih =>
      intro i acc hk
      have more : ¬ i ≥ w.table.count := fun h => by have := UInt64.le_iff_toNat_le.mp h; omega
      have lt : i.toNat < w.table.count.toNat := by omega
      have step := next i w.table.count more
      rw [countUsed, dite_eq_right more, z.unpack.1, z.unpack.2.1]
      rw [CheckedDispatch.bind_ok (h.used i lt z.used), ih _ _ (by omega), step, drop_range lt, List.countP_cons]
      unfold Walk.inUse
      congr 1
      split
      · rw [UInt64.ofNat_add, show UInt64.ofNat 1 = 1 from rfl, UInt64.add_assoc, UInt64.add_comm 1]
      · simp
  simpa using all _ 0 0 rfl

theorem findId_run (z : Sizes w) {s : SvmState} {head : Ptr} {T : ByteArray} (h : Records w s head T)
    (id : UInt64) :
    findId (head + w.table.first) w.table.count (layout w.table.size w.table.used w.table.id) id 0 s =
      .ok (match (List.range w.table.count.toNat).find? (fun j =>
          w.inUse T j && byteArrayReadU64 T (w.recAt j + w.table.id.toNat) == id) with
        | some j => UInt64.ofNat j
        | none => w.table.count) s :=
  findId_table w.table h.window h.inside z.size z.used z.id id

end Table

theorem sumWords_run {s : SvmState} {word size count : UInt64} (value : Nat → Nat)
    (read : ∀ i : UInt64, i.toNat < count.toNat → loadU64 (word + i * size) 0 s =
      .ok (UInt64.ofNat (value i.toNat)) s ∧ value i.toNat < 2 ^ 64) {out : UInt64} {s' : SvmState}
    (run : sumWords word size count 0 0 s = .ok out s') :
    s' = s ∧ out.toNat = ((List.range count.toNat).map value).sum := by
  have all : ∀ (k : Nat) (i acc : UInt64), count.toNat - i.toNat = k → sumWords word size count i acc s = .ok out s' →
      s' = s ∧ out.toNat = acc.toNat + (((List.range count.toNat).drop i.toNat).map value).sum := by
    intro k
    induction k with
    | zero =>
      intro i acc hk run
      have done : i ≥ count := UInt64.le_iff_toNat_le.mpr (by omega)
      rw [sumWords] at run
      simp only [done, dite_eq_left] at run
      cases run
      rw [List.drop_eq_nil_of_le (by simp; omega)]
      simp
    | succ k ih =>
      intro i acc hk run
      have more : ¬ i ≥ count := fun h => by have := UInt64.le_iff_toNat_le.mp h; omega
      have lt : i.toNat < count.toNat := by omega
      have step := next i count more
      obtain ⟨load, small⟩ := read i lt
      rw [sumWords, dite_eq_right more] at run
      obtain ⟨v, s0, loaded, run⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp run
      rw [load] at loaded
      cases loaded
      obtain ⟨sum, s1, add, tail⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp run
      unfold checkedAdd64 at add
      obtain ⟨_, s2, check, ret⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp add
      obtain ⟨enough, same⟩ := (require_ok_iff ..).mp check
      cases ret
      subst same
      obtain ⟨rfl, total⟩ := ih (i + 1) _ (by omega) tail
      refine ⟨rfl, ?_⟩
      have val : (UInt64.ofNat (value i.toNat)).toNat = value i.toNat := UInt64.toNat_ofNat_of_lt' small
      have le := UInt64.le_iff_toNat_le.mp (of_decide_eq_true enough)
      have noWrap : acc.toNat + value i.toNat < 2 ^ 64 := by
        refine Nat.lt_of_not_ge fun big => ?_
        rw [UInt64.toNat_add, val] at le
        have := acc.toNat_lt
        rw [Nat.mod_eq_sub_mod big, Nat.mod_eq_of_lt (by omega)] at le
        omega
      rw [total, step, drop_range lt, List.map_cons, List.sum_cons, UInt64.toNat_add, val, Nat.mod_eq_of_lt noWrap]
      omega
  simpa using all _ 0 0 rfl run

theorem zeroWords_run (p : Ptr) (words : UInt64) (s : SvmState) :
    zeroWords p 0 words s = .ok () (Contract.writeWords p s
      ((List.range words.toNat).map fun k => (UInt64.ofNat (8 * k), 0))) := by
  have all : ∀ (k : Nat) (i : UInt64) (s : SvmState), words.toNat - i.toNat = k → zeroWords p i words s =
      .ok () (Contract.writeWords p s
          (((List.range words.toNat).drop i.toNat).map fun k => (UInt64.ofNat (8 * k), 0))) := by
    intro k
    induction k with
    | zero =>
      intro i s hk
      have done : i ≥ words := UInt64.le_iff_toNat_le.mpr (by omega)
      rw [zeroWords, dite_eq_left done]
      rw [List.drop_eq_nil_of_le (by simp; omega)]
      rfl
    | succ k ih =>
      intro i s hk
      have more : ¬ i ≥ words := fun h => by have := UInt64.le_iff_toNat_le.mp h; omega
      have lt : i.toNat < words.toNat := by omega
      have step := next i words more
      have at_ : i * 8 = UInt64.ofNat (8 * i.toNat) := by
        rw [UInt64.ofNat_mul, UInt64.ofNat_toNat, UInt64.mul_comm]
        rfl
      rw [zeroWords, dite_eq_right more, drop_range lt, List.map_cons, Contract.writeWords, ← at_]
      refine (CheckedDispatch.bind_ok (show storeU64 p (i * 8) 0 s = .ok ()
          (s.writeU64 (p + i * 8) 0) from rfl)).trans ?_
      rw [ih (i + 1) _ (by omega), step]
  simpa using all _ 0 s rfl

end LeanSVM.Verify.PassedWalk
