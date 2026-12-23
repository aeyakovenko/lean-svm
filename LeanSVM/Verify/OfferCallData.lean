import LeanSVM.Verify.OfferCall
import LeanSVM.Verify.CommitLift

/-!
# The bytes of the call of an `OfferCall` (`lean-svm#188`)

The compiled form writes the offers one by one behind the place of the head, and the head last. `data_held` says that
the memory then holds exactly `callData`.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.OfferCall.OfferCall

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract LeanSVM.Verify.DslLifecycle
open LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.ConstructiveChainAuto

variable {n : Nat} {len : UInt64} {la lr lm ll : Nat} {α M P L A γ σ o ρ τ φ π μ κ : Type}
  (h : OfferCall n len la lr lm ll α M P L A γ σ o ρ τ φ π μ κ)

theorem zeros_size (k : Nat) : (zeros k).size = k := Array.size_replicate

theorem zeros_read (k i : Nat) : byteArrayRead (zeros k) i = 0 := by
  unfold byteArrayRead zeros
  split
  · exact Array.getElem_replicate ..
  · rfl

theorem put_size (d : ByteArray) (at_ : Nat) (ws : LeanSVM.Writes) : (put d at_ ws).size = d.size :=
  applyWordsBytes_size ..

private theorem read_in {d : ByteArray} {i : Nat} (lt : i < d.size) : byteArrayRead d i = d[i] := dite_eq_left lt

/-- Words written into a place of `size` bytes at `at_` change that place only, and leave there what they would leave
in `e`, a copy of the place. -/
private theorem words_at {at_ size : Nat} : ∀ (ws : Contract.Words) (d e : ByteArray), at_ + size ≤ d.size →
    d.size < 2 ^ 64 → e.size = size → (∀ p ∈ ws, p.1.toNat + 8 ≤ size) →
    (∀ k, k < size → byteArrayRead d (at_ + k) = byteArrayRead e k) →
    (∀ k, k < size → byteArrayRead (applyWordsBytes d (ws.map fun p => (p.1 + UInt64.ofNat at_, p.2))) (at_ + k) =
      byteArrayRead (applyWordsBytes e (ws.map fun p => (p.1 + UInt64.ofNat 0, p.2))) k) ∧
    ∀ i, i < d.size → i < at_ ∨ at_ + size ≤ i →
      byteArrayRead (applyWordsBytes d (ws.map fun p => (p.1 + UInt64.ofNat at_, p.2))) i = byteArrayRead d i
  | [], _, _, _, _, _, _, same => ⟨same, fun _ _ _ => rfl⟩
  | (off, v) :: rest, d, e, room, small, sizeE, fits, same => by
    have fit : off.toNat + 8 ≤ size := fits _ List.mem_cons_self
    have at1 : (off + UInt64.ofNat at_).toNat = at_ + off.toNat := by
      rw [u64_add_ofNat_toNat_noWrap (by omega)]
      omega
    have at0 : (off + UInt64.ofNat 0).toNat = off.toNat := u64_add_ofNat_toNat_noWrap (by omega)
    have wide : (u64ToLeBytes v).length = 8 := rfl
    have sizeD' : (patch d (at_ + off.toNat) (u64ToLeBytes v)).size = d.size := patch_size ..
    have sizeE' : (patch e off.toNat (u64ToLeBytes v)).size = e.size := patch_size ..
    obtain ⟨inside, outside⟩ := words_at (at_ := at_) (size := size) rest (patch d (at_ + off.toNat) (u64ToLeBytes v))
      (patch e off.toNat (u64ToLeBytes v)) (by omega) (by omega) (by omega)
      (fun p member => fits p (List.mem_cons_of_mem _ member)) (fun k lt => by
        have start := same k lt
        rw [read_in (by omega), read_in (by omega)] at start
        rw [patch_byte (by omega), patch_byte (by omega), start]
        have shift : at_ + k - (at_ + off.toNat) = k - off.toNat := by omega
        rw [shift]
        by_cases le : off.toNat ≤ k
        · rw [ite_eq_left le, ite_eq_left (by omega)]
        · rw [ite_eq_right le, ite_eq_right (by omega)])
    refine ⟨fun k lt => ?_, fun i lt out => ?_⟩
    · have := inside k lt
      simpa only [List.map_cons, applyWordsBytes, at1, at0] using this
    · have := outside i (by omega) out
      simp only [List.map_cons, applyWordsBytes, at1]
      rw [this, patch_byte lt, read_in lt]
      split
      · rw [List.getElem?_eq_none (by omega)]
        rfl
      · rfl

private theorem put_at (d : ByteArray) (at_ size : Nat) (ws : LeanSVM.Writes) (room : at_ + size ≤ d.size)
    (small : d.size < 2 ^ 64) (fits : ∀ p ∈ ws.words, p.1.toNat + 8 ≤ size)
    (blank : ∀ k, k < size → byteArrayRead d (at_ + k) = 0) :
    (∀ k, k < size → byteArrayRead (put d at_ ws) (at_ + k) = byteArrayRead (put (zeros size) 0 ws) k) ∧
    ∀ i, i < d.size → i < at_ ∨ at_ + size ≤ i → byteArrayRead (put d at_ ws) i = byteArrayRead d i :=
  words_at ws.words d (zeros size) room small (zeros_size size) fits fun k lt =>
    (blank k lt).trans (zeros_read size k).symm

/-- The offers behind the head: each in its own place, and nothing else changes. -/
private theorem offers_at (first size : Nat) : ∀ (offers : List LeanSVM.Writes) (from_ : Nat) (d : ByteArray),
    first + (from_ + offers.length) * size ≤ d.size → d.size < 2 ^ 64 →
    (∀ w ∈ offers, ∀ p ∈ w.words, p.1.toNat + 8 ≤ size) →
    (∀ i, first + from_ * size ≤ i → byteArrayRead d i = 0) →
    let made := (offers.zipIdx from_).foldl (fun d p => put d (first + p.2 * size) p.1) d
    made.size = d.size ∧
    (∀ i, i < first + from_ * size → byteArrayRead made i = byteArrayRead d i) ∧
    ∀ j w, offers[j]? = some w → ∀ k, k < size →
      byteArrayRead made (first + (from_ + j) * size + k) = byteArrayRead (put (zeros size) 0 w) k
  | [], _, _, _, _, _, _ => ⟨rfl, fun _ _ => rfl, fun _ _ none_ => by simp at none_⟩
  | w :: rest, from_, d, room, small, fits, blank => by
    have step : (from_ + 1) * size = from_ * size + size := Nat.succ_mul ..
    have more : (from_ + (rest.length + 1)) * size = (from_ + 1 + rest.length) * size := by
      congr 1
      omega
    have least : (from_ + 1) * size ≤ (from_ + 1 + rest.length) * size := Nat.mul_le_mul_right _ (by omega)
    rw [List.length_cons, more] at room
    obtain ⟨here, away⟩ := put_at d (first + from_ * size) size w (by omega) small (fits w List.mem_cons_self)
      fun k _ => blank _ (by omega)
    have sized : (put d (first + from_ * size) w).size = d.size := put_size ..
    obtain ⟨size_, below, each⟩ := offers_at first size rest (from_ + 1) (put d (first + from_ * size) w)
      (by omega) (by omega) (fun w' member => fits w' (List.mem_cons_of_mem _ member)) fun i le => by
        by_cases lt : i < d.size
        · exact (away i lt (Or.inr (by omega))).trans (blank i (by omega))
        · unfold byteArrayRead
          rw [dite_eq_right (by omega)]
    refine ⟨size_.trans sized, fun i lt => ?_, fun j w' at_ k lt => ?_⟩
    · exact (below i (by omega)).trans (away i (by omega) (Or.inl lt))
    · cases j with
      | zero =>
        obtain rfl : w = w' := by simpa using at_
        rw [Nat.add_zero]
        exact (below _ (by omega)).trans (here k lt)
      | succ j =>
        have := each j w' (by simpa using at_) k lt
        rwa [show from_ + 1 + j = from_ + (j + 1) by omega] at this

theorem callData_size (b : Asked α σ) (slot : UInt64) :
    (h.callData b slot).size = h.asks.headSize + b.offers.length * h.asks.offerSize := by
  have all : ∀ (l : List (LeanSVM.Writes × Nat)) (d : ByteArray),
      (l.foldl (fun d p => put d (h.asks.headSize + p.2 * h.asks.offerSize) p.1) d).size = d.size := by
    intro l
    induction l with
    | nil => exact fun _ => rfl
    | cons p rest ih => exact fun d => (ih _).trans (put_size ..)
  exact (all _ _).trans ((put_size ..).trans (zeros_size _))

/-- The memory that holds the head and every offer, each in its place, holds `callData`. -/
theorem data_held (b : Asked α σ) (slot : UInt64) {s : SvmState} {p : Ptr}
    (noWrap : p.toNat + (h.asks.headSize + b.offers.length * h.asks.offerSize) < 2 ^ 64)
    (headFits : ∀ q ∈ (h.asks.head b.read slot (UInt64.ofNat b.offers.length)).words, q.1.toNat + 8 ≤ h.asks.headSize)
    (offersFit : ∀ w ∈ b.offers, ∀ q ∈ w.words, q.1.toNat + 8 ≤ h.asks.offerSize)
    (head : readByteArray s p h.asks.headSize =
      put (zeros h.asks.headSize) 0 (h.asks.head b.read slot (UInt64.ofNat b.offers.length)))
    (offers : ∀ j w, b.offers[j]? = some w →
      readByteArray s (p + UInt64.ofNat (h.asks.headSize + j * h.asks.offerSize)) h.asks.offerSize =
        put (zeros h.asks.offerSize) 0 w) :
    readByteArray s p (h.callData b slot).size = h.callData b slot := by
  let H := h.asks.headSize
  let O := h.asks.offerSize
  let m := b.offers.length
  let hw := h.asks.head b.read slot (UInt64.ofNat m)
  have total : (h.callData b slot).size = H + m * O := h.callData_size b slot
  replace noWrap : p.toNat + (H + m * O) < 2 ^ 64 := noWrap
  have emptySize : (zeros (H + m * O)).size = H + m * O := zeros_size _
  obtain ⟨headIn, headOut⟩ := put_at (zeros (H + m * O)) 0 H hw (by omega) (by omega) headFits
    fun _ _ => zeros_read _ _
  have headedSize : (put (zeros (H + m * O)) 0 hw).size = H + m * O := (put_size ..).trans emptySize
  obtain ⟨-, below, each⟩ := offers_at H O b.offers 0 (put (zeros (H + m * O)) 0 hw)
    (by
      rw [headedSize, Nat.zero_add]
      exact Nat.le_refl _) (by omega) offersFit fun i le => by
      by_cases lt : i < H + m * O
      · exact (headOut i (by omega) (Or.inr (by omega))).trans (zeros_read _ _)
      · unfold byteArrayRead
        rw [dite_eq_right (by omega)]
  refine byteArray_ext_of_read_eq (readByteArray_size ..) fun i lt => ?_
  rw [readByteArray_size, total] at lt
  rw [byteArrayRead_readByteArray _ _ _ _ (by omega)]
  by_cases inHead : i < H
  · have left := byteArrayRead_readByteArray s p H i inHead
    rw [head] at left
    refine left.symm.trans ?_
    have := headIn i inHead
    rw [Nat.zero_add] at this
    exact this.symm.trans (below i (by omega)).symm
  · have pos : 0 < O := Nat.pos_of_ne_zero fun zero => by
      have : m * O = 0 := by rw [zero, Nat.mul_zero]
      change i < H + m * O at lt
      omega
    have split_ := Nat.div_add_mod (i - H) O
    have rest := Nat.mod_lt (i - H) pos
    have index : (i - H) / O < m := (Nat.div_lt_iff_lt_mul pos).mpr (by
      change i < H + m * O at lt
      omega)
    rw [Nat.mul_comm] at split_
    have place : i = H + (i - H) / O * O + (i - H) % O := by omega
    have found := List.getElem?_eq_getElem index
    have left := byteArrayRead_readByteArray s (p + UInt64.ofNat (H + (i - H) / O * O)) O ((i - H) % O) rest
    rw [offers _ _ found, UInt64.add_assoc, ← UInt64.ofNat_add, ← place] at left
    refine left.symm.trans ?_
    have right := each _ _ found _ rest
    rw [Nat.zero_add, ← place] at right
    exact right.symm

end LeanSVM.Verify.OfferCall.OfferCall

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.OfferCall.OfferCall."
