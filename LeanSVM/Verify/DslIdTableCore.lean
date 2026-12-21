import LeanSVM.Verify.DslLoop
import LeanSVM.Verify.MemBytes

/-!
# LeanSVM.Verify.DslIdTableCore

Core declarative `IdTable` layout and read queries (`idContains`, `idIndex`, `idIndexOrFail`,
`idSubset`, `idNoDup`) with exact `_bounded` and `_eval_iff` theorems over `List UInt64`
(`lean-svm#145`).

Pure Lean 4 kernel proofs, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace LeanSVM.Verify.DslIdTable

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslLoop

/-! ### 1. `IdTable` Layout & Pure `List UInt64` Semantics -/

/-- Width of the length prefix stored at `IdTable.countOff`.
    Defaults to `.u8` (Percolator `Matcher`, `OracleAmmMatcher`, `PercolatorVault` layouts),
    while `.u64` supports 8-byte aligned count headers. -/
inductive IdCountWidth where
  | u8
  | u64
  deriving DecidableEq, BEq, Repr

/-- Fixed-capacity `u64` ID-table `[count @ countOff, ids : u64 × cap @ baseOff]`
    inside account role `acct`, parameterized by `countWidth` (default `.u8`). -/
structure IdTable (ι : Type) where
  acct       : ι
  countOff   : UInt64
  baseOff    : UInt64
  cap        : Nat
  countWidth : IdCountWidth := .u8

namespace IdTable
variable {ι : Type} (t : IdTable ι)

/-- Byte width of the stored count field (`1` for `.u8`, `8` for `.u64`). -/
@[inline] def countSize : Nat :=
  match t.countWidth with
  | .u8 => 1
  | .u64 => 8

/-- Effective representable maximum count (`min cap 255` for `.u8`, `cap` for `.u64`). -/
@[inline] def countCap : Nat :=
  match t.countWidth with
  | .u8 => Min.min t.cap 255
  | .u64 => t.cap

/-- Exact byte offset (in `Nat`) of entry `i`. -/
@[inline] def elemOffNat (i : Nat) : Nat := t.baseOff.toNat + 8 * i

/-- `UInt64` byte offset of entry `i`. -/
@[inline] def elemOff (i : Nat) : UInt64 := t.baseOff + UInt64.ofNat (8 * i)

/-- Account-bounds predicate guaranteeing `countOff` (`countSize` bytes) and all `cap` entries fit. -/
def Fits (x : Query.Inputs ι) : Prop :=
  t.countOff.toNat + t.countSize ≤ (x.acct t.acct).data.size ∧
  t.baseOff.toNat + 8 * t.cap ≤ (x.acct t.acct).data.size ∧
  (x.acct t.acct).data.size < 2 ^ 64

/-- Raw stored `count` value at `countOff` widened to `UInt64`. -/
def countVal (x : Query.Inputs ι) : UInt64 :=
  match t.countWidth with
  | .u8 => (byteArrayRead (x.acct t.acct).data t.countOff.toNat).toUInt64
  | .u64 => byteArrayReadU64 (x.acct t.acct).data t.countOff.toNat

/-- Active entry count, clamped at `t.cap`. -/
def activeLen (x : Query.Inputs ι) : Nat :=
  Min.min (t.countVal x).toNat t.cap

/-- Entry `i` decoded from account `data`. -/
def getId (x : Query.Inputs ι) (i : Nat) : UInt64 :=
  byteArrayReadU64 (x.acct t.acct).data (t.elemOffNat i)

/-- Pure `List UInt64` slice of entries `[start, start + len)`. -/
def idsSlice (x : Query.Inputs ι) (start len : Nat) : List UInt64 :=
  (List.range len).map (fun k => t.getId x (start + k))

/-- Pure `List UInt64` of the active table entries `[0, min count cap)`. -/
def ids (x : Query.Inputs ι) : List UInt64 :=
  t.idsSlice x 0 (t.activeLen x)

theorem idsSlice_zero (x : Query.Inputs ι) (start : Nat) :
    t.idsSlice x start 0 = [] := rfl

theorem idsSlice_succ (x : Query.Inputs ι) (start len : Nat) :
    t.idsSlice x start (len + 1) = t.getId x start :: t.idsSlice x (start + 1) len := by
  unfold idsSlice
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  apply List.map_congr_left
  intro k _
  exact congrArg (t.getId x) (by omega)

theorem idsSlice_length (x : Query.Inputs ι) (start len : Nat) :
    (t.idsSlice x start len).length = len := by
  unfold idsSlice
  rw [List.length_map, List.length_range]

theorem ids_length (x : Query.Inputs ι) :
    (t.ids x).length = t.activeLen x :=
  t.idsSlice_length x 0 (t.activeLen x)

theorem getElem_idsSlice (x : Query.Inputs ι) (start len j : Nat) (hj : j < len) :
    (t.idsSlice x start len)[j]'((t.idsSlice_length x start len).symm ▸ hj) = t.getId x (start + j) := by
  unfold idsSlice
  simp

theorem getElem_ids (x : Query.Inputs ι) (j : Nat) (hj : j < (t.ids x).length) :
    (t.ids x)[j]'hj = t.getId x j := by
  have hj' : j < t.activeLen x := by rwa [t.ids_length] at hj
  simpa [ids, Nat.zero_add] using t.getElem_idsSlice x 0 (t.activeLen x) j hj'

theorem mem_idsSlice_iff (x : Query.Inputs ι) (start len : Nat) (v : UInt64) :
    v ∈ t.idsSlice x start len ↔ ∃ k < len, t.getId x (start + k) = v := by
  unfold idsSlice
  simp [List.mem_map, List.mem_range]

theorem mem_ids_iff (x : Query.Inputs ι) (v : UInt64) :
    v ∈ t.ids x ↔ ∃ k < t.activeLen x, t.getId x k = v := by
  simpa [ids, Nat.zero_add] using t.mem_idsSlice_iff x 0 (t.activeLen x) v

theorem elemOff_toNat {x : Query.Inputs ι} (ht : t.Fits x) {i : Nat} (hi : i < t.cap) :
    (t.elemOff i).toNat = t.elemOffNat i := by
  unfold elemOff elemOffNat
  have ⟨_, hCap, hSz⟩ := ht
  have hOf : (UInt64.ofNat (8 * i)).toNat = 8 * i := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  rw [u64_add_toNat_noWrap (by omega), hOf]

theorem idx_lt_pow64 {x : Query.Inputs ι} (ht : t.Fits x) {i : Nat} (hi : i < t.cap) :
    i < 2 ^ 64 := by
  have ⟨_, hCap, hSz⟩ := ht
  omega

/-- Declarative `Query` reading `count` according to `t.countWidth` (`Query.byte` for `.u8`,
    `Query.word` for `.u64`). -/
@[inline] def readCountQ {l : Nat} : Query ι l UInt64 :=
  match t.countWidth with
  | .u8 => Query.bind (Query.byte t.acct t.countOff) (fun b => Query.pure b.toUInt64)
  | .u64 => Query.word t.acct t.countOff

theorem fits_count {x : Query.Inputs ι} (ht : t.Fits x) :
    Query.Fits x t.acct t.countOff t.countSize := by
  rw [Query.Fits.iff_le_size ht.2.2]
  exact ht.1

theorem readCountQ_bounded {l : Nat} {x : Query.Inputs ι} (ht : t.Fits x) :
    (t.readCountQ (l := l)).bounded x := by
  have hfc := t.fits_count ht
  unfold readCountQ countSize at *
  cases h : t.countWidth with
  | u8 =>
    rw [h] at hfc
    exact ⟨hfc, fun _ _ => trivial⟩
  | u64 =>
    rw [h] at hfc
    exact hfc

theorem readCountQ_eval {l : Nat} (x : Query.Inputs ι) :
    (t.readCountQ (l := l)).eval x = .ok (t.countVal x) := by
  unfold readCountQ countVal
  cases t.countWidth with
  | u8 => rfl
  | u64 => rfl

theorem fits_elem {x : Query.Inputs ι} (ht : t.Fits x) {i : Nat} (hi : i < t.cap) :
    Query.Fits x t.acct (t.elemOff i) 8 := by
  rw [Query.Fits.iff_le_size ht.2.2, t.elemOff_toNat ht hi]
  unfold elemOffNat
  have := ht.2.1
  omega

theorem word_elem_eval {l : Nat} {x : Query.Inputs ι} (ht : t.Fits x) {i : Nat} (hi : i < t.cap) :
    (Query.word (l := l) t.acct (t.elemOff i)).eval x = .ok (t.getId x i) := by
  change Except.ok (byteArrayReadU64 (x.acct t.acct).data (t.elemOff i).toNat) =
    Except.ok (byteArrayReadU64 (x.acct t.acct).data (t.elemOffNat i))
  rw [t.elemOff_toNat ht hi]

end IdTable

theorem u64_ofNat_lt_iff {i : Nat} {c : UInt64} (hi : i < 2 ^ 64) :
    (UInt64.ofNat i < c) ↔ i < c.toNat := by
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hi]

/-! ### 2. `idContains` & `idIndex` Queries -/

section Queries
variable {ι : Type} {l : Nat}

/-- Bounded short-circuiting membership scan over `[i, min count (i + rem))`. -/
@[inline] def idContainsFrom (t : IdTable ι) (count target : UInt64) :
    Nat → Nat → Query ι l Bool
  | _, 0 => Query.pure false
  | i, rem + 1 =>
    Query.branch (UInt64.ofNat i < count)
      (Query.bind (Query.word t.acct (t.elemOff i)) (fun v =>
        Query.branch (v == target) (Query.pure true) (idContainsFrom t count target (i + 1) rem)))
      (Query.pure false)

/-- Declarative membership query checking `target ∈ t.ids x` (0 heap, statically unrolled). -/
@[inline] def idContains (t : IdTable ι) (target : UInt64) : Query ι l Bool :=
  Query.bind t.readCountQ (fun count =>
    idContainsFrom t count target 0 t.cap)

theorem idContainsFrom_bounded (t : IdTable ι) (count target : UInt64) (x : Query.Inputs ι)
    (ht : t.Fits x) : ∀ i rem, i + rem ≤ t.cap →
      (idContainsFrom (l := l) t count target i rem).bounded x
  | _, 0, _ => trivial
  | i, rem + 1, hle => by
    unfold idContainsFrom
    dsimp only [Query.branch]
    cases decide (UInt64.ofNat i < count) with
    | false => trivial
    | true =>
      refine ⟨t.fits_elem ht (by omega), fun v _ => ?_⟩
      dsimp only
      cases (v == target) with
      | true => trivial
      | false => exact idContainsFrom_bounded t count target x ht (i + 1) rem (by omega)

theorem idContains_bounded (t : IdTable ι) (target : UInt64) {x : Query.Inputs ι} (ht : t.Fits x) :
    (idContains (l := l) t target).bounded x :=
  ⟨t.readCountQ_bounded ht, fun count _ => idContainsFrom_bounded t count target x ht 0 t.cap (by omega)⟩

theorem idContainsFrom_eval (t : IdTable ι) (count target : UInt64) (x : Query.Inputs ι)
    (ht : t.Fits x) : ∀ i rem, i + rem ≤ t.cap →
      (idContainsFrom (l := l) t count target i rem).eval x =
        .ok (decide (target ∈ t.idsSlice x i (Min.min (count.toNat - i) rem)))
  | i, 0, _ => by
    simp [idContainsFrom, Query.pure, IdTable.idsSlice_zero]
  | i, rem + 1, hle => by
    have hltIff := u64_ofNat_lt_iff (i := i) (c := count) (t.idx_lt_pow64 ht (by omega))
    unfold idContainsFrom
    dsimp only [Query.branch, Query.bind, Query.pure]
    by_cases hlt : i < count.toNat
    · have hDec : decide (UInt64.ofNat i < count) = true := decide_eq_true (hltIff.mpr hlt)
      have hMin : Min.min (count.toNat - i) (rem + 1) = Min.min (count.toNat - (i + 1)) rem + 1 := by
        omega
      rw [hMin, t.idsSlice_succ x i]
      have hW : (Query.word (l := l) t.acct (t.elemOff i)).eval x = .ok (t.getId x i) :=
        t.word_elem_eval ht (by omega)
      simp only [hDec, ↓reduceIte, hW, Bind.bind, Except.bind]
      by_cases heq : t.getId x i = target
      · have hb : (t.getId x i == target) = true := beq_iff_eq.mpr heq
        rw [ite_eq_left hb]
        simp [heq]
      · have hb : (t.getId x i == target) = false := beq_false_of_ne heq
        rw [ite_eq_right (fun h => Bool.noConfusion (hb.symm.trans h))]
        rw [idContainsFrom_eval t count target x ht (i + 1) rem (by omega)]
        apply congrArg Except.ok
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq, List.mem_cons]
        exact ⟨fun hm => Or.inr hm, fun h => h.elim (fun h1 => absurd h1.symm heq) id⟩
    · have hDec : decide (UInt64.ofNat i < count) = false :=
        decide_eq_false (mt hltIff.mp hlt)
      have hMin0 : Min.min (count.toNat - i) (rem + 1) = 0 := by omega
      rw [hMin0, t.idsSlice_zero]
      simp [hDec]

theorem idContains_eval (t : IdTable ι) (target : UInt64) {x : Query.Inputs ι} (ht : t.Fits x) :
    (idContains (l := l) t target).eval x = .ok (decide (target ∈ t.ids x)) := by
  unfold idContains
  dsimp only [Query.bind]
  rw [t.readCountQ_eval x]
  simp only [Bind.bind, Except.bind]
  rw [idContainsFrom_eval (l := l) t (t.countVal x) target x ht 0 t.cap (by omega)]
  apply congrArg Except.ok
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, decide_eq_true_eq, Nat.sub_zero, IdTable.ids, IdTable.activeLen]

theorem idContains_eval_iff (t : IdTable ι) (target : UInt64) {x : Query.Inputs ι} (ht : t.Fits x) :
    (idContains (l := l) t target).eval x = .ok true ↔ target ∈ t.ids x := by
  rw [idContains_eval t target ht, Except.ok.injEq, decide_eq_true_eq]

theorem idContains_eval_false_iff (t : IdTable ι) (target : UInt64) {x : Query.Inputs ι}
    (ht : t.Fits x) :
    (idContains (l := l) t target).eval x = .ok false ↔ target ∉ t.ids x := by
  rw [idContains_eval t target ht, Except.ok.injEq, decide_eq_false_iff_not]

/-- Bounded first-index search over `[i, min count (i + rem))`, returning `UInt64.ofNat t.cap` on miss. -/
@[inline] def idIndexFrom (t : IdTable ι) (count target : UInt64) :
    Nat → Nat → Query ι l UInt64
  | _, 0 => Query.pure (UInt64.ofNat t.cap)
  | i, rem + 1 =>
    Query.branch (UInt64.ofNat i < count)
      (Query.bind (Query.word t.acct (t.elemOff i)) (fun v =>
        Query.branch (v == target) (Query.pure (UInt64.ofNat i))
          (idIndexFrom t count target (i + 1) rem)))
      (Query.pure (UInt64.ofNat t.cap))

/-- Declarative first-index query: returns first `idx < (t.ids x).length` matching `target`,
    or `UInt64.ofNat t.cap` if absent (0 heap). -/
@[inline] def idIndex (t : IdTable ι) (target : UInt64) : Query ι l UInt64 :=
  Query.bind t.readCountQ (fun count =>
    idIndexFrom t count target 0 t.cap)

/-- Failing variant of `idIndex`: returns matching index or fails with `err`. -/
@[inline] def idIndexOrFail (t : IdTable ι) (target err : UInt64) : Query ι l UInt64 :=
  Query.bind (idIndex t target) (fun idx =>
    Query.bind (Query.check (idx < UInt64.ofNat t.cap) err) (fun _ => Query.pure idx))

theorem idIndexFrom_bounded (t : IdTable ι) (count target : UInt64) (x : Query.Inputs ι)
    (ht : t.Fits x) : ∀ i rem, i + rem ≤ t.cap →
      (idIndexFrom (l := l) t count target i rem).bounded x
  | _, 0, _ => trivial
  | i, rem + 1, hle => by
    unfold idIndexFrom
    dsimp only [Query.branch]
    cases decide (UInt64.ofNat i < count) with
    | false => trivial
    | true =>
      refine ⟨t.fits_elem ht (by omega), fun v _ => ?_⟩
      dsimp only
      cases (v == target) with
      | true => trivial
      | false => exact idIndexFrom_bounded t count target x ht (i + 1) rem (by omega)

theorem idIndex_bounded (t : IdTable ι) (target : UInt64) {x : Query.Inputs ι} (ht : t.Fits x) :
    (idIndex (l := l) t target).bounded x :=
  ⟨t.readCountQ_bounded ht, fun count _ => idIndexFrom_bounded t count target x ht 0 t.cap (by omega)⟩

theorem idIndexOrFail_bounded (t : IdTable ι) (target err : UInt64) {x : Query.Inputs ι}
    (ht : t.Fits x) :
    (idIndexOrFail (l := l) t target err).bounded x :=
  ⟨idIndex_bounded t target ht, fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩

/-- Pure first-index specification on a `List UInt64` (offset by `base`, returning `miss` on absence). -/
def listFindIdx (xs : List UInt64) (target : UInt64) (base miss : Nat) : Nat :=
  match xs with
  | [] => miss
  | v :: rest => if v == target then base else listFindIdx rest target (base + 1) miss

private theorem listFindIdx_le_miss (xs : List UInt64) (target : UInt64) :
    ∀ base miss, base + xs.length ≤ miss → listFindIdx xs target base miss ≤ miss := by
  induction xs with
  | nil =>
    intro _ _ _
    exact Nat.le_refl _
  | cons v rest ih =>
    intro base miss hbm
    unfold listFindIdx
    simp only [List.length_cons] at hbm
    cases (v == target) with
    | true =>
      simp only [↓reduceIte]
      omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih (base + 1) miss (by omega)

theorem idIndexFrom_eval (t : IdTable ι) (count target : UInt64) (x : Query.Inputs ι)
    (ht : t.Fits x) : ∀ i rem, i + rem ≤ t.cap →
      (idIndexFrom (l := l) t count target i rem).eval x =
        .ok (UInt64.ofNat (listFindIdx (t.idsSlice x i (Min.min (count.toNat - i) rem)) target i t.cap))
  | i, 0, _ => by
    simp [idIndexFrom, Query.pure, IdTable.idsSlice_zero, listFindIdx]
  | i, rem + 1, hle => by
    have hltIff := u64_ofNat_lt_iff (i := i) (c := count) (t.idx_lt_pow64 ht (by omega))
    unfold idIndexFrom
    dsimp only [Query.branch, Query.bind, Query.pure]
    by_cases hlt : i < count.toNat
    · have hDec : decide (UInt64.ofNat i < count) = true := decide_eq_true (hltIff.mpr hlt)
      have hMin : Min.min (count.toNat - i) (rem + 1) = Min.min (count.toNat - (i + 1)) rem + 1 := by
        omega
      rw [hMin, t.idsSlice_succ x i]
      have hW : (Query.word (l := l) t.acct (t.elemOff i)).eval x = .ok (t.getId x i) :=
        t.word_elem_eval ht (by omega)
      simp only [hDec, ↓reduceIte, hW, Bind.bind, Except.bind, listFindIdx]
      cases (t.getId x i == target) with
      | true => rfl
      | false => exact idIndexFrom_eval t count target x ht (i + 1) rem (by omega)
    · have hDec : decide (UInt64.ofNat i < count) = false := decide_eq_false (mt hltIff.mp hlt)
      have hMin0 : Min.min (count.toNat - i) (rem + 1) = 0 := by omega
      rw [hMin0, t.idsSlice_zero]
      simp [hDec, listFindIdx]

theorem idIndex_eval (t : IdTable ι) (target : UInt64) {x : Query.Inputs ι} (ht : t.Fits x) :
    (idIndex (l := l) t target).eval x = .ok (UInt64.ofNat (listFindIdx (t.ids x) target 0 t.cap)) := by
  unfold idIndex
  dsimp only [Query.bind]
  rw [t.readCountQ_eval x]
  simp only [Bind.bind, Except.bind]
  simpa [IdTable.ids, IdTable.activeLen] using
    idIndexFrom_eval (l := l) t (t.countVal x) target x ht 0 t.cap (Nat.zero_add _ ▸ Nat.le_refl _)

theorem listFindIdx_eq_miss_iff (xs : List UInt64) (target : UInt64) :
    ∀ base miss, base + xs.length ≤ miss →
      (listFindIdx xs target base miss = miss ↔ target ∉ xs) := by
  induction xs with
  | nil =>
    intro base miss _
    simp [listFindIdx]
  | cons v rest ih =>
    intro base miss hle
    simp only [listFindIdx, List.mem_cons, not_or]
    by_cases hv : v = target
    · have hb : (v == target) = true := beq_iff_eq.mpr hv
      simp only [hb, ↓reduceIte, List.length_cons] at hle ⊢
      exact ⟨fun h => absurd h (by omega), fun ⟨hne, _⟩ => absurd hv.symm hne⟩
    · have hb : (v == target) = false := beq_false_of_ne hv
      simp only [hb, Bool.false_eq_true, ↓reduceIte, List.length_cons] at hle ⊢
      rw [ih (base + 1) miss (by omega)]
      exact ⟨fun h => ⟨Ne.symm hv, h⟩, fun ⟨_, h⟩ => h⟩

theorem listFindIdx_lt_spec (xs : List UInt64) (target : UInt64) :
    ∀ base miss idx, base + xs.length ≤ miss → idx < miss →
      (listFindIdx xs target base miss = idx ↔
        ∃ (k : Nat) (hk : k < xs.length),
          idx = base + k ∧ xs[k]'hk = target ∧
          ∀ (j : Nat) (hj : j < k), xs[j]'(Nat.lt_trans hj hk) ≠ target) := by
  induction xs with
  | nil =>
    intro base miss idx _ hlt
    simp only [listFindIdx, List.length_nil]
    exact ⟨fun h => absurd h (by omega), fun ⟨_, hk, _⟩ => absurd hk (Nat.not_lt_zero _)⟩
  | cons v rest ih =>
    intro base miss idx hle hlt
    simp only [listFindIdx, List.length_cons] at hle ⊢
    by_cases hv : v = target
    · have hb : (v == target) = true := beq_iff_eq.mpr hv
      simp only [hb, ↓reduceIte]
      constructor
      · intro heq
        exact ⟨0, Nat.zero_lt_succ _, by omega, hv, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
      · rintro ⟨k, hk, hidx, _, hprev⟩
        cases k with
        | zero => omega
        | succ k' => exact absurd hv (hprev 0 (Nat.zero_lt_succ _))
    · have hb : (v == target) = false := beq_false_of_ne hv
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      rw [ih (base + 1) miss idx (by omega) hlt]
      constructor
      · rintro ⟨k, hk, hidx, hget, hprev⟩
        refine ⟨k + 1, Nat.succ_lt_succ hk, by omega, hget, fun j hj => ?_⟩
        cases j with
        | zero => exact hv
        | succ j' => exact hprev j' (Nat.lt_of_succ_lt_succ hj)
      · rintro ⟨k, hk, hidx, hget, hprev⟩
        cases k with
        | zero => exact absurd hget hv
        | succ k' =>
          exact ⟨k', Nat.lt_of_succ_lt_succ hk, by omega, hget,
            fun j hj => hprev (j + 1) (Nat.succ_lt_succ hj)⟩

theorem idIndex_eval_miss_iff (t : IdTable ι) (target : UInt64) {x : Query.Inputs ι}
    (ht : t.Fits x) :
    (idIndex (l := l) t target).eval x = .ok (UInt64.ofNat t.cap) ↔ target ∉ t.ids x := by
  have hCapLt : t.cap < 2 ^ 64 := by
    have := ht.2.1
    have := ht.2.2
    omega
  have hLenLe : (t.ids x).length ≤ t.cap := by
    rw [t.ids_length]
    exact Nat.min_le_right _ _
  have hResLe : listFindIdx (t.ids x) target 0 t.cap ≤ t.cap :=
    listFindIdx_le_miss (t.ids x) target 0 t.cap (by omega)
  rw [idIndex_eval t target ht, Except.ok.injEq, ← UInt64.toNat_inj,
    UInt64.toNat_ofNat', UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hCapLt]
  exact listFindIdx_eq_miss_iff (t.ids x) target 0 t.cap (by omega)

theorem idIndex_eval_found_iff (t : IdTable ι) (target idx : UInt64) {x : Query.Inputs ι}
    (ht : t.Fits x) (hLt : idx.toNat < t.cap) :
    (idIndex (l := l) t target).eval x = .ok idx ↔
      ∃ h : idx.toNat < (t.ids x).length,
        (t.ids x)[idx.toNat]'h = target ∧
        ∀ (j : Nat) (hj : j < idx.toNat), (t.ids x)[j]'(Nat.lt_trans hj h) ≠ target := by
  have hCapLt : t.cap < 2 ^ 64 := by
    have := ht.2.1
    have := ht.2.2
    omega
  have hLenLe : (t.ids x).length ≤ t.cap := by
    rw [t.ids_length]
    exact Nat.min_le_right _ _
  have hResLe : listFindIdx (t.ids x) target 0 t.cap ≤ t.cap :=
    listFindIdx_le_miss (t.ids x) target 0 t.cap (by omega)
  rw [idIndex_eval t target ht, Except.ok.injEq, ← UInt64.toNat_inj,
    UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega),
    listFindIdx_lt_spec (t.ids x) target 0 t.cap idx.toNat (by omega) hLt]
  constructor
  · rintro ⟨k, hk, hEq, hGet, hPrev⟩
    have hkEq : k = idx.toNat := by omega
    subst hkEq
    exact ⟨hk, hGet, hPrev⟩
  · rintro ⟨hk, hGet, hPrev⟩
    exact ⟨idx.toNat, hk, by omega, hGet, hPrev⟩

/-! ### 3. `idSubset` & `idNoDup` Queries -/

/-- Bounded short-circuiting subset check: every active entry of `t₁` in `[i, min c₁ (i + rem))`
    belongs to `t₂`. -/
@[inline] def idSubsetFrom (t₁ t₂ : IdTable ι) (c₁ c₂ : UInt64) :
    Nat → Nat → Query ι l Bool
  | _, 0 => Query.pure true
  | i, rem + 1 =>
    Query.branch (UInt64.ofNat i < c₁)
      (Query.bind (Query.word t₁.acct (t₁.elemOff i)) (fun v =>
        Query.bind (idContainsFrom t₂ c₂ v 0 t₂.cap) (fun hit =>
          Query.branch hit (idSubsetFrom t₁ t₂ c₁ c₂ (i + 1) rem) (Query.pure false))))
      (Query.pure true)

/-- Declarative subset query checking `∀ id ∈ t₁.ids x, id ∈ t₂.ids x` (0 heap). -/
@[inline] def idSubset (t₁ t₂ : IdTable ι) : Query ι l Bool :=
  Query.bind t₁.readCountQ (fun c₁ =>
    Query.bind t₂.readCountQ (fun c₂ =>
      idSubsetFrom t₁ t₂ c₁ c₂ 0 t₁.cap))

theorem idSubsetFrom_bounded (t₁ t₂ : IdTable ι) (c₁ c₂ : UInt64) (x : Query.Inputs ι)
    (ht₁ : t₁.Fits x) (ht₂ : t₂.Fits x) : ∀ i rem, i + rem ≤ t₁.cap →
      (idSubsetFrom (l := l) t₁ t₂ c₁ c₂ i rem).bounded x
  | _, 0, _ => trivial
  | i, rem + 1, hle => by
    unfold idSubsetFrom
    dsimp only [Query.branch]
    cases decide (UInt64.ofNat i < c₁) with
    | false => trivial
    | true =>
      refine ⟨t₁.fits_elem ht₁ (by omega), fun v _ =>
        ⟨idContainsFrom_bounded t₂ c₂ v x ht₂ 0 t₂.cap (by omega), fun hit _ => ?_⟩⟩
      dsimp only
      cases hit with
      | false => trivial
      | true => exact idSubsetFrom_bounded t₁ t₂ c₁ c₂ x ht₁ ht₂ (i + 1) rem (by omega)

theorem idSubset_bounded (t₁ t₂ : IdTable ι) {x : Query.Inputs ι}
    (ht₁ : t₁.Fits x) (ht₂ : t₂.Fits x) :
    (idSubset (l := l) t₁ t₂).bounded x :=
  ⟨t₁.readCountQ_bounded ht₁, fun c₁ _ =>
    ⟨t₂.readCountQ_bounded ht₂, fun c₂ _ =>
      idSubsetFrom_bounded t₁ t₂ c₁ c₂ x ht₁ ht₂ 0 t₁.cap (by omega)⟩⟩

theorem idSubsetFrom_eval (t₁ t₂ : IdTable ι) (c₁ c₂ : UInt64) (x : Query.Inputs ι)
    (ht₁ : t₁.Fits x) (ht₂ : t₂.Fits x) : ∀ i rem, i + rem ≤ t₁.cap →
      (idSubsetFrom (l := l) t₁ t₂ c₁ c₂ i rem).eval x =
        .ok (decide (∀ id ∈ t₁.idsSlice x i (Min.min (c₁.toNat - i) rem),
          id ∈ t₂.idsSlice x 0 (Min.min c₂.toNat t₂.cap)))
  | i, 0, _ => by
    simp [idSubsetFrom, Query.pure, IdTable.idsSlice_zero]
  | i, rem + 1, hle => by
    have hltIff := u64_ofNat_lt_iff (i := i) (c := c₁) (t₁.idx_lt_pow64 ht₁ (by omega))
    unfold idSubsetFrom
    dsimp only [Query.branch, Query.bind, Query.pure]
    by_cases hlt : i < c₁.toNat
    · have hDec : decide (UInt64.ofNat i < c₁) = true := decide_eq_true (hltIff.mpr hlt)
      have hMin : Min.min (c₁.toNat - i) (rem + 1) = Min.min (c₁.toNat - (i + 1)) rem + 1 := by
        omega
      rw [hMin, t₁.idsSlice_succ x i]
      have hW : (Query.word (l := l) t₁.acct (t₁.elemOff i)).eval x = .ok (t₁.getId x i) :=
        t₁.word_elem_eval ht₁ (by omega)
      have hMem := idContainsFrom_eval (l := l) t₂ c₂ (t₁.getId x i) x ht₂ 0 t₂.cap
        (Nat.zero_add _ ▸ Nat.le_refl _)
      simp only [Nat.sub_zero] at hMem
      simp only [hDec, ↓reduceIte, hW, hMem, Bind.bind, Except.bind]
      by_cases hIn : t₁.getId x i ∈ t₂.idsSlice x 0 (Min.min c₂.toNat t₂.cap)
      · have hHit : decide (t₁.getId x i ∈ t₂.idsSlice x 0 (Min.min c₂.toNat t₂.cap)) = true :=
          decide_eq_true hIn
        rw [ite_eq_left hHit]
        rw [idSubsetFrom_eval t₁ t₂ c₁ c₂ x ht₁ ht₂ (i + 1) rem (by omega)]
        apply congrArg Except.ok
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq, List.mem_cons]
        exact ⟨fun hall id hid => hid.elim (fun heq => heq ▸ hIn) (hall id),
          fun hall id hid => hall id (Or.inr hid)⟩
      · have hHit : decide (t₁.getId x i ∈ t₂.idsSlice x 0 (Min.min c₂.toNat t₂.cap)) = false :=
          decide_eq_false hIn
        rw [ite_eq_right (fun h => Bool.noConfusion (hHit.symm.trans h))]
        apply congrArg Except.ok
        symm
        rw [decide_eq_false_iff_not]
        intro hall
        exact hIn (hall (t₁.getId x i) List.mem_cons_self)
    · have hDec : decide (UInt64.ofNat i < c₁) = false := decide_eq_false (mt hltIff.mp hlt)
      have hMin0 : Min.min (c₁.toNat - i) (rem + 1) = 0 := by omega
      rw [hMin0, t₁.idsSlice_zero]
      simp [hDec]

theorem idSubset_eval (t₁ t₂ : IdTable ι) {x : Query.Inputs ι}
    (ht₁ : t₁.Fits x) (ht₂ : t₂.Fits x) :
    (idSubset (l := l) t₁ t₂).eval x = .ok (decide (∀ id ∈ t₁.ids x, id ∈ t₂.ids x)) := by
  unfold idSubset
  dsimp only [Query.bind]
  rw [t₁.readCountQ_eval x]
  simp only [Bind.bind, Except.bind]
  rw [t₂.readCountQ_eval x]
  dsimp only
  rw [idSubsetFrom_eval (l := l) t₁ t₂ (t₁.countVal x) (t₂.countVal x) x ht₁ ht₂ 0 t₁.cap (by omega)]
  apply congrArg Except.ok
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, decide_eq_true_eq, Nat.sub_zero]
  rfl

theorem idSubset_eval_iff (t₁ t₂ : IdTable ι) {x : Query.Inputs ι}
    (ht₁ : t₁.Fits x) (ht₂ : t₂.Fits x) :
    (idSubset (l := l) t₁ t₂).eval x = .ok true ↔ ∀ id ∈ t₁.ids x, id ∈ t₂.ids x := by
  rw [idSubset_eval t₁ t₂ ht₁ ht₂, Except.ok.injEq, decide_eq_true_eq]

/-- Bounded short-circuiting no-duplicate check over `[i, min count (i + rem))`. -/
@[inline] def idNoDupFrom (t : IdTable ι) (count : UInt64) :
    Nat → Nat → Query ι l Bool
  | _, 0 => Query.pure true
  | i, rem + 1 =>
    Query.branch (UInt64.ofNat i < count)
      (Query.bind (Query.word t.acct (t.elemOff i)) (fun v =>
        Query.bind (idContainsFrom t count v (i + 1) rem) (fun dup =>
          Query.branch dup (Query.pure false) (idNoDupFrom t count (i + 1) rem))))
      (Query.pure true)

/-- Declarative uniqueness query checking `(t.ids x).Nodup` (0 heap, reuses `idContainsFrom`). -/
@[inline] def idNoDup (t : IdTable ι) : Query ι l Bool :=
  Query.bind t.readCountQ (fun count =>
    idNoDupFrom t count 0 t.cap)

theorem idNoDupFrom_bounded (t : IdTable ι) (count : UInt64) (x : Query.Inputs ι)
    (ht : t.Fits x) : ∀ i rem, i + rem ≤ t.cap →
      (idNoDupFrom (l := l) t count i rem).bounded x
  | _, 0, _ => trivial
  | i, rem + 1, hle => by
    unfold idNoDupFrom
    dsimp only [Query.branch]
    cases decide (UInt64.ofNat i < count) with
    | false => trivial
    | true =>
      refine ⟨t.fits_elem ht (by omega), fun v _ =>
        ⟨idContainsFrom_bounded t count v x ht (i + 1) rem (by omega), fun dup _ => ?_⟩⟩
      dsimp only
      cases dup with
      | true => trivial
      | false => exact idNoDupFrom_bounded t count x ht (i + 1) rem (by omega)

theorem idNoDup_bounded (t : IdTable ι) {x : Query.Inputs ι} (ht : t.Fits x) :
    (idNoDup (l := l) t).bounded x :=
  ⟨t.readCountQ_bounded ht, fun count _ => idNoDupFrom_bounded t count x ht 0 t.cap (by omega)⟩

theorem idNoDupFrom_eval (t : IdTable ι) (count : UInt64) (x : Query.Inputs ι)
    (ht : t.Fits x) : ∀ i rem, i + rem ≤ t.cap →
      (idNoDupFrom (l := l) t count i rem).eval x =
        .ok (decide (t.idsSlice x i (Min.min (count.toNat - i) rem)).Nodup)
  | i, 0, _ => by
    simp [idNoDupFrom, Query.pure, IdTable.idsSlice_zero]
  | i, rem + 1, hle => by
    have hltIff := u64_ofNat_lt_iff (i := i) (c := count) (t.idx_lt_pow64 ht (by omega))
    unfold idNoDupFrom
    dsimp only [Query.branch, Query.bind, Query.pure]
    by_cases hlt : i < count.toNat
    · have hDec : decide (UInt64.ofNat i < count) = true := decide_eq_true (hltIff.mpr hlt)
      have hMin : Min.min (count.toNat - i) (rem + 1) = Min.min (count.toNat - (i + 1)) rem + 1 := by
        omega
      rw [hMin, t.idsSlice_succ x i]
      have hW : (Query.word (l := l) t.acct (t.elemOff i)).eval x = .ok (t.getId x i) :=
        t.word_elem_eval ht (by omega)
      have hDup := idContainsFrom_eval (l := l) t count (t.getId x i) x ht (i + 1) rem (by omega)
      simp only [hDec, ↓reduceIte, hW, hDup, Bind.bind, Except.bind]
      by_cases hIn : t.getId x i ∈ t.idsSlice x (i + 1) (Min.min (count.toNat - (i + 1)) rem)
      · have hD : decide (t.getId x i ∈ t.idsSlice x (i + 1) (Min.min (count.toNat - (i + 1)) rem)) = true :=
          decide_eq_true hIn
        rw [ite_eq_left hD]
        apply congrArg Except.ok
        symm
        rw [decide_eq_false_iff_not, List.nodup_cons]
        intro ⟨hNotIn, _⟩
        exact hNotIn hIn
      · have hD : decide (t.getId x i ∈ t.idsSlice x (i + 1) (Min.min (count.toNat - (i + 1)) rem)) = false :=
          decide_eq_false hIn
        rw [ite_eq_right (fun h => Bool.noConfusion (hD.symm.trans h))]
        rw [idNoDupFrom_eval t count x ht (i + 1) rem (by omega)]
        apply congrArg Except.ok
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq, List.nodup_cons]
        exact ⟨fun hnd => ⟨hIn, hnd⟩, fun ⟨_, hnd⟩ => hnd⟩
    · have hDec : decide (UInt64.ofNat i < count) = false := decide_eq_false (mt hltIff.mp hlt)
      have hMin0 : Min.min (count.toNat - i) (rem + 1) = 0 := by omega
      rw [hMin0, t.idsSlice_zero]
      simp [hDec]

theorem idNoDup_eval (t : IdTable ι) {x : Query.Inputs ι} (ht : t.Fits x) :
    (idNoDup (l := l) t).eval x = .ok (decide (t.ids x).Nodup) := by
  unfold idNoDup
  dsimp only [Query.bind]
  rw [t.readCountQ_eval x]
  simp only [Bind.bind, Except.bind]
  rw [idNoDupFrom_eval (l := l) t (t.countVal x) x ht 0 t.cap (by omega)]
  apply congrArg Except.ok
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, decide_eq_true_eq, Nat.sub_zero, IdTable.ids, IdTable.activeLen]

theorem idNoDup_eval_iff (t : IdTable ι) {x : Query.Inputs ι} (ht : t.Fits x) :
    (idNoDup (l := l) t).eval x = .ok true ↔ (t.ids x).Nodup := by
  rw [idNoDup_eval t ht, Except.ok.injEq, decide_eq_true_eq]

end Queries

end LeanSVM.Verify.DslIdTable
