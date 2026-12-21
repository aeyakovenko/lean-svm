import LeanSVM.Verify.DslIdTableExec

/-!
# LeanSVM.Verify.DslIdTable

`idIndexOrFail` specifications, declarative `Query` copy builders (`idCopyFromIx`,
`idCopyFromIxByte`), and canonical `Query.id*` / `Writes.idCopyFromIx` /
`ByteWrites.idCopyFromIx` aliases (`lean-svm#145`).

Pure Lean 4 kernel proofs, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace LeanSVM.Verify.DslIdTable

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslLoop

section IndexOrFailSpecs
variable {ι : Type} {l : Nat}

private theorem listFindIdx_le_cap (t : IdTable ι) (target : UInt64) (x : Query.Inputs ι) :
    listFindIdx (t.ids x) target 0 t.cap ≤ t.cap := by
  have hLen : (t.ids x).length ≤ t.cap := by
    rw [t.ids_length]
    exact Nat.min_le_right _ _
  have hAux : ∀ (xs : List UInt64) (base miss : Nat), base + xs.length ≤ miss →
      listFindIdx xs target base miss ≤ miss := by
    intro xs
    induction xs with
    | nil =>
      intro _ _ _
      exact Nat.le_refl _
    | cons v rest ih =>
      intro base miss hle
      unfold listFindIdx
      simp only [List.length_cons] at hle
      cases (v == target) with
      | true =>
        simp only [↓reduceIte]
        omega
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih (base + 1) miss (by omega)
  exact hAux (t.ids x) 0 t.cap (by omega)

theorem idIndexOrFail_eval_ok_iff (t : IdTable ι) (target err idx : UInt64)
    {x : Query.Inputs ι} (ht : t.Fits x) :
    (idIndexOrFail (l := l) t target err).eval x = .ok idx ↔
      ∃ (hk : idx.toNat < (t.ids x).length),
        (t.ids x)[idx.toNat]'hk = target ∧
        ∀ (j : Nat) (hj : j < idx.toNat),
          (t.ids x)[j]'(Nat.lt_trans hj hk) ≠ target := by
  have hCap : t.cap < 2 ^ 64 := by
    have ⟨_, hB, hSz⟩ := ht
    omega
  have hCapNat : (UInt64.ofNat t.cap).toNat = t.cap := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hCap]
  have hFindLe := listFindIdx_le_cap t target x
  have hFindNat : (UInt64.ofNat (listFindIdx (t.ids x) target 0 t.cap)).toNat =
      listFindIdx (t.ids x) target 0 t.cap := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  unfold idIndexOrFail
  dsimp only [Query.bind, Query.check, Query.pure]
  rw [idIndex_eval t target ht]
  simp only [Bind.bind, Except.bind]
  by_cases hLt : UInt64.ofNat (listFindIdx (t.ids x) target 0 t.cap) < UInt64.ofNat t.cap
  · have hLtNat : listFindIdx (t.ids x) target 0 t.cap < t.cap := by
      rwa [UInt64.lt_iff_toNat_lt, hFindNat, hCapNat] at hLt
    have hDec : decide (UInt64.ofNat (listFindIdx (t.ids x) target 0 t.cap) <
        UInt64.ofNat t.cap) = true := decide_eq_true hLt
    simp only [hDec, ↓reduceIte, Except.ok.injEq]
    constructor
    · intro hEq
      have hIdxLt : idx.toNat < t.cap := by
        rw [← hEq, hFindNat]
        exact hLtNat
      exact (idIndex_eval_found_iff (l := l) t target idx ht hIdxLt).mp (by
        rw [idIndex_eval (l := l) t target ht, hEq])
    · rintro ⟨hk, hGet, hPrev⟩
      have hIdxLt : idx.toNat < t.cap := by
        have := t.ids_length x
        have : t.activeLen x ≤ t.cap := Nat.min_le_right _ _
        omega
      have hFound := (idIndex_eval_found_iff (l := l) t target idx ht hIdxLt).mpr ⟨hk, hGet, hPrev⟩
      rw [idIndex_eval (l := l) t target ht, Except.ok.injEq] at hFound
      exact hFound
  · have hEqMiss : listFindIdx (t.ids x) target 0 t.cap = t.cap := by
      have : ¬ (listFindIdx (t.ids x) target 0 t.cap < t.cap) := by
        rwa [UInt64.lt_iff_toNat_lt, hFindNat, hCapNat] at hLt
      omega
    have hDec : decide (UInt64.ofNat (listFindIdx (t.ids x) target 0 t.cap) <
        UInt64.ofNat t.cap) = false := decide_eq_false hLt
    simp only [hDec, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff]
    rintro ⟨hk, hGet, _⟩
    have hNotIn : target ∉ t.ids x := (idIndex_eval_miss_iff (l := l) t target ht).mp (by
      rw [idIndex_eval (l := l) t target ht, hEqMiss])
    exact hNotIn (List.mem_iff_getElem.mpr ⟨idx.toNat, hk, hGet⟩)

theorem idIndexOrFail_eval_err_iff (t : IdTable ι) (target err : UInt64)
    {x : Query.Inputs ι} (ht : t.Fits x) :
    (idIndexOrFail (l := l) t target err).eval x = .error err ↔ target ∉ t.ids x := by
  have hCap : t.cap < 2 ^ 64 := by
    have ⟨_, hB, hSz⟩ := ht
    omega
  have hCapNat : (UInt64.ofNat t.cap).toNat = t.cap := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hCap]
  have hFindLe := listFindIdx_le_cap t target x
  have hFindNat : (UInt64.ofNat (listFindIdx (t.ids x) target 0 t.cap)).toNat =
      listFindIdx (t.ids x) target 0 t.cap := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hMiss := idIndex_eval_miss_iff (l := l) t target ht
  rw [idIndex_eval t target ht, Except.ok.injEq] at hMiss
  unfold idIndexOrFail
  dsimp only [Query.bind, Query.check, Query.pure]
  rw [idIndex_eval t target ht]
  simp only [Bind.bind, Except.bind]
  by_cases hLt : UInt64.ofNat (listFindIdx (t.ids x) target 0 t.cap) < UInt64.ofNat t.cap
  · have hDec : decide (UInt64.ofNat (listFindIdx (t.ids x) target 0 t.cap) <
        UInt64.ofNat t.cap) = true := decide_eq_true hLt
    have hNe : UInt64.ofNat (listFindIdx (t.ids x) target 0 t.cap) ≠ UInt64.ofNat t.cap :=
      fun heq => by
        rw [UInt64.lt_iff_toNat_lt, heq] at hLt
        exact Nat.lt_irrefl _ hLt
    simp only [hDec, ↓reduceIte, reduceCtorEq, false_iff]
    exact fun hNot => hNe (hMiss.mpr hNot)
  · have hDec : decide (UInt64.ofNat (listFindIdx (t.ids x) target 0 t.cap) <
        UInt64.ofNat t.cap) = false := decide_eq_false hLt
    have hEqMiss : listFindIdx (t.ids x) target 0 t.cap = t.cap := by
      have : ¬ (listFindIdx (t.ids x) target 0 t.cap < t.cap) := by
        rwa [UInt64.lt_iff_toNat_lt, hFindNat, hCapNat] at hLt
      omega
    simp only [hDec, Bool.false_eq_true, ↓reduceIte, true_iff]
    exact hMiss.mp (congrArg UInt64.ofNat hEqMiss)

end IndexOrFailSpecs

/-! ### 6. Declarative `Query` Copy Builders (`idCopyFromIx`, `idCopyFromIxByte`) -/

section CopyQueries
variable {ι : Type} {l : Nat}

theorem idWriteListLoop_words (t : IdTable ι) (start : Nat) (ids : List UInt64) :
    (idWriteListLoop t start ids).words =
      (List.range ids.length).zipWith (fun k v => (t.elemOff (start + k), v)) ids := by
  induction ids generalizing start with
  | nil => rfl
  | cons v rest ih =>
    simp only [idWriteListLoop, LeanSVM.Writes.put, List.length_cons, List.range_succ_eq_map,
      List.zipWith_cons_cons, Nat.add_zero]
    congr 1
    rw [ih (start + 1)]
    have hmap : ∀ (xs : List Nat) (ys : List UInt64),
        List.zipWith (fun k v => (t.elemOff (start + k), v)) (xs.map (· + 1)) ys =
        List.zipWith (fun k v => (t.elemOff (start + 1 + k), v)) xs ys := by
      intro xs
      induction xs with
      | nil =>
        intro ys
        cases ys with
        | nil => rfl
        | cons _ _ => rfl
      | cons a as iha =>
        intro ys
        cases ys with
        | nil => rfl
        | cons b bs =>
          have hEq : start + (a + 1) = start + 1 + a := by omega
          simp only [List.map_cons, List.zipWith_cons_cons, hEq]
          rw [iha bs]
    exact (hmap (List.range rest.length) rest).symm

/-- Declarative `Query` reading `n ≤ t.countCap` IDs from instruction data at `ixOff` and returning
    the corresponding `LeanSVM.Writes` (word payload). -/
@[inline] def idCopyFromIxLoop (t : IdTable ι) (ixOff n : UInt64) :
    Nat → Nat → Query ι l LeanSVM.Writes
  | _, 0 => Query.pure .nil
  | i, rem + 1 =>
    Query.branch (UInt64.ofNat i < n)
      (Query.bind (Query.argAt (ixOff + UInt64.ofNat (8 * i))) (fun v =>
        Query.bind (idCopyFromIxLoop t ixOff n (i + 1) rem) (fun rest =>
          Query.pure (.put (t.elemOff i) v rest))))
      (Query.pure .nil)

/-- Word-only `Query` copy builder restricted to `.u64` tables (`hW : t.countWidth = .u64`).
    For `.u8` count-width tables use `idCopyFromIxByte` or `idCopyFromIxExec`. -/
@[inline] def idCopyFromIx (t : IdTable ι) (_hW : t.countWidth = .u64)
    (ixOff n errCap : UInt64) : Query ι l LeanSVM.Writes :=
  Query.bind (Query.check (n <= UInt64.ofNat t.countCap) errCap) (fun _ =>
    Query.bind (idCopyFromIxLoop t ixOff n 0 t.cap) (fun body =>
      Query.pure (.put t.countOff n body)))

/-- Count-width-aware declarative `Query` returning `DslLoop.ByteWrites` (byte-preserving for `.u8`,
    full 8-byte count for `.u64`). -/
@[inline] def idCopyFromIxByteLoop (t : IdTable ι) (ixOff n : UInt64) :
    Nat → Nat → Query ι l DslLoop.ByteWrites
  | _, 0 => Query.pure .nil
  | i, rem + 1 =>
    Query.branch (UInt64.ofNat i < n)
      (Query.bind (Query.argAt (ixOff + UInt64.ofNat (8 * i))) (fun v =>
        Query.bind (idCopyFromIxByteLoop t ixOff n (i + 1) rem) (fun rest =>
          Query.pure (putU64ByteWrites (t.elemOff i) v rest))))
      (Query.pure .nil)

@[inline] def idCopyFromIxByte (t : IdTable ι) (ixOff n errCap : UInt64) :
    Query ι l DslLoop.ByteWrites :=
  Query.bind (Query.check (n <= UInt64.ofNat t.countCap) errCap) (fun _ =>
    Query.bind (idCopyFromIxByteLoop t ixOff n 0 t.cap) (fun body =>
      Query.pure (putCountByteWrites t n body)))

theorem idCopyFromIxLoop_bounded (t : IdTable ι) (ixOff n : UInt64) (x : Query.Inputs ι)
    (hIxFit : ixOff.toNat + 8 * n.toNat ≤ x.ix.size) (hIxLt : x.ix.size < 2 ^ 64)
    (hnLe : n.toNat ≤ t.cap) (hCapLt : t.cap < 2 ^ 64) :
    ∀ i rem, i + rem ≤ t.cap →
      (idCopyFromIxLoop (l := l) t ixOff n i rem).bounded x
  | _, 0, _ => trivial
  | i, rem + 1, hle => by
    have hltIff := u64_ofNat_lt_iff (i := i) (c := n) (by omega)
    unfold idCopyFromIxLoop
    dsimp only [Query.branch]
    by_cases hlt : i < n.toNat
    · have hDec : decide (UInt64.ofNat i < n) = true := decide_eq_true (hltIff.mpr hlt)
      simp only [hDec, ↓reduceIte]
      have h8i : (UInt64.ofNat (8 * i)).toNat = 8 * i := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hOff : (ixOff + UInt64.ofNat (8 * i)).toNat = ixOff.toNat + 8 * i := by
        rw [u64_add_toNat_noWrap (by omega), h8i]
      refine ⟨?_, fun _ _ =>
        ⟨idCopyFromIxLoop_bounded t ixOff n x hIxFit hIxLt hnLe hCapLt (i + 1) rem (by omega),
         fun _ _ => trivial⟩⟩
      change (ixOff + UInt64.ofNat (8 * i)).toNat + 8 ≤ x.ix.size
      rw [hOff]
      omega
    · have hDec : decide (UInt64.ofNat i < n) = false := decide_eq_false (mt hltIff.mp hlt)
      simp only [hDec, Bool.false_eq_true, ↓reduceIte]
      trivial

theorem idCopyFromIxLoop_eval (t : IdTable ι) (ixOff n : UInt64) (x : Query.Inputs ι)
    (hIxFit : ixOff.toNat + 8 * n.toNat ≤ x.ix.size) (hIxLt : x.ix.size < 2 ^ 64)
    (hCapLt : t.cap < 2 ^ 64) :
    ∀ i rem, i + rem ≤ t.cap → n.toNat ≤ t.cap →
      (idCopyFromIxLoop (l := l) t ixOff n i rem).eval x =
        .ok (idWriteListLoop t i ((List.range (Min.min (n.toNat - i) rem)).map
          (fun k => byteArrayReadU64 x.ix (ixOff.toNat + 8 * (i + k)))))
  | i, 0, _, _ => by
    simp [idCopyFromIxLoop, Query.pure, idWriteListLoop]
  | i, rem + 1, hle, hnLe => by
    have hltIff := u64_ofNat_lt_iff (i := i) (c := n) (by omega)
    unfold idCopyFromIxLoop
    dsimp only [Query.branch, Query.bind, Query.pure]
    by_cases hlt : i < n.toNat
    · have hDec : decide (UInt64.ofNat i < n) = true := decide_eq_true (hltIff.mpr hlt)
      have hMin : Min.min (n.toNat - i) (rem + 1) = Min.min (n.toNat - (i + 1)) rem + 1 := by
        omega
      have h8i : (UInt64.ofNat (8 * i)).toNat = 8 * i := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hOff : (ixOff + UInt64.ofNat (8 * i)).toNat = ixOff.toNat + 8 * i := by
        rw [u64_add_toNat_noWrap (by omega), h8i]
      have hArg : (Query.argAt (ι := ι) (l := l) (ixOff + UInt64.ofNat (8 * i))).eval x =
          .ok (byteArrayReadU64 x.ix (ixOff.toNat + 8 * i)) := by
        change Except.ok (byteArrayReadU64 x.ix (ixOff + UInt64.ofNat (8 * i)).toNat) = _
        rw [hOff]
      simp only [hDec, ↓reduceIte, hArg, Bind.bind, Except.bind]
      rw [idCopyFromIxLoop_eval t ixOff n x hIxFit hIxLt hCapLt (i + 1) rem (by omega) hnLe]
      simp only [hMin, List.range_succ_eq_map, List.map_cons,
        List.map_map, Nat.add_zero, idWriteListLoop]
      apply congrArg Except.ok
      apply congrArg (LeanSVM.Writes.put (t.elemOff i) _)
      apply congrArg (idWriteListLoop t (i + 1))
      apply List.map_congr_left
      intro k _
      exact congrArg (byteArrayReadU64 x.ix) (by omega)
    · have hDec : decide (UInt64.ofNat i < n) = false := decide_eq_false (mt hltIff.mp hlt)
      have hMin0 : Min.min (n.toNat - i) (rem + 1) = 0 := by omega
      simp [hDec, hMin0, idWriteListLoop]

theorem idCopyFromIx_eval_ok (t : IdTable ι) (hW : t.countWidth = .u64)
    (ixOff n errCap : UInt64) {x : Query.Inputs ι}
    (hnLe : n.toNat ≤ t.countCap) (hCapLt : t.cap < 2 ^ 64)
    (hIxFit : ixOff.toNat + 8 * n.toNat ≤ x.ix.size) (hIxLt : x.ix.size < 2 ^ 64) :
    (idCopyFromIx (l := l) t hW ixOff n errCap).eval x =
      .ok (idCopyFromIxWrites t hW x.ix ixOff n.toNat) := by
  have hCountCapLe := t.countCap_le_cap
  have hLeU64 : decide (n ≤ UInt64.ofNat t.countCap) = true := by
    rw [decide_eq_true_eq, UInt64.le_iff_toNat_le, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (by omega)]
    exact hnLe
  unfold idCopyFromIx idCopyFromIxWrites idWriteList ixIdList
  dsimp only [Query.bind, Query.check, Query.pure]
  simp only [hLeU64, ↓reduceIte, Bind.bind, Except.bind]
  rw [idCopyFromIxLoop_eval t ixOff n x hIxFit hIxLt hCapLt 0 t.cap (by omega) (by omega)]
  simp only [Nat.sub_zero, Nat.min_eq_left (Nat.le_trans hnLe hCountCapLe), Nat.zero_add,
    List.length_map, List.length_range, UInt64.ofNat_toNat]

theorem idCopyFromIxByteLoop_eval (t : IdTable ι) (ixOff n : UInt64) (x : Query.Inputs ι)
    (hIxFit : ixOff.toNat + 8 * n.toNat ≤ x.ix.size) (hIxLt : x.ix.size < 2 ^ 64)
    (hCapLt : t.cap < 2 ^ 64) :
    ∀ i rem, i + rem ≤ t.cap → n.toNat ≤ t.cap →
      (idCopyFromIxByteLoop (l := l) t ixOff n i rem).eval x =
        .ok (idWriteByteListLoop t i ((List.range (Min.min (n.toNat - i) rem)).map
          (fun k => byteArrayReadU64 x.ix (ixOff.toNat + 8 * (i + k)))))
  | i, 0, _, _ => by
    simp [idCopyFromIxByteLoop, Query.pure, idWriteByteListLoop]
  | i, rem + 1, hle, hnLe => by
    have hltIff := u64_ofNat_lt_iff (i := i) (c := n) (by omega)
    unfold idCopyFromIxByteLoop
    dsimp only [Query.branch, Query.bind, Query.pure]
    by_cases hlt : i < n.toNat
    · have hDec : decide (UInt64.ofNat i < n) = true := decide_eq_true (hltIff.mpr hlt)
      have hMin : Min.min (n.toNat - i) (rem + 1) = Min.min (n.toNat - (i + 1)) rem + 1 := by
        omega
      have h8i : (UInt64.ofNat (8 * i)).toNat = 8 * i := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hOff : (ixOff + UInt64.ofNat (8 * i)).toNat = ixOff.toNat + 8 * i := by
        rw [u64_add_toNat_noWrap (by omega), h8i]
      have hArg : (Query.argAt (ι := ι) (l := l) (ixOff + UInt64.ofNat (8 * i))).eval x =
          .ok (byteArrayReadU64 x.ix (ixOff.toNat + 8 * i)) := by
        change Except.ok (byteArrayReadU64 x.ix (ixOff + UInt64.ofNat (8 * i)).toNat) = _
        rw [hOff]
      simp only [hDec, ↓reduceIte, hArg, Bind.bind, Except.bind]
      rw [idCopyFromIxByteLoop_eval t ixOff n x hIxFit hIxLt hCapLt (i + 1) rem (by omega) hnLe]
      simp only [hMin, List.range_succ_eq_map, List.map_cons,
        List.map_map, Nat.add_zero, idWriteByteListLoop]
      apply congrArg Except.ok
      apply congrArg (putU64ByteWrites (t.elemOff i) _)
      apply congrArg (idWriteByteListLoop t (i + 1))
      apply List.map_congr_left
      intro k _
      exact congrArg (byteArrayReadU64 x.ix) (by omega)
    · have hDec : decide (UInt64.ofNat i < n) = false := decide_eq_false (mt hltIff.mp hlt)
      have hMin0 : Min.min (n.toNat - i) (rem + 1) = 0 := by omega
      simp [hDec, hMin0, idWriteByteListLoop]

theorem idCopyFromIxByte_eval_ok (t : IdTable ι) (ixOff n errCap : UInt64) {x : Query.Inputs ι}
    (hnLe : n.toNat ≤ t.countCap) (hCapLt : t.cap < 2 ^ 64)
    (hIxFit : ixOff.toNat + 8 * n.toNat ≤ x.ix.size) (hIxLt : x.ix.size < 2 ^ 64) :
    (idCopyFromIxByte (l := l) t ixOff n errCap).eval x =
      .ok (idCopyFromIxBytes t x.ix ixOff n.toNat) := by
  have hCountCapLe := t.countCap_le_cap
  have hLeU64 : decide (n ≤ UInt64.ofNat t.countCap) = true := by
    rw [decide_eq_true_eq, UInt64.le_iff_toNat_le, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (by omega)]
    exact hnLe
  unfold idCopyFromIxByte idCopyFromIxBytes idWriteByteList ixIdList
  dsimp only [Query.bind, Query.check, Query.pure]
  simp only [hLeU64, ↓reduceIte, Bind.bind, Except.bind]
  rw [idCopyFromIxByteLoop_eval t ixOff n x hIxFit hIxLt hCapLt 0 t.cap (by omega) (by omega)]
  simp only [Nat.sub_zero, Nat.min_eq_left (Nat.le_trans hnLe hCountCapLe), Nat.zero_add,
    List.length_map, List.length_range, UInt64.ofNat_toNat]

end CopyQueries

end LeanSVM.Verify.DslIdTable

namespace LeanSVM.Verify.Query

/-- Alias `Query.idContains` (`lean-svm#145`). -/
@[inline] abbrev idContains {ι : Type} {l : Nat} (t : LeanSVM.Verify.DslIdTable.IdTable ι)
    (target : UInt64) : Query ι l Bool :=
  LeanSVM.Verify.DslIdTable.idContains t target

/-- Alias `Query.idIndex` (`lean-svm#145`). -/
@[inline] abbrev idIndex {ι : Type} {l : Nat} (t : LeanSVM.Verify.DslIdTable.IdTable ι)
    (target : UInt64) : Query ι l UInt64 :=
  LeanSVM.Verify.DslIdTable.idIndex t target

/-- Alias `Query.idIndexOrFail` (`lean-svm#145`). -/
@[inline] abbrev idIndexOrFail {ι : Type} {l : Nat} (t : LeanSVM.Verify.DslIdTable.IdTable ι)
    (target err : UInt64) : Query ι l UInt64 :=
  LeanSVM.Verify.DslIdTable.idIndexOrFail t target err

/-- Alias `Query.idSubset` (`lean-svm#145`). -/
@[inline] abbrev idSubset {ι : Type} {l : Nat} (t₁ t₂ : LeanSVM.Verify.DslIdTable.IdTable ι) :
    Query ι l Bool :=
  LeanSVM.Verify.DslIdTable.idSubset t₁ t₂

/-- Alias `Query.idNoDup` (`lean-svm#145`). -/
@[inline] abbrev idNoDup {ι : Type} {l : Nat} (t : LeanSVM.Verify.DslIdTable.IdTable ι) :
    Query ι l Bool :=
  LeanSVM.Verify.DslIdTable.idNoDup t

end LeanSVM.Verify.Query

namespace LeanSVM.Writes

/-- Alias `Writes.idCopyFromIx` (`lean-svm#145`): pure `Writes` copying `n` u64 IDs from `ix`
    into a `.u64` count-width table (`hW : t.countWidth = .u64`). For `.u8` tables use
    `ByteWrites.idCopyFromIx`. -/
abbrev idCopyFromIx {ι : Type} (t : LeanSVM.Verify.DslIdTable.IdTable ι)
    (hW : t.countWidth = .u64) (ix : ByteArray) (ixOff : UInt64) (n : Nat) : LeanSVM.Writes :=
  LeanSVM.Verify.DslIdTable.idCopyFromIxWrites t hW ix ixOff n

end LeanSVM.Writes

namespace LeanSVM.Verify.DslLoop.ByteWrites

/-- Alias `ByteWrites.idCopyFromIx` (`lean-svm#145`): count-width-aware byte writes copying `n`
    IDs from `ix` (`1B` count for `.u8`, `8B` count for `.u64`). -/
abbrev idCopyFromIx {ι : Type} (t : LeanSVM.Verify.DslIdTable.IdTable ι)
    (ix : ByteArray) (ixOff : UInt64) (n : Nat) : LeanSVM.Verify.DslLoop.ByteWrites :=
  LeanSVM.Verify.DslIdTable.idCopyFromIxBytes t ix ixOff n

end LeanSVM.Verify.DslLoop.ByteWrites
