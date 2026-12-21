import LeanSVM.Verify.DslIdTableCore

/-!
# LeanSVM.Verify.DslIdTable

Instruction-data copy (`idCopyFromIx`, `Writes.idCopyFromIx`, `idCopyFromIxExec`) and
canonical `Query.idContains` / `Query.idIndex` / `Query.idSubset` / `Query.idNoDup` /
`Writes.idCopyFromIx` aliases for `lean-svm#145`.

Pure Lean 4 kernel proofs, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace LeanSVM.Verify.DslIdTable

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslLoop

section CopyFromIx
variable {ι : Type} {l : Nat}

/-- Pure `List UInt64` slice decoded from instruction data `ix` starting at `ixOff`. -/
def ixIdList (ix : ByteArray) (ixOff : UInt64) (n : Nat) : List UInt64 :=
  (List.range n).map (fun i => byteArrayReadU64 ix (ixOff.toNat + 8 * i))

/-- Pure `Writes` encoding `elemOff (start + k) := ids[k]`. -/
def idWriteListLoop (t : IdTable ι) : Nat → List UInt64 → LeanSVM.Writes
  | _, [] => .nil
  | i, v :: rest => .put (t.elemOff i) v (idWriteListLoop t (i + 1) rest)

/-- Pure `Writes` writing `countOff := ids.length` and every entry of `ids` into `IdTable` `t`. -/
def idWriteList (t : IdTable ι) (ids : List UInt64) : LeanSVM.Writes :=
  .put t.countOff (UInt64.ofNat ids.length) (idWriteListLoop t 0 ids)

/-- Pure `Writes` copying `n` little-endian `u64` IDs from instruction buffer `ix` at `ixOff`
    into `IdTable` `t`. -/
def idCopyFromIxWrites (t : IdTable ι) (ix : ByteArray) (ixOff : UInt64) (n : Nat) :
    LeanSVM.Writes :=
  idWriteList t (ixIdList ix ixOff n)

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

/-- Declarative `Query` reading `n ≤ t.cap` IDs from instruction data at `ixOff` and returning
    the corresponding `LeanSVM.Writes`. -/
@[inline] def idCopyFromIxLoop (t : IdTable ι) (ixOff n : UInt64) :
    Nat → Nat → Query ι l LeanSVM.Writes
  | _, 0 => Query.pure .nil
  | i, rem + 1 =>
    Query.branch (UInt64.ofNat i < n)
      (Query.bind (Query.argAt (ixOff + UInt64.ofNat (8 * i))) (fun v =>
        Query.bind (idCopyFromIxLoop t ixOff n (i + 1) rem) (fun rest =>
          Query.pure (.put (t.elemOff i) v rest))))
      (Query.pure .nil)

@[inline] def idCopyFromIx (t : IdTable ι) (ixOff n errCap : UInt64) : Query ι l LeanSVM.Writes :=
  Query.bind (Query.check (n <= UInt64.ofNat t.cap) errCap) (fun _ =>
    Query.bind (idCopyFromIxLoop t ixOff n 0 t.cap) (fun body =>
      Query.pure (.put t.countOff n body)))

theorem idCopyFromIxLoop_bounded (t : IdTable ι) (ixOff n : UInt64) (x : Query.Inputs ι)
    (hIxFit : ixOff.toNat + 8 * n.toNat ≤ x.ix.size) (hIxLt : x.ix.size < 2 ^ 64)
    (hnLe : n.toNat ≤ t.cap) (hCapLt : t.cap < 2 ^ 64) :
    ∀ i rem, i + rem ≤ t.cap → (idCopyFromIxLoop (l := l) t ixOff n i rem).bounded x
  | _, 0, _ => trivial
  | i, rem + 1, hle => by
    have hiLt64 : i < 2 ^ 64 := by omega
    have hltIff := u64_ofNat_lt_iff (i := i) (c := n) hiLt64
    unfold idCopyFromIxLoop
    dsimp only [Query.branch]
    by_cases hlt : i < n.toNat
    · have hDec : decide (UInt64.ofNat i < n) = true := decide_eq_true (hltIff.mpr hlt)
      simp only [hDec, ↓reduceIte]
      have h8i : (UInt64.ofNat (8 * i)).toNat = 8 * i := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hAdd : (ixOff + UInt64.ofNat (8 * i)).toNat = ixOff.toNat + 8 * i := by
        rw [u64_add_toNat_noWrap (by omega), h8i]
      have hArgFit : (ixOff + UInt64.ofNat (8 * i)).toNat + 8 ≤ x.ix.size := by omega
      exact ⟨hArgFit, fun _ _ =>
        ⟨idCopyFromIxLoop_bounded t ixOff n x hIxFit hIxLt hnLe hCapLt (i + 1) rem (by omega),
          fun _ _ => trivial⟩⟩
    · have hDec : decide (UInt64.ofNat i < n) = false := decide_eq_false (mt hltIff.mp hlt)
      simp [hDec, Query.pure]

theorem idCopyFromIx_bounded (t : IdTable ι) (ixOff n errCap : UInt64) {x : Query.Inputs ι}
    (hIxFit : ixOff.toNat + 8 * n.toNat ≤ x.ix.size) (hIxLt : x.ix.size < 2 ^ 64)
    (hCapLt : t.cap < 2 ^ 64) :
    (idCopyFromIx (l := l) t ixOff n errCap).bounded x := by
  refine ⟨trivial, fun _ hChk => ?_⟩
  have hLe : n.toNat ≤ t.cap := by
    change (if decide (n ≤ UInt64.ofNat t.cap) = true then Except.ok () else Except.error errCap) =
      Except.ok () at hChk
    by_cases hc : n ≤ UInt64.ofNat t.cap
    · have h1 := UInt64.le_iff_toNat_le.mp hc
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hCapLt] at h1
      exact h1
    · simp [hc] at hChk
  exact ⟨idCopyFromIxLoop_bounded t ixOff n x hIxFit hIxLt hLe hCapLt 0 t.cap (by omega),
    fun _ _ => trivial⟩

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
    have hiLt64 : i < 2 ^ 64 := by omega
    have hltIff := u64_ofNat_lt_iff (i := i) (c := n) hiLt64
    unfold idCopyFromIxLoop
    dsimp only [Query.branch, Query.bind, Query.pure]
    by_cases hlt : i < n.toNat
    · have hDec : decide (UInt64.ofNat i < n) = true := decide_eq_true (hltIff.mpr hlt)
      have hMin : Min.min (n.toNat - i) (rem + 1) = Min.min (n.toNat - (i + 1)) rem + 1 := by omega
      have h8i : (UInt64.ofNat (8 * i)).toNat = 8 * i := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hAdd : (ixOff + UInt64.ofNat (8 * i)).toNat = ixOff.toNat + 8 * i := by
        rw [u64_add_toNat_noWrap (by omega), h8i]
      have hArg : (Query.argAt (l := l) (ixOff + UInt64.ofNat (8 * i))).eval x =
          .ok (byteArrayReadU64 x.ix (ixOff.toNat + 8 * i)) := by
        change Except.ok (byteArrayReadU64 x.ix (ixOff + UInt64.ofNat (8 * i)).toNat) = _
        rw [hAdd]
      simp only [hDec, ↓reduceIte, hArg, Bind.bind, Except.bind]
      rw [idCopyFromIxLoop_eval t ixOff n x hIxFit hIxLt hCapLt (i + 1) rem (by omega) hnLe]
      simp only [hMin, List.range_succ_eq_map, List.map_cons, List.map_map, idWriteListLoop,
        Nat.add_zero]
      congr 1
      congr 1
      congr 1
      apply List.map_congr_left
      intro k _
      exact congrArg (byteArrayReadU64 x.ix) (by omega)
    · have hDec : decide (UInt64.ofNat i < n) = false := decide_eq_false (mt hltIff.mp hlt)
      have hMin0 : Min.min (n.toNat - i) (rem + 1) = 0 := by omega
      simp [hDec, hMin0, idWriteListLoop]

theorem idCopyFromIx_eval_ok (t : IdTable ι) (ixOff n errCap : UInt64) {x : Query.Inputs ι}
    (hnLe : n.toNat ≤ t.cap) (hCapLt : t.cap < 2 ^ 64)
    (hIxFit : ixOff.toNat + 8 * n.toNat ≤ x.ix.size) (hIxLt : x.ix.size < 2 ^ 64) :
    (idCopyFromIx (l := l) t ixOff n errCap).eval x = .ok (idCopyFromIxWrites t x.ix ixOff n.toNat) := by
  have hLeU64 : decide (n ≤ UInt64.ofNat t.cap) = true := by
    rw [decide_eq_true_eq, UInt64.le_iff_toNat_le, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hCapLt]
    exact hnLe
  unfold idCopyFromIx idCopyFromIxWrites idWriteList ixIdList
  dsimp only [Query.bind, Query.check, Query.pure]
  simp only [hLeU64, ↓reduceIte, Bind.bind, Except.bind]
  rw [idCopyFromIxLoop_eval t ixOff n x hIxFit hIxLt hCapLt 0 t.cap (by omega) hnLe]
  simp only [Nat.sub_zero, Nat.min_eq_left hnLe, Nat.zero_add, List.length_map, List.length_range,
    UInt64.ofNat_toNat]

/-- Pure state transformer mirroring `idCopyFromIxExecLoop`. -/
def idCopyFromIxState (dp ixPtr baseOff ixOff n : UInt64) :
    Nat → Nat → SvmState → SvmState
  | _, 0, s => s
  | i, rem + 1, s =>
    if UInt64.ofNat i < n then
      let v := s.readU64 (ixPtr + (ixOff + UInt64.ofNat (8 * i)))
      idCopyFromIxState dp ixPtr baseOff ixOff n (i + 1) rem
        (s.writeU64 (dp + (baseOff + UInt64.ofNat (8 * i))) v)
    else
      s

/-- Zero-heap, statically unrolled executable copy of `n ≤ cap` IDs directly from `ixPtr`
    into account data pointer `dp` (strict 0-heap sBPF certifiable). -/
@[inline] def idCopyFromIxExecLoop (dp ixPtr baseOff ixOff n : UInt64) :
    Nat → Nat → SolanaM Unit
  | _, 0 => pure ()
  | i, rem + 1 =>
    if UInt64.ofNat i < n then do
      let v ← loadU64 ixPtr (ixOff + UInt64.ofNat (8 * i))
      storeU64 dp (baseOff + UInt64.ofNat (8 * i)) v
      idCopyFromIxExecLoop dp ixPtr baseOff ixOff n (i + 1) rem
    else
      pure ()

/-- Zero-heap executable copy of `n ≤ t.cap` IDs from `ix` at `ixOff` into `IdTable` `t`:
    writes `countOff := n` and `baseOff + 8*i := ix[ixOff + 8*i]` for `0 ≤ i < n`. -/
@[inline] def idCopyFromIxExec (t : IdTable ι) (ixOff n errCap : UInt64)
    (c : Query.Cursor ι) : SolanaM Unit := do
  SolanaM.require (n <= UInt64.ofNat t.cap) errCap
  let dp := AccountView.dataPtr (c.slot t.acct)
  storeU64 dp t.countOff n
  idCopyFromIxExecLoop dp c.ix.ptr t.baseOff ixOff n 0 t.cap

theorem idCopyFromIxExecLoop_eq_state (dp ixPtr baseOff ixOff n : UInt64) :
    ∀ start rem s,
      idCopyFromIxExecLoop dp ixPtr baseOff ixOff n start rem s =
        .ok () (idCopyFromIxState dp ixPtr baseOff ixOff n start rem s)
  | _, 0, _ => rfl
  | start, rem + 1, s => by
    unfold idCopyFromIxExecLoop idCopyFromIxState
    by_cases hlt : UInt64.ofNat start < n
    · rw [ite_eq_left hlt, ite_eq_left hlt]
      simp only [Bind.bind, SolanaM.bind, loadU64, storeU64]
      exact idCopyFromIxExecLoop_eq_state dp ixPtr baseOff ixOff n (start + 1) rem _
    · rw [ite_eq_right hlt, ite_eq_right hlt]
      rfl

/-- Exact readback and outside-span memory preservation for `idCopyFromIxState`. -/
theorem idCopyFromIxState_spec (dp ixPtr baseOff ixOff n : UInt64) (s : SvmState)
    (hDisj : ∀ i k, i < n.toNat → k < 8 →
      ¬ inSpan (dp + baseOff) (UInt64.ofNat (8 * n.toNat))
          (ixPtr + (ixOff + UInt64.ofNat (8 * i)) + UInt64.ofNat k))
    (hNW : dp.toNat + baseOff.toNat + 8 * n.toNat < 2 ^ 64)
    (hBaseNW : baseOff.toNat + 8 * n.toNat < 2 ^ 64) :
    ∀ start rem, start + rem ≤ n.toNat →
      let s' := idCopyFromIxState dp ixPtr baseOff ixOff n start rem s
      (∀ i, start ≤ i → i < start + rem →
        s'.readU64 (dp + (baseOff + UInt64.ofNat (8 * i))) =
          s.readU64 (ixPtr + (ixOff + UInt64.ofNat (8 * i)))) ∧
      (∀ x : UInt64,
        ¬ inSpan (dp + baseOff + UInt64.ofNat (8 * start)) (UInt64.ofNat (8 * rem)) x →
        s'.mem x = s.mem x) := by
  intro start rem hle
  induction rem generalizing start s with
  | zero =>
    exact ⟨fun i h1 h2 => absurd (Nat.lt_of_le_of_lt h1 h2) (Nat.lt_irrefl _), fun _ _ => rfl⟩
  | succ rem ih =>
    have hStartLt : start < n.toNat := by omega
    have hStartLt64 : start < 2 ^ 64 := by
      have := n.toNat_lt
      omega
    have hLtU : UInt64.ofNat start < n := (u64_ofNat_lt_iff hStartLt64).mpr hStartLt
    dsimp only
    unfold idCopyFromIxState
    rw [ite_eq_left hLtU]
    let v := s.readU64 (ixPtr + (ixOff + UInt64.ofNat (8 * start)))
    let s1 := s.writeU64 (dp + (baseOff + UInt64.ofNat (8 * start))) v
    have hPtrNat : (dp + (baseOff + UInt64.ofNat (8 * start))).toNat =
        dp.toNat + baseOff.toNat + 8 * start := by
      have h8s : (UInt64.ofNat (8 * start)).toNat = 8 * start := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hB : (baseOff + UInt64.ofNat (8 * start)).toNat = baseOff.toNat + 8 * start := by
        rw [u64_add_toNat_noWrap (by omega), h8s]
      rw [u64_add_toNat_noWrap (by omega), hB]
      omega
    have hDisj1 : ∀ i k, i < n.toNat → k < 8 →
        s1.mem (ixPtr + (ixOff + UInt64.ofNat (8 * i)) + UInt64.ofNat k) =
          s.mem (ixPtr + (ixOff + UInt64.ofNat (8 * i)) + UInt64.ofNat k) := by
      intro i k hi hk
      apply MemBytes.writeU64_mem_outside s _ _ v (by omega)
      have hNot := hDisj i k hi hk
      unfold inSpan at hNot
      have hLenN : (UInt64.ofNat (8 * n.toNat)).toNat = 8 * n.toNat := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hDpB : (dp + baseOff).toNat = dp.toNat + baseOff.toNat :=
        u64_add_toNat_noWrap (by omega)
      rw [hDpB, hLenN] at hNot
      omega
    obtain ⟨hRead, hOut⟩ := ih s1 (start + 1) (by omega)
    refine ⟨?_, ?_⟩
    · intro i h1 h2
      by_cases hiEq : i = start
      · subst hiEq
        have hEqMem : (idCopyFromIxState dp ixPtr baseOff ixOff n (i + 1) rem s1).readU64
            (dp + (baseOff + UInt64.ofNat (8 * i))) =
            s1.readU64 (dp + (baseOff + UInt64.ofNat (8 * i))) :=
          MemBytes.readU64_of_mem_eq (by omega) (fun x hx1 hx2 => by
            apply hOut x
            intro hIn
            unfold inSpan at hIn
            have hA : (dp + baseOff + UInt64.ofNat (8 * (i + 1))).toNat =
                dp.toNat + baseOff.toNat + 8 * (i + 1) := by
              have hDpB : (dp + baseOff).toNat = dp.toNat + baseOff.toNat :=
                u64_add_toNat_noWrap (by omega)
              have h8 : (UInt64.ofNat (8 * (i + 1))).toNat = 8 * (i + 1) := by
                rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
              rw [u64_add_toNat_noWrap (by omega), hDpB, h8]
            rw [hA] at hIn
            omega)
        rw [hEqMem]
        exact MemBytes.readU64_writeU64_self s _ v
      · rw [hRead i (by omega) (by omega)]
        exact MemBytes.readU64_congr (fun k hk => hDisj1 i k (by omega) hk)
    · intro x hxOut
      have hDpB : (dp + baseOff).toNat = dp.toNat + baseOff.toNat :=
        u64_add_toNat_noWrap (by omega)
      have h8s : (UInt64.ofNat (8 * start)).toNat = 8 * start := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have h8s1 : (UInt64.ofNat (8 * (start + 1))).toNat = 8 * (start + 1) := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have h8r : (UInt64.ofNat (8 * rem)).toNat = 8 * rem := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have h8r1 : (UInt64.ofNat (8 * (rem + 1))).toNat = 8 * (rem + 1) := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hA0 : (dp + baseOff + UInt64.ofNat (8 * start)).toNat =
          dp.toNat + baseOff.toNat + 8 * start := by
        rw [u64_add_toNat_noWrap (by omega), hDpB, h8s]
      have hA1 : (dp + baseOff + UInt64.ofNat (8 * (start + 1))).toNat =
          dp.toNat + baseOff.toNat + 8 * (start + 1) := by
        rw [u64_add_toNat_noWrap (by omega), hDpB, h8s1]
      have hOutNext : ¬ inSpan (dp + baseOff + UInt64.ofNat (8 * (start + 1)))
          (UInt64.ofNat (8 * rem)) x := by
        intro hIn
        apply hxOut
        unfold inSpan at hIn ⊢
        rw [hA1, h8r] at hIn
        rw [hA0, h8r1]
        omega
      rw [hOut x hOutNext]
      have hPtrNW : (dp + (baseOff + UInt64.ofNat (8 * start))).toNat + 8 ≤ 2 ^ 64 := by omega
      apply MemBytes.writeU64_mem_outside s _ x v hPtrNW
      unfold inSpan at hxOut
      rw [hA0, h8r1] at hxOut
      omega

end CopyFromIx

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

/-- Alias `Writes.idCopyFromIx` (`lean-svm#145`): pure `Writes` copying `n` u64 IDs from `ix`. -/
abbrev idCopyFromIx {ι : Type} (t : LeanSVM.Verify.DslIdTable.IdTable ι)
    (ix : ByteArray) (ixOff : UInt64) (n : Nat) : LeanSVM.Writes :=
  LeanSVM.Verify.DslIdTable.idCopyFromIxWrites t ix ixOff n

end LeanSVM.Writes
