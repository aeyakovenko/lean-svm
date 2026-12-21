import LeanSVM.Verify.DslIdTableCore

/-!
# LeanSVM.Verify.DslIdTableExec

Count-width-aware byte/word write specs (`idCopyFromIxWrites`, `idCopyFromIxBytes`) and zero-heap
executable `idCopyFromIxExec` with full wrapper-level refinement for every `n ≤ t.countCap`
(including partial copies `n < cap`, exact over-cap rejection, adjacent-byte preservation for `.u8`,
and exact `SvmState` equality to `Contract.writeWords` and `DslLoop.writeBytes`, `lean-svm#145`).

Pure Lean 4 kernel proofs, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace LeanSVM.Verify.DslIdTable

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslLoop
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.HandlerContract.Contract

section ExecCopy
variable {ι : Type}

/-- Pure `List UInt64` slice decoded from instruction data `ix` starting at `ixOff`. -/
def ixIdList (ix : ByteArray) (ixOff : UInt64) (n : Nat) : List UInt64 :=
  (List.range n).map (fun i => byteArrayReadU64 ix (ixOff.toNat + 8 * i))

/-- Pure `Writes` encoding `elemOff (start + k) := ids[k]`. -/
def idWriteListLoop (t : IdTable ι) : Nat → List UInt64 → LeanSVM.Writes
  | _, [] => .nil
  | i, v :: rest => .put (t.elemOff i) v (idWriteListLoop t (i + 1) rest)

/-- Pure `Writes` writing `countOff := ids.length` (as `u64`) and every entry of `ids`.
    Restricted to `.u64` count-width tables via `hW : t.countWidth = .u64` so `.u8` tables can never
    emit an 8-byte `storeU64` count write (use `idWriteByteList` / `ByteWrites.idCopyFromIx` for
    `.u8` tables). -/
def idWriteList (t : IdTable ι) (_hW : t.countWidth = .u64) (ids : List UInt64) : LeanSVM.Writes :=
  .put t.countOff (UInt64.ofNat ids.length) (idWriteListLoop t 0 ids)

/-- Pure `Writes` copying `n` little-endian `u64` IDs from `ix` at `ixOff` into `.u64` table `t`. -/
def idCopyFromIxWrites (t : IdTable ι) (hW : t.countWidth = .u64)
    (ix : ByteArray) (ixOff : UInt64) (n : Nat) : LeanSVM.Writes :=
  idWriteList t hW (ixIdList ix ixOff n)

/-- Prepend the 8 little-endian bytes of `v` at `off .. off + 7` onto a `ByteWrites` list. -/
@[inline] def putU64ByteWrites (off v : UInt64) (next : DslLoop.ByteWrites) : DslLoop.ByteWrites :=
  .put (off + 0) v.toUInt8
    (.put (off + 1) (v >>> 8).toUInt8
      (.put (off + 2) (v >>> 16).toUInt8
        (.put (off + 3) (v >>> 24).toUInt8
          (.put (off + 4) (v >>> 32).toUInt8
            (.put (off + 5) (v >>> 40).toUInt8
              (.put (off + 6) (v >>> 48).toUInt8
                (.put (off + 7) (v >>> 56).toUInt8 next)))))))

/-- Prepend the exact count-width write for `n` (`1` byte for `.u8`, `8` bytes for `.u64`). -/
@[inline] def putCountByteWrites (t : IdTable ι) (n : UInt64) (next : DslLoop.ByteWrites) :
    DslLoop.ByteWrites :=
  match t.countWidth with
  | .u8 => .put t.countOff n.toUInt8 next
  | .u64 => putU64ByteWrites t.countOff n next

/-- Pure `ByteWrites` encoding `elemOff (start + k) := ids[k]` as little-endian bytes. -/
def idWriteByteListLoop (t : IdTable ι) : Nat → List UInt64 → DslLoop.ByteWrites
  | _, [] => .nil
  | i, v :: rest => putU64ByteWrites (t.elemOff i) v (idWriteByteListLoop t (i + 1) rest)

/-- Count-width-aware `ByteWrites` writing `count` (`1B` for `.u8`, `8B` for `.u64`) and all `ids`. -/
def idWriteByteList (t : IdTable ι) (ids : List UInt64) : DslLoop.ByteWrites :=
  putCountByteWrites t (UInt64.ofNat ids.length) (idWriteByteListLoop t 0 ids)

/-- Count-width-aware `ByteWrites` copying `n` IDs from `ix` at `ixOff` into `IdTable` `t`. -/
def idCopyFromIxBytes (t : IdTable ι) (ix : ByteArray) (ixOff : UInt64) (n : Nat) :
    DslLoop.ByteWrites :=
  idWriteByteList t (ixIdList ix ixOff n)

/-- Count-width-aware executable store of the length field (`storeU8` for `.u8`, `storeU64` for `.u64`). -/
@[inline] def IdTable.writeCountExec (t : IdTable ι) (dp n : UInt64) : SolanaM Unit :=
  match t.countWidth with
  | .u8 => storeU8 dp t.countOff n.toUInt8
  | .u64 => storeU64 dp t.countOff n

/-- Pure `SvmState` mirror of `IdTable.writeCountExec`. -/
def IdTable.writeCountState (t : IdTable ι) (dp n : UInt64) (s : SvmState) : SvmState :=
  match t.countWidth with
  | .u8 => s.writeU8 (dp + t.countOff) n.toUInt8
  | .u64 => s.writeU64 (dp + t.countOff) n

/-- Read the count field back from `SvmState` according to `t.countWidth`. -/
def IdTable.readCountState (t : IdTable ι) (dp : UInt64) (s : SvmState) : UInt64 :=
  match t.countWidth with
  | .u8 => (s.readU8 (dp + t.countOff)).toUInt64
  | .u64 => s.readU64 (dp + t.countOff)

theorem IdTable.countCap_le_cap (t : IdTable ι) : t.countCap ≤ t.cap := by
  unfold IdTable.countCap
  cases t.countWidth with
  | u8 => exact Nat.min_le_left _ _
  | u64 => exact Nat.le_refl _

theorem IdTable.writeCountExec_eq (t : IdTable ι) (dp n : UInt64) (s : SvmState) :
    t.writeCountExec dp n s = .ok () (t.writeCountState dp n s) := by
  unfold IdTable.writeCountExec IdTable.writeCountState
  cases t.countWidth with
  | u8 => rfl
  | u64 => rfl

theorem IdTable.readCountState_writeCountState (t : IdTable ι) (dp n : UInt64) (s : SvmState)
    (hnFit : t.countWidth = .u8 → n.toNat < 256) :
    t.readCountState dp (t.writeCountState dp n s) = n := by
  unfold IdTable.readCountState IdTable.writeCountState
  cases hw : t.countWidth with
  | u8 =>
    rw [MemBytes.readU8_writeU8_self]
    apply UInt64.toNat_inj.mp
    rw [UInt8.toNat_toUInt64, UInt64.toNat_toUInt8, Nat.mod_eq_of_lt (hnFit hw)]
  | u64 =>
    exact MemBytes.readU64_writeU64_self s (dp + t.countOff) n

theorem IdTable.writeCountState_mem_outside (t : IdTable ι) (dp n x : UInt64) (s : SvmState)
    (hNW : (dp + t.countOff).toNat + t.countSize ≤ 2 ^ 64)
    (hOut : ¬ inSpan (dp + t.countOff) (UInt64.ofNat t.countSize) x) :
    (t.writeCountState dp n s).mem x = s.mem x := by
  unfold IdTable.writeCountState IdTable.countSize at *
  unfold inSpan at hOut
  cases hw : t.countWidth with
  | u8 =>
    rw [hw] at hOut
    apply MemBytes.writeU8_mem_outside s (dp + t.countOff) x n.toUInt8
    have h1 : (UInt64.ofNat 1).toNat = 1 := rfl
    rw [h1] at hOut
    intro heq
    apply hOut
    rw [heq]
    omega
  | u64 =>
    rw [hw] at hNW hOut
    have h8 : (UInt64.ofNat 8).toNat = 8 := rfl
    rw [h8] at hOut
    exact MemBytes.writeU64_mem_outside s (dp + t.countOff) x n hNW (by omega)

private theorem u64_byte_eq_u32_byte (v : UInt64) :
    v.toUInt32.toUInt16.toUInt8 = v.toUInt8 ∧
    (v.toUInt32.toUInt16 >>> 8).toUInt8 = (v >>> 8).toUInt8 ∧
    (v.toUInt32 >>> 16).toUInt16.toUInt8 = (v >>> 16).toUInt8 ∧
    ((v.toUInt32 >>> 16).toUInt16 >>> 8).toUInt8 = (v >>> 24).toUInt8 ∧
    (v >>> 32).toUInt32.toUInt16.toUInt8 = (v >>> 32).toUInt8 ∧
    ((v >>> 32).toUInt32.toUInt16 >>> 8).toUInt8 = (v >>> 40).toUInt8 ∧
    ((v >>> 32).toUInt32 >>> 16).toUInt16.toUInt8 = (v >>> 48).toUInt8 ∧
    (((v >>> 32).toUInt32 >>> 16).toUInt16 >>> 8).toUInt8 = (v >>> 56).toUInt8 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply UInt8.toNat_inj.mp
    simp [UInt64.toNat_toUInt8]
  · apply UInt8.toNat_inj.mp
    simp [UInt16.toNat_toUInt8, UInt64.toNat_toUInt8, UInt16.toNat_shiftRight,
      UInt64.toNat_shiftRight]
    omega
  · apply UInt8.toNat_inj.mp
    simp [UInt64.toNat_toUInt32, UInt64.toNat_toUInt8, UInt32.toNat_shiftRight,
      UInt64.toNat_shiftRight]
    omega
  · apply UInt8.toNat_inj.mp
    simp [UInt64.toNat_toUInt32, UInt32.toNat_toUInt16, UInt16.toNat_toUInt8,
      UInt64.toNat_toUInt8, UInt32.toNat_shiftRight, UInt16.toNat_shiftRight,
      UInt64.toNat_shiftRight]
    omega
  · apply UInt8.toNat_inj.mp
    simp [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight]
  · apply UInt8.toNat_inj.mp
    simp [UInt16.toNat_toUInt8, UInt64.toNat_toUInt8, UInt16.toNat_shiftRight,
      UInt64.toNat_shiftRight]
    omega
  · apply UInt8.toNat_inj.mp
    simp [UInt64.toNat_toUInt32, UInt64.toNat_toUInt8, UInt32.toNat_shiftRight,
      UInt64.toNat_shiftRight]
    omega
  · apply UInt8.toNat_inj.mp
    simp [UInt64.toNat_toUInt32, UInt32.toNat_toUInt16, UInt16.toNat_toUInt8,
      UInt64.toNat_toUInt8, UInt32.toNat_shiftRight, UInt16.toNat_shiftRight,
      UInt64.toNat_shiftRight]
    omega

theorem writeBytes_putU64ByteWrites (dp off v : UInt64) (s : SvmState)
    (next : DslLoop.ByteWrites) :
    DslLoop.writeBytes dp s (putU64ByteWrites off v next).bytes =
      DslLoop.writeBytes dp (s.writeU64 (dp + off) v) next.bytes := by
  have ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := u64_byte_eq_u32_byte v
  have ha1 : dp + (off + 1) = dp + off + 1 := (UInt64.add_assoc dp off 1).symm
  have ha2 : dp + (off + 2) = dp + off + 2 := (UInt64.add_assoc dp off 2).symm
  have ha3 : dp + (off + 3) = dp + off + 2 + 1 := by
    rw [← UInt64.add_assoc dp off 3, UInt64.add_assoc (dp + off) 2 1]
    rfl
  have ha4 : dp + (off + 4) = dp + off + 4 := (UInt64.add_assoc dp off 4).symm
  have ha5 : dp + (off + 5) = dp + off + 4 + 1 := by
    rw [← UInt64.add_assoc dp off 5, UInt64.add_assoc (dp + off) 4 1]
    rfl
  have ha6 : dp + (off + 6) = dp + off + 4 + 2 := by
    rw [← UInt64.add_assoc dp off 6, UInt64.add_assoc (dp + off) 4 2]
    rfl
  have ha7 : dp + (off + 7) = dp + off + 4 + 2 + 1 := by
    rw [← UInt64.add_assoc dp off 7, UInt64.add_assoc (dp + off + 4) 2 1,
      UInt64.add_assoc (dp + off) 4 (2 + 1)]
    rfl
  simp only [putU64ByteWrites, DslLoop.ByteWrites.put, DslLoop.writeBytes,
    SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, UInt64.add_zero,
    b0, b1, b2, b3, b4, b5, b6, b7, ha1, ha2, ha3, ha4, ha5, ha6, ha7]

theorem writeBytes_putCountByteWrites (t : IdTable ι) (dp n : UInt64) (s : SvmState)
    (next : DslLoop.ByteWrites) :
    DslLoop.writeBytes dp s (putCountByteWrites t n next).bytes =
      DslLoop.writeBytes dp (t.writeCountState dp n s) next.bytes := by
  unfold putCountByteWrites IdTable.writeCountState
  cases t.countWidth with
  | u8 => rfl
  | u64 => exact writeBytes_putU64ByteWrites dp t.countOff n s next

theorem writeBytes_idWriteByteListLoop (t : IdTable ι) (dp : UInt64) (s : SvmState)
    (start : Nat) (ids : List UInt64) :
    DslLoop.writeBytes dp s (idWriteByteListLoop t start ids).bytes =
      writeWords dp s (idWriteListLoop t start ids).words := by
  induction ids generalizing start s with
  | nil => rfl
  | cons v rest ih =>
    simp only [idWriteByteListLoop, idWriteListLoop, LeanSVM.Writes.put, writeWords]
    rw [writeBytes_putU64ByteWrites]
    exact ih _ (start + 1)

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

/-- Zero-heap count-width-aware executable copy of `n ≤ t.countCap` IDs from `ix` at `ixOff` into
    `IdTable` `t`: writes `countOff := n` (`1B` for `.u8`, `8B` for `.u64`) and
    `baseOff + 8*i := ix[ixOff + 8*i]` for `0 ≤ i < n`. Rejects `n > t.countCap` with `errCap`. -/
@[inline] def idCopyFromIxExec (t : IdTable ι) (ixOff n errCap : UInt64)
    (c : Query.Cursor ι) : SolanaM Unit := do
  SolanaM.require (n <= UInt64.ofNat t.countCap) errCap
  let dp := AccountView.dataPtr (c.slot t.acct)
  t.writeCountExec dp n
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

/-- Once `start ≥ n.toNat` (with `start < 2^64`), `idCopyFromIxState` stops immediately. -/
theorem idCopyFromIxState_stop (dp ixPtr baseOff ixOff n : UInt64) (s : SvmState)
    {start rem : Nat} (hge : n.toNat ≤ start) (hLt64 : start < 2 ^ 64) :
    idCopyFromIxState dp ixPtr baseOff ixOff n start rem s = s := by
  cases rem with
  | zero => rfl
  | succ rem =>
    unfold idCopyFromIxState
    have hNotLt : ¬ (UInt64.ofNat start < n) := by
      rw [u64_ofNat_lt_iff hLt64]
      omega
    rw [ite_eq_right hNotLt]

/-- Partial-copy clamping: for ANY `n ≤ start + rem`, iterating `rem` steps equals iterating
    exactly `n.toNat - start` steps (covers partial copies `n < cap`). -/
theorem idCopyFromIxState_clamp (dp ixPtr baseOff ixOff n : UInt64) :
    ∀ rem start s, start ≤ n.toNat → n.toNat ≤ start + rem → n.toNat < 2 ^ 64 →
      idCopyFromIxState dp ixPtr baseOff ixOff n start rem s =
        idCopyFromIxState dp ixPtr baseOff ixOff n start (n.toNat - start) s
  | 0, start, s, h1, h2, _ => by
    have hEq : n.toNat - start = 0 := by omega
    rw [hEq]
  | rem + 1, start, s, h1, h2, h64 => by
    by_cases hEq : start = n.toNat
    · have hSub : n.toNat - start = 0 := by omega
      rw [hSub, idCopyFromIxState_stop dp ixPtr baseOff ixOff n s (by omega) (by omega)]
      rfl
    · have hLt : start < n.toNat := by omega
      have hLtU : UInt64.ofNat start < n := (u64_ofNat_lt_iff (by omega)).mpr hLt
      have hSubSucc : n.toNat - start = (n.toNat - (start + 1)) + 1 := by omega
      rw [hSubSucc]
      unfold idCopyFromIxState
      rw [ite_eq_left hLtU, ite_eq_left hLtU]
      exact idCopyFromIxState_clamp dp ixPtr baseOff ixOff n rem (start + 1) _
        (by omega) (by omega) h64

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

/-- Exact over-cap rejection for `idCopyFromIxExec`: when `t.countCap < n.toNat`, the wrapper
    fails with `errCap` and leaves `SvmState` completely unchanged. -/
theorem idCopyFromIxExec_err_cap (t : IdTable ι) (ixOff n errCap : UInt64)
    (c : Query.Cursor ι) (s : SvmState)
    (hCapLt : t.countCap < 2 ^ 64) (hGt : t.countCap < n.toNat) :
    idCopyFromIxExec t ixOff n errCap c s = .err errCap s := by
  have hNotLe : ¬ (n ≤ UInt64.ofNat t.countCap) := by
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hCapLt]
    omega
  unfold idCopyFromIxExec
  simp only [SolanaM.require, SolanaM.fail, Bind.bind, SolanaM.bind, decide_eq_false hNotLe,
    Bool.false_eq_true, ↓reduceIte]

/-- Full wrapper-level refinement for `idCopyFromIxExec` covering EVERY `n ≤ t.countCap`
    (including partial copies `n < cap` and both `.u8` and `.u64` count headers). -/
theorem idCopyFromIxExec_ok_spec (t : IdTable ι) (ixOff n errCap : UInt64)
    (c : Query.Cursor ι) (s : SvmState)
    (hnLe : n.toNat ≤ t.countCap) (hCapLt : t.cap < 2 ^ 64)
    (hCountNW : (AccountView.dataPtr (c.slot t.acct) + t.countOff).toNat + t.countSize ≤ 2 ^ 64)
    (hCountDisjIds : ∀ k < t.countSize,
      ¬ inSpan (AccountView.dataPtr (c.slot t.acct) + t.baseOff) (UInt64.ofNat (8 * n.toNat))
          (AccountView.dataPtr (c.slot t.acct) + t.countOff + UInt64.ofNat k))
    (hCountDisjIx : ∀ i k, i < n.toNat → k < 8 →
      ¬ inSpan (AccountView.dataPtr (c.slot t.acct) + t.countOff) (UInt64.ofNat t.countSize)
          (c.ix.ptr + (ixOff + UInt64.ofNat (8 * i)) + UInt64.ofNat k))
    (hIdsDisjIx : ∀ i k, i < n.toNat → k < 8 →
      ¬ inSpan (AccountView.dataPtr (c.slot t.acct) + t.baseOff) (UInt64.ofNat (8 * n.toNat))
          (c.ix.ptr + (ixOff + UInt64.ofNat (8 * i)) + UInt64.ofNat k))
    (hNW : (AccountView.dataPtr (c.slot t.acct)).toNat + t.baseOff.toNat + 8 * n.toNat < 2 ^ 64)
    (hBaseNW : t.baseOff.toNat + 8 * n.toNat < 2 ^ 64) :
    let dp := AccountView.dataPtr (c.slot t.acct)
    let s' := idCopyFromIxState dp c.ix.ptr t.baseOff ixOff n 0 n.toNat (t.writeCountState dp n s)
    idCopyFromIxExec t ixOff n errCap c s = .ok () s' ∧
    t.readCountState dp s' = n ∧
    (∀ i < n.toNat,
      s'.readU64 (dp + t.elemOff i) = s.readU64 (c.ix.ptr + (ixOff + UInt64.ofNat (8 * i)))) ∧
    (∀ x : UInt64,
      ¬ inSpan (dp + t.countOff) (UInt64.ofNat t.countSize) x →
      ¬ inSpan (dp + t.baseOff) (UInt64.ofNat (8 * n.toNat)) x →
      s'.mem x = s.mem x) := by
  have hCountCapLe := t.countCap_le_cap
  have hLeU64 : n ≤ UInt64.ofNat t.countCap := by
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    exact hnLe
  let dp := AccountView.dataPtr (c.slot t.acct)
  let sCount := t.writeCountState dp n s
  have hRun : idCopyFromIxExec t ixOff n errCap c s =
      .ok () (idCopyFromIxState dp c.ix.ptr t.baseOff ixOff n 0 n.toNat sCount) := by
    unfold idCopyFromIxExec
    simp only [SolanaM.require, SolanaM.pure, Bind.bind, SolanaM.bind, decide_eq_true hLeU64,
      ↓reduceIte]
    rw [t.writeCountExec_eq dp n s]
    dsimp only
    rw [idCopyFromIxExecLoop_eq_state]
    congr 1
    exact idCopyFromIxState_clamp dp c.ix.ptr t.baseOff ixOff n t.cap 0 sCount
      (Nat.zero_le _) (by omega) n.toNat_lt
  obtain ⟨hReadBody, hOutBody⟩ := idCopyFromIxState_spec dp c.ix.ptr t.baseOff ixOff n sCount
    hIdsDisjIx hNW hBaseNW 0 n.toNat (by omega)
  have hAddZero : dp + t.baseOff + UInt64.ofNat (8 * 0) = dp + t.baseOff := by simp
  have hCountPres : ∀ k < t.countSize,
      (idCopyFromIxState dp c.ix.ptr t.baseOff ixOff n 0 n.toNat sCount).mem
          (dp + t.countOff + UInt64.ofNat k) =
        sCount.mem (dp + t.countOff + UInt64.ofNat k) := by
    intro k hk
    apply hOutBody
    rw [hAddZero]
    exact hCountDisjIds k hk
  have hCountRead : t.readCountState dp
      (idCopyFromIxState dp c.ix.ptr t.baseOff ixOff n 0 n.toNat sCount) = n := by
    have hEqC : t.readCountState dp
        (idCopyFromIxState dp c.ix.ptr t.baseOff ixOff n 0 n.toNat sCount) =
        t.readCountState dp sCount := by
      unfold IdTable.readCountState
      cases hw : t.countWidth with
      | u8 =>
        have h0 := hCountPres 0 (by simp [IdTable.countSize, hw])
        have h0' : dp + t.countOff + UInt64.ofNat 0 = dp + t.countOff := UInt64.add_zero _
        rw [h0'] at h0
        simp only [SvmState.readU8]
        exact congrArg UInt8.toUInt64 h0
      | u64 =>
        exact MemBytes.readU64_congr (fun k hk => hCountPres k (by
          simp only [IdTable.countSize, hw]
          exact hk))
    rw [hEqC]
    apply t.readCountState_writeCountState dp n s
    intro hw
    have h255 : t.countCap ≤ 255 := by
      unfold IdTable.countCap
      rw [hw]
      exact Nat.min_le_right _ _
    omega
  refine ⟨hRun, hCountRead, ?_, ?_⟩
  · intro i hi
    have hBody := hReadBody i (Nat.zero_le _) (by omega)
    rw [IdTable.elemOff, hBody]
    apply MemBytes.readU64_congr
    intro k hk
    exact t.writeCountState_mem_outside dp n _ s hCountNW (hCountDisjIx i k hi hk)
  · intro x hxC hxB
    rw [hOutBody x (by rwa [hAddZero])]
    exact t.writeCountState_mem_outside dp n x s hCountNW hxC

/-- Refinement bridge connecting `idCopyFromIxState` to `Contract.writeWords` on the pure
    `Writes` body `idWriteListLoop` for EVERY `n ≤ cap`. -/
theorem idCopyFromIxState_eq_writeWords (t : IdTable ι) (dp ixPtr ixOff n : UInt64)
    (ix : ByteArray) (s : SvmState)
    (hDisj : ∀ i k, i < n.toNat → k < 8 →
      ¬ inSpan (dp + t.baseOff) (UInt64.ofNat (8 * n.toNat))
          (ixPtr + (ixOff + UInt64.ofNat (8 * i)) + UInt64.ofNat k))
    (hIxRead : ∀ i < n.toNat,
      s.readU64 (ixPtr + (ixOff + UInt64.ofNat (8 * i))) =
        byteArrayReadU64 ix (ixOff.toNat + 8 * i))
    (hNW : dp.toNat + t.baseOff.toNat + 8 * n.toNat < 2 ^ 64)
    (hBaseNW : t.baseOff.toNat + 8 * n.toNat < 2 ^ 64) :
    ∀ start rem, start + rem ≤ n.toNat →
      idCopyFromIxState dp ixPtr t.baseOff ixOff n start rem s =
        writeWords dp s (idWriteListLoop t start ((List.range rem).map
          (fun k => byteArrayReadU64 ix (ixOff.toNat + 8 * (start + k))))).words := by
  intro start rem hle
  induction rem generalizing start s with
  | zero => rfl
  | succ rem ih =>
    have hStartLt : start < n.toNat := by omega
    have hLtU : UInt64.ofNat start < n := by
      have := n.toNat_lt
      exact (u64_ofNat_lt_iff (by omega)).mpr hStartLt
    unfold idCopyFromIxState
    rw [ite_eq_left hLtU, hIxRead start hStartLt]
    simp only [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero,
      idWriteListLoop, LeanSVM.Writes.put, writeWords, IdTable.elemOff]
    let v := byteArrayReadU64 ix (ixOff.toNat + 8 * start)
    let s1 := s.writeU64 (dp + (t.baseOff + UInt64.ofNat (8 * start))) v
    have hPtrNat : (dp + (t.baseOff + UInt64.ofNat (8 * start))).toNat =
        dp.toNat + t.baseOff.toNat + 8 * start := by
      have h8s : (UInt64.ofNat (8 * start)).toNat = 8 * start := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hB : (t.baseOff + UInt64.ofNat (8 * start)).toNat = t.baseOff.toNat + 8 * start := by
        rw [u64_add_toNat_noWrap (by omega), h8s]
      rw [u64_add_toNat_noWrap (by omega), hB]
      omega
    have hIxRead1 : ∀ i < n.toNat,
        s1.readU64 (ixPtr + (ixOff + UInt64.ofNat (8 * i))) =
          byteArrayReadU64 ix (ixOff.toNat + 8 * i) := by
      intro i hi
      rw [← hIxRead i hi]
      apply MemBytes.readU64_congr
      intro k hk
      apply MemBytes.writeU64_mem_outside s _ _ v (by omega)
      have hNot := hDisj i k hi hk
      unfold inSpan at hNot
      have hLenN : (UInt64.ofNat (8 * n.toNat)).toNat = 8 * n.toNat := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hDpB : (dp + t.baseOff).toNat = dp.toNat + t.baseOff.toNat :=
        u64_add_toNat_noWrap (by omega)
      rw [hDpB, hLenN] at hNot
      omega
    rw [ih s1 hIxRead1 (start + 1) (by omega)]
    apply congrArg (writeWords dp s1)
    apply congrArg LeanSVM.Writes.words
    apply congrArg (idWriteListLoop t (start + 1))
    apply List.map_congr_left
    intro k _
    exact congrArg (byteArrayReadU64 ix) (by omega)

/-- Full wrapper refinement onto `Contract.writeWords` (exact `SvmState` equality) for EVERY
    `n ≤ t.countCap` (including partial copies `n < cap`). -/
theorem idCopyFromIxExec_ok_eq_writeWords (t : IdTable ι) (ixOff n errCap : UInt64)
    (c : Query.Cursor ι) (ix : ByteArray) (s : SvmState)
    (hnLe : n.toNat ≤ t.countCap) (hCapLt : t.cap < 2 ^ 64)
    (hCountNW : (AccountView.dataPtr (c.slot t.acct) + t.countOff).toNat + t.countSize ≤ 2 ^ 64)
    (hCountDisjIx : ∀ i k, i < n.toNat → k < 8 →
      ¬ inSpan (AccountView.dataPtr (c.slot t.acct) + t.countOff) (UInt64.ofNat t.countSize)
          (c.ix.ptr + (ixOff + UInt64.ofNat (8 * i)) + UInt64.ofNat k))
    (hIdsDisjIx : ∀ i k, i < n.toNat → k < 8 →
      ¬ inSpan (AccountView.dataPtr (c.slot t.acct) + t.baseOff) (UInt64.ofNat (8 * n.toNat))
          (c.ix.ptr + (ixOff + UInt64.ofNat (8 * i)) + UInt64.ofNat k))
    (hIxRead : ∀ i < n.toNat,
      s.readU64 (c.ix.ptr + (ixOff + UInt64.ofNat (8 * i))) =
        byteArrayReadU64 ix (ixOff.toNat + 8 * i))
    (hNW : (AccountView.dataPtr (c.slot t.acct)).toNat + t.baseOff.toNat + 8 * n.toNat < 2 ^ 64)
    (hBaseNW : t.baseOff.toNat + 8 * n.toNat < 2 ^ 64) :
    let dp := AccountView.dataPtr (c.slot t.acct)
    idCopyFromIxExec t ixOff n errCap c s =
      .ok () (writeWords dp (t.writeCountState dp n s)
        (idWriteListLoop t 0 (ixIdList ix ixOff n.toNat)).words) := by
  have hCountCapLe := t.countCap_le_cap
  have hLeU64 : n ≤ UInt64.ofNat t.countCap := by
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    exact hnLe
  let dp := AccountView.dataPtr (c.slot t.acct)
  let sCount := t.writeCountState dp n s
  have hIxReadC : ∀ i < n.toNat,
      sCount.readU64 (c.ix.ptr + (ixOff + UInt64.ofNat (8 * i))) =
        byteArrayReadU64 ix (ixOff.toNat + 8 * i) := by
    intro i hi
    rw [← hIxRead i hi]
    apply MemBytes.readU64_congr
    intro k hk
    exact t.writeCountState_mem_outside dp n _ s hCountNW (hCountDisjIx i k hi hk)
  unfold idCopyFromIxExec
  simp only [SolanaM.require, SolanaM.pure, Bind.bind, SolanaM.bind, decide_eq_true hLeU64,
    ↓reduceIte]
  rw [t.writeCountExec_eq dp n s]
  dsimp only
  rw [idCopyFromIxExecLoop_eq_state]
  apply congrArg (SvmStep.ok ())
  rw [idCopyFromIxState_clamp dp c.ix.ptr t.baseOff ixOff n t.cap 0 sCount
    (Nat.zero_le _) (by omega) n.toNat_lt, Nat.sub_zero]
  simpa [ixIdList, Nat.zero_add] using
    idCopyFromIxState_eq_writeWords t dp c.ix.ptr ixOff n ix sCount
      hIdsDisjIx hIxReadC hNW hBaseNW 0 n.toNat (by omega)

/-- Full wrapper refinement directly onto `DslLoop.writeBytes` on `ByteWrites.idCopyFromIx`
    (exact `SvmState` equality for BOTH `.u8` and `.u64` count headers, for EVERY `n ≤ t.countCap`). -/
theorem idCopyFromIxExec_ok_eq_writeBytes (t : IdTable ι) (ixOff n errCap : UInt64)
    (c : Query.Cursor ι) (ix : ByteArray) (s : SvmState)
    (hnLe : n.toNat ≤ t.countCap) (hCapLt : t.cap < 2 ^ 64)
    (hCountNW : (AccountView.dataPtr (c.slot t.acct) + t.countOff).toNat + t.countSize ≤ 2 ^ 64)
    (hCountDisjIx : ∀ i k, i < n.toNat → k < 8 →
      ¬ inSpan (AccountView.dataPtr (c.slot t.acct) + t.countOff) (UInt64.ofNat t.countSize)
          (c.ix.ptr + (ixOff + UInt64.ofNat (8 * i)) + UInt64.ofNat k))
    (hIdsDisjIx : ∀ i k, i < n.toNat → k < 8 →
      ¬ inSpan (AccountView.dataPtr (c.slot t.acct) + t.baseOff) (UInt64.ofNat (8 * n.toNat))
          (c.ix.ptr + (ixOff + UInt64.ofNat (8 * i)) + UInt64.ofNat k))
    (hIxRead : ∀ i < n.toNat,
      s.readU64 (c.ix.ptr + (ixOff + UInt64.ofNat (8 * i))) =
        byteArrayReadU64 ix (ixOff.toNat + 8 * i))
    (hNW : (AccountView.dataPtr (c.slot t.acct)).toNat + t.baseOff.toNat + 8 * n.toNat < 2 ^ 64)
    (hBaseNW : t.baseOff.toNat + 8 * n.toNat < 2 ^ 64) :
    let dp := AccountView.dataPtr (c.slot t.acct)
    idCopyFromIxExec t ixOff n errCap c s =
      .ok () (DslLoop.writeBytes dp s (idCopyFromIxBytes t ix ixOff n.toNat).bytes) := by
  rw [idCopyFromIxExec_ok_eq_writeWords t ixOff n errCap c ix s hnLe hCapLt hCountNW
    hCountDisjIx hIdsDisjIx hIxRead hNW hBaseNW]
  apply congrArg (SvmStep.ok ())
  unfold idCopyFromIxBytes idWriteByteList
  have hLen : (ixIdList ix ixOff n.toNat).length = n.toNat := by
    simp [ixIdList]
  rw [hLen, UInt64.ofNat_toNat, writeBytes_putCountByteWrites, writeBytes_idWriteByteListLoop]

end ExecCopy

end LeanSVM.Verify.DslIdTable
