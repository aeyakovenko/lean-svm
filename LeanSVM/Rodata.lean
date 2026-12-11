/-
  LeanSVM.Rodata
  Total, pure read-only lookup-table primitives (lean-svm#47). The compiler interns the table in
  the ELF `.rodata` segment and lowers each lookup to a bounds-checked load from that immutable
  image. No `SvmState` is involved: these are ordinary Lean functions with clean `@[simp]` lemmas.
-/
namespace LeanSVM

/-- Read-only byte-table lookup (lean-svm#47): `tbl[idx]`, or `0` when `idx` is out of bounds.
    Total and pure (no `SvmState`). `tbl` must be a top-level literal constant: the compiler interns
    it in `.rodata` and lowers the lookup to a bounds-checked `ldxb`. -/
@[noinline] def rodataGetU8 (tbl : ByteArray) (idx : UInt64) : UInt8 :=
  if h : idx.toNat < tbl.size then tbl[idx.toNat] else 0

/-- Read-only `UInt16` table lookup (lean-svm#47): `tbl[idx]`, or `0` when out of bounds. -/
@[noinline] def rodataGetU16 (tbl : Array UInt16) (idx : UInt64) : UInt16 := tbl.getD idx.toNat 0

/-- Read-only `UInt32` table lookup (lean-svm#47): `tbl[idx]`, or `0` when out of bounds. -/
@[noinline] def rodataGetU32 (tbl : Array UInt32) (idx : UInt64) : UInt32 := tbl.getD idx.toNat 0

/-- Read-only `UInt64` table lookup (lean-svm#47): `tbl[idx]`, or `0` when out of bounds. -/
@[noinline] def rodataGetU64 (tbl : Array UInt64) (idx : UInt64) : UInt64 := tbl.getD idx.toNat 0

@[simp] theorem rodataGetU8_of_lt (tbl : ByteArray) (idx : UInt64) (h : idx.toNat < tbl.size) :
    rodataGetU8 tbl idx = tbl[idx.toNat] := by
  simp [rodataGetU8, h]

@[simp] theorem rodataGetU8_of_ge (tbl : ByteArray) (idx : UInt64) (h : tbl.size ≤ idx.toNat) :
    rodataGetU8 tbl idx = 0 := by
  simp [rodataGetU8, Nat.not_lt.mpr h]

@[simp] theorem rodataGetU8_empty (idx : UInt64) : rodataGetU8 ByteArray.empty idx = 0 :=
  rodataGetU8_of_ge _ _ (Nat.zero_le _)

@[simp] theorem rodataGetU16_of_lt (tbl : Array UInt16) (idx : UInt64) (h : idx.toNat < tbl.size) :
    rodataGetU16 tbl idx = tbl[idx.toNat] := by
  simp [rodataGetU16, h]

@[simp] theorem rodataGetU16_of_ge (tbl : Array UInt16) (idx : UInt64) (h : tbl.size ≤ idx.toNat) :
    rodataGetU16 tbl idx = 0 := by
  simp [rodataGetU16, h]

@[simp] theorem rodataGetU16_empty (idx : UInt64) : rodataGetU16 #[] idx = 0 := rfl

@[simp] theorem rodataGetU32_of_lt (tbl : Array UInt32) (idx : UInt64) (h : idx.toNat < tbl.size) :
    rodataGetU32 tbl idx = tbl[idx.toNat] := by
  simp [rodataGetU32, h]

@[simp] theorem rodataGetU32_of_ge (tbl : Array UInt32) (idx : UInt64) (h : tbl.size ≤ idx.toNat) :
    rodataGetU32 tbl idx = 0 := by
  simp [rodataGetU32, h]

@[simp] theorem rodataGetU32_empty (idx : UInt64) : rodataGetU32 #[] idx = 0 := rfl

@[simp] theorem rodataGetU64_of_lt (tbl : Array UInt64) (idx : UInt64) (h : idx.toNat < tbl.size) :
    rodataGetU64 tbl idx = tbl[idx.toNat] := by
  simp [rodataGetU64, h]

@[simp] theorem rodataGetU64_of_ge (tbl : Array UInt64) (idx : UInt64) (h : tbl.size ≤ idx.toNat) :
    rodataGetU64 tbl idx = 0 := by
  simp [rodataGetU64, h]

@[simp] theorem rodataGetU64_empty (idx : UInt64) : rodataGetU64 #[] idx = 0 := rfl

/-- Masked index is always in bounds of a power-of-two table: the pattern `VRange` folds. -/
theorem rodataGetU64_mask (tbl : Array UInt64) (idx mask : UInt64) (h : mask.toNat < tbl.size) :
    rodataGetU64 tbl (idx &&& mask) = tbl[(idx &&& mask).toNat]'(by
      have hle : (idx &&& mask).toNat ≤ mask.toNat := by
        rw [UInt64.toNat_and]
        exact Nat.and_le_right
      omega) := by
  apply rodataGetU64_of_lt

end LeanSVM
