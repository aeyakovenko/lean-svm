/-
  LeanSVM.Compiler.RodataProofs
  Kernel-checked exactness of the read-only table lookup lowering (lean-svm#47).

  `Lower` turns `rodataGetU8|16|32|64 tbl idx` into
      brCmpImm .uge idx n → (out of bounds: constImm 0 | in bounds: .rodataLoad sz _ idx roOff n)
  This module proves, with no assumption on mutable memory:
    1. the `brCmpImm` immediate is exact under `signExt32` for every `n ≤ rodataMaxElems`
       (`rodataBoundsImm_exact`), so the branch is precisely `n ≤ idx`.
    2. `.rodataLoad` is a total function of the immutable image and the index alone, untouched by
       any memory update (`evalIRStmt_rodataLoad`, `rodataLoad_setMem_irrelevant`).
    3. whenever the pool image decodes to the logical table (`RodataDecodes`, a closed, decidable
       per-program fact), the op, guarded or not, equals the pure primitive for EVERY index
       (`rodataLoadVal_eq_getU64` and friends).
  The link from the source `Expr` to the interned bytes stays `Lower`'s fail-closed literal walk.
-/
import LeanSVM.Rodata
import LeanSVM.Compiler.LowerProofs

namespace LeanSVM.Compiler.RodataProofs

open LeanSVM.SBPF
open LeanSVM.Compiler
open LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.LowerProofs

/-- **THEOREM (bounds immediate exactness)**: for `n ≤ rodataMaxElems = 2^31 - 1`, the `Int32`
    immediate `Lower` puts in `brCmpImm .uge idx n` sign-extends back to exactly `n`. -/
theorem signExt32_ofNat_of_le (n : Nat) (hn : n ≤ rodataMaxElems) :
    (signExt32 (Int32.ofNat n)).toNat = n := by
  unfold rodataMaxElems at hn
  have h1 : (Int32.ofNat n).toInt = (n : Int) := Int32.toInt_ofNat_of_lt (by omega)
  rw [signExt32, h1, Int64.ofInt_eq_ofNat, Int64.toUInt64_ofNat', UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by omega)

/-- **THEOREM (`rodataBoundsImm_exact`)**: the lowered bounds branch `brCmpImm .uge idx n` is
    taken exactly when `n ≤ idx` (element count, compared before any scaling). -/
theorem rodataBoundsImm_exact (n : Nat) (hn : n ≤ rodataMaxElems) (idx : UInt64) :
    CmpOp.evalU64 .uge idx (signExt32 (Int32.ofNat n)) = decide (n ≤ idx.toNat) := by
  have h := signExt32_ofNat_of_le n hn
  simp only [CmpOp.evalU64, ge_iff_le, UInt64.le_iff_toNat_le, h]

/-- `.rodataLoad` is total and reads only the immutable image and its index. -/
theorem evalIRStmt_rodataLoad (sz : MemSize) (d idx : VReg) (roOff : UInt32) (n : Nat)
    (st : IRState) :
    evalIRStmt (.rodataLoad sz d idx roOff n) st =
      some (st.setVReg d (rodataLoadVal st.rodataBytes sz roOff n (st.vregs idx))) := rfl

/-- **THEOREM (no aliasing with mutable memory)**: replacing the whole flat memory (any store,
    syscall or call effect) leaves the result of `.rodataLoad` unchanged. -/
theorem rodataLoad_setMem_irrelevant (sz : MemSize) (d idx : VReg) (roOff : UInt32) (n : Nat)
    (st : IRState) (m : UInt64 → UInt8) :
    (evalIRStmt (.rodataLoad sz d idx roOff n) (st.setMem m)).map (fun s => s.vregs d) =
      (evalIRStmt (.rodataLoad sz d idx roOff n) st).map (fun s => s.vregs d) := by
  simp only [evalIRStmt_rodataLoad, Option.map_some, IRState.setVReg_same,
    IRState.setMem_rodataBytes, IRState.setMem_vregs]

/-- The pool image `ro` holds the `n`-element table `elems` (zero-extended element values) at
    offset `roOff` with element width `sz`: a closed fact about `Program.rodata`, decidable by
    evaluation for every concrete program. -/
def RodataDecodes (ro : ByteArray) (sz : MemSize) (roOff : UInt32) (elems : List UInt64) : Prop :=
  ∀ i (h : i < elems.length), rodataLoadVal ro sz roOff elems.length (UInt64.ofNat i) = elems[i]

instance (ro : ByteArray) (sz : MemSize) (roOff : UInt32) (elems : List UInt64) :
    Decidable (RodataDecodes ro sz roOff elems) := by
  unfold RodataDecodes
  exact inferInstance

/-- Under `RodataDecodes`, the op returns `elems[idx]` in bounds and `0` out of bounds. -/
theorem rodataLoadVal_of_decodes (ro : ByteArray) (sz : MemSize) (roOff : UInt32)
    (elems : List UInt64) (hDec : RodataDecodes ro sz roOff elems) (idx : UInt64) :
    rodataLoadVal ro sz roOff elems.length idx = elems.getD idx.toNat 0 := by
  by_cases h : idx.toNat < elems.length
  · have hIdx : UInt64.ofNat idx.toNat = idx := UInt64.ofNat_toNat
    have hD := hDec idx.toNat h
    rw [hIdx] at hD
    rw [hD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  · have hge : elems.length ≤ idx.toNat := Nat.le_of_not_lt h
    rw [rodataLoadVal_oob ro sz roOff elems.length idx hge, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none hge, Option.getD_none]

/-- **THEOREM (`.rodataLoad` = `rodataGetU64`)**: for every index, in or out of bounds. -/
theorem rodataLoadVal_eq_getU64 (ro : ByteArray) (roOff : UInt32) (tbl : Array UInt64)
    (hDec : RodataDecodes ro .b8 roOff tbl.toList) (idx : UInt64) :
    rodataLoadVal ro .b8 roOff tbl.size idx = rodataGetU64 tbl idx := by
  have h := rodataLoadVal_of_decodes ro .b8 roOff tbl.toList hDec idx
  rw [Array.length_toList] at h
  rw [h, rodataGetU64, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD,
    Array.getElem?_toList]

/-- **THEOREM (`.rodataLoad` = `rodataGetU32`)** (zero-extended). -/
theorem rodataLoadVal_eq_getU32 (ro : ByteArray) (roOff : UInt32) (tbl : Array UInt32)
    (hDec : RodataDecodes ro .b4 roOff (tbl.toList.map UInt32.toUInt64)) (idx : UInt64) :
    rodataLoadVal ro .b4 roOff tbl.size idx = (rodataGetU32 tbl idx).toUInt64 := by
  have h := rodataLoadVal_of_decodes ro .b4 roOff _ hDec idx
  rw [List.length_map, Array.length_toList] at h
  rw [h, rodataGetU32, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD,
    List.getElem?_map, Array.getElem?_toList]
  cases tbl[idx.toNat]?
  all_goals rfl

/-- **THEOREM (`.rodataLoad` = `rodataGetU16`)** (zero-extended). -/
theorem rodataLoadVal_eq_getU16 (ro : ByteArray) (roOff : UInt32) (tbl : Array UInt16)
    (hDec : RodataDecodes ro .b2 roOff (tbl.toList.map UInt16.toUInt64)) (idx : UInt64) :
    rodataLoadVal ro .b2 roOff tbl.size idx = (rodataGetU16 tbl idx).toUInt64 := by
  have h := rodataLoadVal_of_decodes ro .b2 roOff _ hDec idx
  rw [List.length_map, Array.length_toList] at h
  rw [h, rodataGetU16, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD,
    List.getElem?_map, Array.getElem?_toList]
  cases tbl[idx.toNat]?
  all_goals rfl

/-- **THEOREM (`.rodataLoad` = `rodataGetU8`)** (zero-extended). -/
theorem rodataLoadVal_eq_getU8 (ro : ByteArray) (roOff : UInt32) (tbl : ByteArray)
    (hDec : RodataDecodes ro .b1 roOff (tbl.data.toList.map UInt8.toUInt64)) (idx : UInt64) :
    rodataLoadVal ro .b1 roOff tbl.size idx = (rodataGetU8 tbl idx).toUInt64 := by
  have h := rodataLoadVal_of_decodes ro .b1 roOff _ hDec idx
  rw [List.length_map, Array.length_toList] at h
  have hsz : tbl.size = tbl.data.size := rfl
  rw [hsz, h, List.getD_eq_getElem?_getD, List.getElem?_map, Array.getElem?_toList]
  unfold rodataGetU8
  by_cases hlt : idx.toNat < tbl.size
  · have hlt' : idx.toNat < tbl.data.size := hlt
    simp only [hlt, ↓reduceDIte, Array.getElem?_eq_getElem hlt', Option.map_some,
      Option.getD_some]
    rfl
  · have hge : tbl.data.size ≤ idx.toNat := Nat.le_of_not_lt hlt
    simp only [hlt, ↓reduceDIte, Array.getElem?_eq_none hge, Option.map_none, Option.getD_none]
    rfl

/-- **THEOREM (lowered lookup, end to end at the IR level)**: the value the lowered diamond
    delivers (`0` on the `n ≤ idx` edge, `.rodataLoad` on the other) is `rodataGetU64 tbl idx`,
    whatever the index and whatever happened to mutable memory. -/
theorem rodataGetU64_lowering_exact (ro : ByteArray) (roOff : UInt32) (tbl : Array UInt64)
    (hn : tbl.size ≤ rodataMaxElems) (hDec : RodataDecodes ro .b8 roOff tbl.toList)
    (idx : UInt64) :
    (if CmpOp.evalU64 .uge idx (signExt32 (Int32.ofNat tbl.size)) then 0
      else rodataLoadVal ro .b8 roOff tbl.size idx) = rodataGetU64 tbl idx := by
  rw [rodataBoundsImm_exact tbl.size hn idx, ← rodataLoadVal_eq_getU64 ro roOff tbl hDec idx]
  by_cases h : tbl.size ≤ idx.toNat
  · simp only [h, decide_true, ↓reduceIte]
    exact (rodataLoadVal_oob ro .b8 roOff tbl.size idx h).symm
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]

end LeanSVM.Compiler.RodataProofs
