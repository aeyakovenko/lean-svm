import LeanSVM.Verify.HandlerContract

/-!
# LeanSVM.Svm.WitnessKit

Fast, kernel-light concrete witness builders for `ByteArray`, `Chain`, and `SvmStep`
(`lean-svm#124` / `percolator-lean#247`).

Avoids `Array.ofFn` over large account buffers (e.g. 165B SPL Token, 192B Dex, 320B Market,
976B Portfolio) by building zero buffers via `List.replicate` and applying whole-field list
splices (`patchList` / `patchFieldList`) with a single `.toArray` conversion, while reusing
`LeanSVM.Verify.{u32ToLeBytes,u64ToLeBytes,pubkeyToBytes}` and
`LeanSVM.Verify.HandlerContract.Contract.succeeded`.
-/

set_option autoImplicit false

namespace LeanSVM.Svm.WitnessKit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract

/-! ### Little-Endian Byte Encoders -/

export LeanSVM.Verify (u32ToLeBytes u64ToLeBytes pubkeyToBytes)

/-- Serialize a 16-bit little-endian integer into 2 bytes. -/
def u16ToLeBytes (v : UInt16) : List UInt8 :=
  [v.toUInt8, (v >>> 8).toUInt8]

@[simp] theorem length_u16ToLeBytes (v : UInt16) : (u16ToLeBytes v).length = 2 := rfl
@[simp] theorem length_u32ToLeBytes (v : UInt32) : (u32ToLeBytes v).length = 4 := rfl
@[simp] theorem length_u64ToLeBytes (v : UInt64) : (u64ToLeBytes v).length = 8 := rfl
@[simp] theorem length_pubkeyToBytes (pk : Pubkey) : (pubkeyToBytes pk).length = 32 := rfl

/-! ### Fast Zero-Buffer and Field-Patch Builders -/

/-- Build an `n`-byte zeroed `ByteArray` via `List.replicate` (kernel-light, no `Array.ofFn`). -/
def mkZeroBytes (n : Nat) : ByteArray :=
  ⟨(List.replicate n (0 : UInt8)).toArray⟩

@[simp] theorem size_mkZeroBytes (n : Nat) : (mkZeroBytes n).size = n := by
  simp [mkZeroBytes, ByteArray.size]

@[simp] theorem byteArrayRead_mkZeroBytes (n i : Nat) :
    byteArrayRead (mkZeroBytes n) i = 0 := by
  unfold byteArrayRead mkZeroBytes
  split
  · next h =>
    change ((List.replicate n (0 : UInt8)).toArray[i]'(by simpa [ByteArray.size] using h)) = 0
    simp
  · rfl

/-- Splice a contiguous byte slice `ps` into `xs` starting at `off`, preserving `xs.length`
    and ignoring any bytes past the end of `xs`. -/
def patchList (xs : List UInt8) (off : Nat) (ps : List UInt8) : List UInt8 :=
  if off < xs.length then
    let n := min ps.length (xs.length - off)
    xs.take off ++ ps.take n ++ xs.drop (off + n)
  else xs

@[simp] theorem length_patchList (xs : List UInt8) (off : Nat) (ps : List UInt8) :
    (patchList xs off ps).length = xs.length := by
  unfold patchList
  split
  · simp only [List.length_append, List.length_take, List.length_drop]
    omega
  · rfl

theorem getElem_patchList {xs ps : List UInt8} {off i : Nat} (hi : i < xs.length) :
    (patchList xs off ps)[i]'(length_patchList xs off ps ▸ hi) =
      if off ≤ i then (ps[i - off]?).getD (xs[i]'hi) else xs[i]'hi := by
  unfold patchList
  by_cases hoff : off < xs.length
  · simp only [ite_eq_left hoff]
    have hLen1 : (xs.take off).length = off := by
      simp only [List.length_take]
      omega
    have hLen2 : (ps.take (min ps.length (xs.length - off))).length =
        min ps.length (xs.length - off) := by
      simp only [List.length_take]
      omega
    by_cases hle : off ≤ i
    · rw [ite_eq_left hle]
      by_cases hIn : i < off + min ps.length (xs.length - off)
      · have hLt12 : i < (xs.take off ++ ps.take (min ps.length (xs.length - off))).length := by
          simp only [List.length_append, hLen1, hLen2]
          omega
        rw [List.getElem_append_left hLt12]
        have hGe1 : (xs.take off).length ≤ i := by omega
        rw [List.getElem_append_right hGe1]
        simp only [List.getElem_take]
        have hLtPs : i - off < ps.length := by omega
        rw [List.getElem?_eq_getElem hLtPs, Option.getD_some]
        congr 1
        omega
      · have hGe12 : (xs.take off ++ ps.take (min ps.length (xs.length - off))).length ≤ i := by
          simp only [List.length_append, hLen1, hLen2]
          omega
        rw [List.getElem_append_right hGe12, List.getElem_drop]
        have hGePs : ps.length ≤ i - off := by omega
        rw [List.getElem?_eq_none hGePs, Option.getD_none]
        congr 1
        simp only [List.length_append, hLen1, hLen2]
        omega
    · rw [ite_eq_right hle]
      have hLt12 : i < (xs.take off ++ ps.take (min ps.length (xs.length - off))).length := by
        simp only [List.length_append, hLen1, hLen2]
        omega
      have hLt1 : i < (xs.take off).length := by omega
      rw [List.getElem_append_left hLt12, List.getElem_append_left hLt1, List.getElem_take]
  · simp only [ite_eq_right hoff]
    have hNotLe : ¬ (off ≤ i) := by omega
    rw [ite_eq_right hNotLe]

/-- Patch a contiguous list of bytes into `ba` starting at `off` in one slice pass,
    preserving `ba.size` and ignoring any bytes past the end of `ba`. -/
def patchBytes (ba : ByteArray) (off : Nat) (bs : List UInt8) : ByteArray :=
  ⟨(patchList ba.data.toList off bs).toArray⟩

@[simp] theorem size_patchBytes (ba : ByteArray) (off : Nat) (bs : List UInt8) :
    (patchBytes ba off bs).size = ba.size := by
  simp only [patchBytes, ByteArray.size, List.size_toArray, length_patchList, Array.length_toList]

/-- Reading any in-bounds byte of `patchBytes ba off bs` returns the patched byte when
    `off ≤ i < off + bs.length`, or the original byte otherwise. -/
theorem byteArrayRead_patchBytes {ba : ByteArray} {off i : Nat} {bs : List UInt8}
    (hi : i < ba.size) :
    byteArrayRead (patchBytes ba off bs) i =
      if off ≤ i then (bs[i - off]?).getD (byteArrayRead ba i) else byteArrayRead ba i := by
  have hi' : i < (patchBytes ba off bs).size := by
    rw [size_patchBytes]
    exact hi
  have hiL : i < ba.data.toList.length := by
    rw [Array.length_toList]
    exact hi
  unfold byteArrayRead
  rw [dite_eq_left hi', dite_eq_left hi]
  change (patchList ba.data.toList off bs)[i]'(length_patchList ba.data.toList off bs ▸ hiL) = _
  rw [getElem_patchList hiL]
  rfl

/-- Patch a single byte at `off`. -/
def patchU8 (ba : ByteArray) (off : Nat) (v : UInt8) : ByteArray :=
  patchBytes ba off [v]

/-- Patch a 16-bit little-endian integer at `off`. -/
def patchU16 (ba : ByteArray) (off : Nat) (v : UInt16) : ByteArray :=
  patchBytes ba off (u16ToLeBytes v)

/-- Patch a 32-bit little-endian integer at `off`. -/
def patchU32 (ba : ByteArray) (off : Nat) (v : UInt32) : ByteArray :=
  patchBytes ba off (u32ToLeBytes v)

/-- Patch a 64-bit little-endian integer at `off`. -/
def patchU64 (ba : ByteArray) (off : Nat) (v : UInt64) : ByteArray :=
  patchBytes ba off (u64ToLeBytes v)

/-- Patch a 32-byte `Pubkey` at `off`. -/
def patchPubkey (ba : ByteArray) (off : Nat) (pk : Pubkey) : ByteArray :=
  patchBytes ba off (pubkeyToBytes pk)

@[simp] theorem size_patchU8 (ba : ByteArray) (off : Nat) (v : UInt8) :
    (patchU8 ba off v).size = ba.size := size_patchBytes ba off [v]

@[simp] theorem size_patchU16 (ba : ByteArray) (off : Nat) (v : UInt16) :
    (patchU16 ba off v).size = ba.size := size_patchBytes ba off (u16ToLeBytes v)

@[simp] theorem size_patchU32 (ba : ByteArray) (off : Nat) (v : UInt32) :
    (patchU32 ba off v).size = ba.size := size_patchBytes ba off (u32ToLeBytes v)

@[simp] theorem size_patchU64 (ba : ByteArray) (off : Nat) (v : UInt64) :
    (patchU64 ba off v).size = ba.size := size_patchBytes ba off (u64ToLeBytes v)

@[simp] theorem size_patchPubkey (ba : ByteArray) (off : Nat) (pk : Pubkey) :
    (patchPubkey ba off pk).size = ba.size := size_patchBytes ba off (pubkeyToBytes pk)

/-- Build a `size`-byte `ByteArray` initialized to zeros and patched in order with `(offset, bytes)`
    entries in a single list-fold + one `.toArray` (kernel-light alternative to `Array.ofFn`). -/
def patchFieldList (size : Nat) (fields : List (Nat × List UInt8)) : ByteArray :=
  ⟨(fields.foldl (fun acc f => patchList acc f.1 f.2) (List.replicate size 0)).toArray⟩

private theorem length_foldl_patchList (xs : List UInt8) (fields : List (Nat × List UInt8)) :
    (fields.foldl (fun acc f => patchList acc f.1 f.2) xs).length = xs.length := by
  induction fields generalizing xs with
  | nil => rfl
  | cons f rest ih =>
    simp only [List.foldl_cons]
    rw [ih, length_patchList]

@[simp] theorem size_patchFieldList (size : Nat) (fields : List (Nat × List UInt8)) :
    (patchFieldList size fields).size = size := by
  simp only [patchFieldList, ByteArray.size, List.size_toArray, length_foldl_patchList,
    List.length_replicate]

private theorem getElem_foldl_patchList {xs : List UInt8} {fields : List (Nat × List UInt8)}
    {i : Nat} (hi : i < xs.length) :
    (fields.foldl (fun acc f => patchList acc f.1 f.2) xs)[i]'(length_foldl_patchList xs fields ▸ hi) =
      fields.foldl (fun cur f => if f.1 ≤ i then (f.2[i - f.1]?).getD cur else cur) (xs[i]'hi) := by
  induction fields generalizing xs with
  | nil => rfl
  | cons f rest ih =>
    simp only [List.foldl_cons]
    have hi' : i < (patchList xs f.1 f.2).length := by
      rw [length_patchList]
      exact hi
    rw [ih hi', getElem_patchList hi]

/-- Byte readback from `patchFieldList size fields` that never unfolds `List.replicate size 0`
    in the Lean kernel (works identically for 165B SPL and 976B Portfolio). Each lookup is
    `O(|fields|)` for fixed-width fields (1..32B), using linked-list indexing inside each field. -/
@[simp] theorem byteArrayRead_patchFieldList (size : Nat) (fields : List (Nat × List UInt8)) (i : Nat) :
    byteArrayRead (patchFieldList size fields) i =
      if i < size then
        fields.foldl (fun cur f => if f.1 ≤ i then (f.2[i - f.1]?).getD cur else cur) 0
      else 0 := by
  by_cases hi : i < size
  · rw [ite_eq_left hi]
    have hi' : i < (patchFieldList size fields).size := by
      rw [size_patchFieldList]
      exact hi
    have hiR : i < (List.replicate size (0 : UInt8)).length := by
      rw [List.length_replicate]
      exact hi
    unfold byteArrayRead
    rw [dite_eq_left hi']
    change (fields.foldl (fun acc f => patchList acc f.1 f.2)
      (List.replicate size 0))[i]'(length_foldl_patchList (List.replicate size 0) fields ▸ hiR) = _
    rw [getElem_foldl_patchList hiR, List.getElem_replicate]
  · rw [ite_eq_right hi]
    have hi' : ¬ i < (patchFieldList size fields).size := by
      rw [size_patchFieldList]
      exact hi
    unfold byteArrayRead
    rw [dite_eq_right hi']

/-! ### `Contract.succeeded` Helpers -/

theorem succeeded_of_run {r : SvmStep Unit} {t : SvmState} (h : r = .ok () t) :
    Contract.succeeded r = true := by
  rw [h]
  rfl

theorem failed_of_run {r : SvmStep Unit} {e : UInt64} {t : SvmState} (h : r = .err e t) :
    Contract.succeeded r = false := by
  rw [h]
  rfl

/-! ### Concrete `Chain` Builder -/

/-- Build a concrete `Chain` from an association list `(key, acct)` with `keysConsistent`
    discharged automatically. When each `acct` already carries `acct.key = key`, concrete lookups
    `(mkChain entries).accts key = some acct` reduce by `rfl`. -/
def mkChain (entries : List (Pubkey × ChainAcct)) (slot : UInt64 := 0) : Chain where
  accts := fun k => (entries.find? (fun e => e.1 == k)).map fun e => { e.2 with key := e.1 }
  slot := slot
  keysConsistent := fun k a h => by
    cases hF : entries.find? (fun e => e.1 == k) with
    | none => simp [hF] at h
    | some e =>
      simp [hF] at h
      have hEq : e.1 = k := by simpa only [beq_iff_eq] using List.find?_some hF
      rw [← h, hEq]

@[simp] theorem mkChain_slot (entries : List (Pubkey × ChainAcct)) (slot : UInt64) :
    (mkChain entries slot).slot = slot := rfl

theorem mkChain_lookup (entries : List (Pubkey × ChainAcct)) (slot : UInt64) (k : Pubkey) :
    (mkChain entries slot).accts k =
      (entries.find? (fun e => e.1 == k)).map fun e => { e.2 with key := e.1 } := rfl

theorem mkChain_lookup_hit {k : Pubkey} {a : ChainAcct} {rest : List (Pubkey × ChainAcct)}
    {slot : UInt64} (hk : a.key = k) :
    (mkChain ((k, a) :: rest) slot).accts k = some a := by
  cases a
  simp only at hk
  subst hk
  simp [mkChain]

theorem mkChain_lookup_miss {k k' : Pubkey} {a : ChainAcct} {rest : List (Pubkey × ChainAcct)}
    {slot : UInt64} (hne : k' ≠ k) :
    (mkChain ((k', a) :: rest) slot).accts k = (mkChain rest slot).accts k := by
  have hneB : (k' == k) = false := beq_false_of_ne hne
  simp [mkChain, hneB]

end LeanSVM.Svm.WitnessKit
