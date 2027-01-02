/-
  LeanSVM.Verify.WitnessAuto
  Reusable concrete witness-building machinery for `lean-svm` Solana programs:
    1. Piece-based fast buffer builder (`BufPiece`, `baOfPieces`, `baOfPieces_size`,
       `byteArrayRead_baOfPieces`) supporting `.word`, `.u32`, `.u16`, `.u8`, `.pub`,
       `.zeros`, and `.bytes` without kernel `Array.replicate` / `ByteArray.append` blowup.
    2. Linear-scan `O(accounts + pieces)` fast serializer (`fastSerializeMem`,
       `fastSerializeTx`, `fastSerializeTxWithCpi`) avoiding deep `writeBytes` closure chains,
       with exact kernel equality theorems (`serializeMem_eq_fast`,
       `fastSerializeMem_eq_serializeTx`, `fastSerializeMem_eq_serializeTxWithCpi`).
    3. Concrete `Chain` constructor (`mkChain`, `mkAcct`) with `keysConsistent` proved once,
       plus `find?_key_hit` and `find?_key_miss` lookup eliminators.
    4. Decidable step witnesses (`stepOk`, `stepErrCode`, `stepOkU64`, `stepOkPred`) and
       soundness extractors (`of_stepOk`, `of_stepOk_val`, `of_stepErrCode`,
       `of_stepOkU64`, `of_stepOkPred`).

  Strictly pure Lean 4 kernel proofs (`[propext, Classical.choice, Quot.sound]` only).
  Clean default-budget kernel proofs with zero warnings.
-/
import LeanSVM.Verify.ChainExt
import LeanSVM.Verify.Hygiene

set_option autoImplicit false

namespace LeanSVM.Verify.WitnessAuto

open LeanSVM LeanSVM.Verify

/-! ### 1. Piece-Based Buffer Builder (`BufPiece`, `baOfPieces`) -/

/-- Extract byte `i` (`0 ≤ i < 4`) of a little-endian `UInt32`. -/
def u32Byte (v : UInt32) (i : Nat) : UInt8 :=
  (v >>> UInt32.ofNat (8 * i)).toUInt8

/-- Extract byte `i` (`0 ≤ i < 2`) of a little-endian `UInt16`. -/
def u16Byte (v : UInt16) (i : Nat) : UInt8 :=
  (v >>> UInt16.ofNat (8 * i)).toUInt8

/-- Little-endian 8-byte encoding of a `UInt64`. -/
def wWord (v : UInt64) : ByteArray :=
  ByteArray.mk #[u64Byte v 0, u64Byte v 1, u64Byte v 2, u64Byte v 3,
    u64Byte v 4, u64Byte v 5, u64Byte v 6, u64Byte v 7]

/-- Little-endian 4-byte encoding of a `UInt32`. -/
def wU32 (v : UInt32) : ByteArray :=
  ByteArray.mk #[u32Byte v 0, u32Byte v 1, u32Byte v 2, u32Byte v 3]

/-- Little-endian 2-byte encoding of a `UInt16`. -/
def wU16 (v : UInt16) : ByteArray :=
  ByteArray.mk #[u16Byte v 0, u16Byte v 1]

/-- Single-byte encoding of a `UInt8`. -/
def wU8 (v : UInt8) : ByteArray :=
  ByteArray.mk #[v]

/-- 32-byte encoding of a `Pubkey`. -/
def wPub (k : Pubkey) : ByteArray :=
  wWord k.w0 ++ wWord k.w1 ++ wWord k.w2 ++ wWord k.w3

/-- `n` zero bytes. -/
def wZeros (n : Nat) : ByteArray :=
  ByteArray.mk (Array.replicate n 0)

/-- Composable account-buffer piece supporting scalar words, pubkeys, zero runs, and raw bytes. -/
inductive BufPiece where
  | word (v : UInt64)
  | u32 (v : UInt32)
  | u16 (v : UInt16)
  | u8 (v : UInt8)
  | pub (k : Pubkey)
  | zeros (n : Nat)
  | bytes (ba : ByteArray)

/-- Materialize a single `BufPiece` as a `ByteArray`. -/
def BufPiece.toBA : BufPiece → ByteArray
  | .word v => wWord v
  | .u32 v => wU32 v
  | .u16 v => wU16 v
  | .u8 v => wU8 v
  | .pub k => wPub k
  | .zeros n => wZeros n
  | .bytes ba => ba

/-- Exact byte length of a `BufPiece`. -/
def BufPiece.len : BufPiece → Nat
  | .word _ => 8
  | .u32 _ => 4
  | .u16 _ => 2
  | .u8 _ => 1
  | .pub _ => 32
  | .zeros n => n
  | .bytes ba => ba.size

/-- Direct O(1) byte reader for a `BufPiece` without allocating `ByteArray`s. -/
def BufPiece.read : BufPiece → Nat → UInt8
  | .word v, i => u64Byte v i
  | .u32 v, i => u32Byte v i
  | .u16 v, i => u16Byte v i
  | .u8 v, i => if i == 0 then v else 0
  | .pub k, i => pubkeyByte k i
  | .zeros _, _ => 0
  | .bytes ba, i => byteArrayRead ba i

/-- Total byte length of a `List BufPiece`. -/
def piecesLen : List BufPiece → Nat
  | [] => 0
  | p :: ps => p.len + piecesLen ps

/-- Direct piecewise byte reader for a `List BufPiece`. -/
def readPieces : List BufPiece → Nat → UInt8
  | [], _ => 0
  | p :: ps, i => if i < p.len then p.read i else readPieces ps (i - p.len)

/-- Concatenate a `List BufPiece` into a `ByteArray`. -/
def baOfPieces : List BufPiece → ByteArray
  | [] => .empty
  | p :: ps => ps.foldl (fun acc q => acc ++ q.toBA) p.toBA

private theorem byteArrayRead_append (a b : ByteArray) (i : Nat) :
    byteArrayRead (a ++ b) i =
      if i < a.size then byteArrayRead a i else byteArrayRead b (i - a.size) := by
  unfold byteArrayRead
  by_cases h1 : i < a.size
  · have hSum : i < (a ++ b).size := by
      rw [ByteArray.size_append]
      omega
    simp only [h1, hSum, ↓reduceIte, ↓reduceDIte]
    exact ByteArray.getElem_append_left h1
  · by_cases h2 : i - a.size < b.size
    · have hSum : i < (a ++ b).size := by
        rw [ByteArray.size_append]
        omega
      simp only [h1, h2, hSum, ↓reduceIte, ↓reduceDIte]
      exact ByteArray.getElem_append_right (by omega)
    · have hSum : ¬ i < (a ++ b).size := by
        rw [ByteArray.size_append]
        omega
      simp only [h1, h2, hSum, ↓reduceIte, ↓reduceDIte]

theorem BufPiece.toBA_size (p : BufPiece) : p.toBA.size = p.len := by
  cases p with
  | word _ => rfl
  | u32 _ => rfl
  | u16 _ => rfl
  | u8 _ => rfl
  | pub _ =>
    unfold BufPiece.toBA BufPiece.len wPub wWord
    simp only [ByteArray.size_append]
    rfl
  | zeros n =>
    unfold BufPiece.toBA BufPiece.len wZeros
    change (Array.replicate n (0 : UInt8)).size = n
    exact Array.size_replicate
  | bytes _ => rfl

private theorem byteArrayRead_wWord (v : UInt64) (i : Nat) (h : i < 8) :
    byteArrayRead (wWord v) i = u64Byte v i := by
  unfold byteArrayRead wWord
  have hSz : (ByteArray.mk #[u64Byte v 0, u64Byte v 1, u64Byte v 2, u64Byte v 3,
      u64Byte v 4, u64Byte v 5, u64Byte v 6, u64Byte v 7]).size = 8 := rfl
  have hLt : i < (ByteArray.mk #[u64Byte v 0, u64Byte v 1, u64Byte v 2, u64Byte v 3,
      u64Byte v 4, u64Byte v 5, u64Byte v 6, u64Byte v 7]).size := by omega
  simp only [hLt, ↓reduceDIte]
  match i with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl
  | 6 => rfl
  | 7 => rfl
  | n + 8 => omega

private theorem byteArrayRead_wU32 (v : UInt32) (i : Nat) (h : i < 4) :
    byteArrayRead (wU32 v) i = u32Byte v i := by
  unfold byteArrayRead wU32
  have hSz : (ByteArray.mk #[u32Byte v 0, u32Byte v 1, u32Byte v 2, u32Byte v 3]).size = 4 := rfl
  have hLt : i < (ByteArray.mk #[u32Byte v 0, u32Byte v 1, u32Byte v 2, u32Byte v 3]).size := by
    omega
  simp only [hLt, ↓reduceDIte]
  match i with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | n + 4 => omega

private theorem byteArrayRead_wU16 (v : UInt16) (i : Nat) (h : i < 2) :
    byteArrayRead (wU16 v) i = u16Byte v i := by
  unfold byteArrayRead wU16
  have hSz : (ByteArray.mk #[u16Byte v 0, u16Byte v 1]).size = 2 := rfl
  have hLt : i < (ByteArray.mk #[u16Byte v 0, u16Byte v 1]).size := by omega
  simp only [hLt, ↓reduceDIte]
  match i with
  | 0 => rfl
  | 1 => rfl
  | n + 2 => omega

private theorem byteArrayRead_wU8 (v : UInt8) (i : Nat) (h : i < 1) :
    byteArrayRead (wU8 v) i = if i == 0 then v else 0 := by
  unfold byteArrayRead wU8
  have hSz : (ByteArray.mk #[v]).size = 1 := rfl
  have hLt : i < (ByteArray.mk #[v]).size := by omega
  simp only [hLt, ↓reduceDIte]
  match i with
  | 0 => rfl
  | n + 1 => omega

theorem byteArrayRead_piece (p : BufPiece) (i : Nat) (h : i < p.len) :
    byteArrayRead p.toBA i = p.read i := by
  cases p with
  | word v => exact byteArrayRead_wWord v i h
  | u32 v => exact byteArrayRead_wU32 v i h
  | u16 v => exact byteArrayRead_wU16 v i h
  | u8 v => exact byteArrayRead_wU8 v i h
  | zeros n =>
    unfold BufPiece.len at h
    dsimp only at h
    unfold byteArrayRead BufPiece.toBA BufPiece.read wZeros
    have hSz : (ByteArray.mk (Array.replicate n (0 : UInt8))).size = n := Array.size_replicate
    have hLt : i < (ByteArray.mk (Array.replicate n (0 : UInt8))).size := hSz.symm ▸ h
    simp only [hLt, ↓reduceDIte]
    change (Array.replicate n (0 : UInt8))[i]'(Array.size_replicate.symm ▸ h) = 0
    exact Array.getElem_replicate _
  | pub k =>
    unfold BufPiece.len at h
    dsimp only at h
    unfold BufPiece.toBA BufPiece.read wPub pubkeyByte
    have h8 (v : UInt64) : (wWord v).size = 8 := rfl
    rw [byteArrayRead_append, byteArrayRead_append, byteArrayRead_append,
      ByteArray.size_append, ByteArray.size_append, h8, h8, h8]
    by_cases h1 : i < 8
    · simp only [h1, show i < 8 + 8 by omega, show i < 8 + 8 + 8 by omega, ↓reduceIte]
      exact byteArrayRead_wWord k.w0 i h1
    · by_cases h2 : i < 16
      · simp only [h1, h2, show i < 8 + 8 + 8 by omega, ↓reduceIte]
        exact byteArrayRead_wWord k.w1 (i - 8) (by omega)
      · by_cases h3 : i < 24
        · simp only [h1, h2, h3, ↓reduceIte]
          exact byteArrayRead_wWord k.w2 (i - 16) (by omega)
        · simp only [h1, h2, h3, ↓reduceIte]
          exact byteArrayRead_wWord k.w3 (i - 24) (by omega)
  | bytes _ => rfl

private theorem foldl_size (ps : List BufPiece) (acc : ByteArray) :
    (ps.foldl (fun b q => b ++ q.toBA) acc).size = acc.size + piecesLen ps := by
  induction ps generalizing acc with
  | nil => simp [piecesLen]
  | cons q qs ih =>
    simp only [List.foldl_cons, piecesLen]
    rw [ih, ByteArray.size_append, BufPiece.toBA_size]
    omega

private theorem foldl_read (ps : List BufPiece) (acc : ByteArray) (i : Nat) :
    byteArrayRead (ps.foldl (fun b q => b ++ q.toBA) acc) i =
      if i < acc.size then byteArrayRead acc i else readPieces ps (i - acc.size) := by
  induction ps generalizing acc i with
  | nil =>
    simp only [List.foldl_nil, readPieces]
    by_cases h : i < acc.size
    · simp only [h, ↓reduceIte]
    · simp only [h, ↓reduceIte, byteArrayRead, ↓reduceDIte]
  | cons q qs ih =>
    simp only [List.foldl_cons, readPieces]
    rw [ih, ByteArray.size_append, BufPiece.toBA_size, byteArrayRead_append]
    by_cases h1 : i < acc.size
    · simp only [h1, show i < acc.size + q.len by omega, ↓reduceIte]
    · by_cases h2 : i - acc.size < q.len
      · simp only [h1, h2, show i < acc.size + q.len by omega, ↓reduceIte]
        exact byteArrayRead_piece q _ h2
      · simp only [h1, h2, show ¬ i < acc.size + q.len by omega, ↓reduceIte,
          show i - (acc.size + q.len) = i - acc.size - q.len by omega]

theorem baOfPieces_size (ps : List BufPiece) : (baOfPieces ps).size = piecesLen ps := by
  cases ps with
  | nil => rfl
  | cons p qs =>
    unfold baOfPieces piecesLen
    rw [foldl_size, BufPiece.toBA_size]

theorem byteArrayRead_baOfPieces (ps : List BufPiece) (i : Nat) :
    byteArrayRead (baOfPieces ps) i = readPieces ps i := by
  cases ps with
  | nil =>
    simp only [baOfPieces, readPieces, byteArrayRead, ByteArray.size_empty,
      Nat.not_lt_zero, ↓reduceDIte]
  | cons p qs =>
    unfold baOfPieces readPieces
    rw [foldl_read, BufPiece.toBA_size]
    by_cases h : i < p.len
    · simp only [h, ↓reduceIte]
      exact byteArrayRead_piece p i h
    · simp only [h, ↓reduceIte]

/-! ### 2. Linear-Scan `O(accounts + pieces)` Fast Serializer (`fastSerializeMem`) -/

/-- Fast piece-backed account slot byte reader matching `slotByte`. -/
def fastSlotByte (spec : SerializedAccSpec) (ps : List BufPiece) (sz off : Nat) : UInt8 :=
  if spec.isDup then if off == 0 then spec.dupIdx else 0
  else if off == 0 then ABI.nonDupMarker
  else if off == 1 then spec.isSigner
  else if off == 2 then spec.isWritable
  else if off == 3 then spec.isExecutable
  else if off < 8 then 0
  else if off < 40 then pubkeyByte spec.key (off - 8)
  else if off < 72 then pubkeyByte spec.owner (off - 40)
  else if off < 80 then u64Byte spec.lamports (off - 72)
  else if off < 88 then u64Byte spec.dataLen (off - 80)
  else if off < 88 + sz then readPieces ps (off - 88)
  else 0

/-- Fast piece-backed account list memory reader matching `readAccsMem`. -/
def fastReadAccsMem (rel : Nat) : List (List BufPiece × Nat × SerializedAccSpec) → UInt8
  | [] => 0
  | (ps, sz, spec) :: rest =>
    if rel < spec.stride.toNat then fastSlotByte spec ps sz rel
    else fastReadAccsMem (rel - spec.stride.toNat) rest

/-- Fast piece-backed transaction memory image matching `serializeMem`. -/
def fastSerializeMem (dpairs : List (List BufPiece × Nat × SerializedAccSpec))
    (specsLen totalAccs : Nat) (ix : ByteArray) (progId : Pubkey) : Ptr → UInt8 :=
  fun addr =>
    if addr.toNat < ACC_MEM_LO.toNat then 0
    else
      let r := addr.toNat - ACC_MEM_LO.toNat
      if r < 8 then u64Byte (UInt64.ofNat specsLen) r
      else if r < 8 + totalAccs then fastReadAccsMem (r - 8) dpairs
      else if r < 8 + totalAccs + 8 then u64Byte (UInt64.ofNat ix.size) (r - (8 + totalAccs))
      else if r < 8 + totalAccs + 8 + ix.size then byteArrayRead ix (r - (8 + totalAccs + 8))
      else if r < 8 + totalAccs + 8 + ix.size + 32 then
        pubkeyByte progId (r - (8 + totalAccs + 8 + ix.size))
      else accPointerByte (dpairs.map (·.2.2)) (8 + totalAccs + 8 + ix.size + 32) r

/-- Pinned CPI caller slot privilege table built directly from a precomputed `specs` list. -/
def callerPrivsOfSpecs (specs : List SerializedAccSpec) : UInt64 → Option (Bool × Bool) :=
  pinCpiCallerSlots fun p =>
    let idxs := List.range specs.length
    (idxs.find? fun i => p == accPtr ACC_MEM_LO specs i + ABI.accLamportsOffset).bind fun i =>
      match specs[i]? with
      | some spec => if spec.isDup then none else some (spec.isSigner != 0, spec.isWritable != 0)
      | none => none

/-- Fast concrete `SvmState` matching `serializeTxWithCpi`. -/
def fastSerializeTxWithCpi (c : Chain) (specs : List SerializedAccSpec)
    (dpairs : List (List BufPiece × Nat × SerializedAccSpec))
    (specsLen totalAccs : Nat) (ix : ByteArray) (progId : Pubkey)
    (hCpi : VerifyCpiHandler) : SvmState :=
  { mem                 := fastSerializeMem dpairs specsLen totalAccs ix progId
    stackSp             := STACK_MEM_HI
    slot                := c.slot
    epochStartTimestamp := c.epochStartTimestamp
    epoch               := c.epoch
    leaderScheduleEpoch := c.leaderScheduleEpoch
    unixTimestamp       := c.unixTimestamp
    rent                := c.rent
    callerProgramId     := pubkeyToBytes progId
    txDataAllocated     := 0
    cpiHandler          := hCpi
    cpiTrace            := []
    callerSlotPrivileges := callerPrivsOfSpecs specs
    callerSlots := callerSlotsOfSpecs ACC_MEM_LO specs }

/-- Fast concrete `SvmState` matching `serializeTx`. -/
def fastSerializeTx (c : Chain) (specs : List SerializedAccSpec)
    (dpairs : List (List BufPiece × Nat × SerializedAccSpec))
    (specsLen totalAccs : Nat) (ix : ByteArray) (progId : Pubkey) : SvmState :=
  fastSerializeTxWithCpi c specs dpairs specsLen totalAccs ix progId defaultCpiHandler

private theorem slotByte_eq_fast (spec : SerializedAccSpec) (ps : List BufPiece) (sz off : Nat)
    (hSz : piecesLen ps = sz) :
    slotByte spec (baOfPieces ps) off = fastSlotByte spec ps sz off := by
  unfold slotByte fastSlotByte
  rw [baOfPieces_size, hSz]
  simp only [byteArrayRead_baOfPieces]

theorem readAccsMem_eq_fast (c : Chain) :
    ∀ (pairs : List (TxAccMeta × SerializedAccSpec))
      (dpairs : List (List BufPiece × Nat × SerializedAccSpec)) (rel : Nat),
      pairs.length = dpairs.length →
      (∀ j (h1 : j < pairs.length) (h2 : j < dpairs.length),
        (c.acctOrEmpty (pairs[j]'h1).1.key).data = baOfPieces (dpairs[j]'h2).1 ∧
        piecesLen (dpairs[j]'h2).1 = (dpairs[j]'h2).2.1 ∧
        (pairs[j]'h1).2 = (dpairs[j]'h2).2.2) →
      readAccsMem c rel pairs = fastReadAccsMem rel dpairs
  | [], [], _, _, _ => rfl
  | (m, spec) :: rest, (ps, sz, spec') :: drest, rel, hLen, hAll => by
    obtain ⟨hD, hSz, hSp⟩ := hAll 0 (by simp) (by simp)
    simp only [List.getElem_cons_zero] at hD hSz hSp
    subst hSp
    unfold readAccsMem fastReadAccsMem
    split
    · rw [hD]
      exact slotByte_eq_fast spec ps sz rel hSz
    · exact readAccsMem_eq_fast c rest drest _ (Nat.succ.inj hLen)
        (fun j hj1 hj2 => hAll (j + 1) (Nat.succ_lt_succ hj1) (Nat.succ_lt_succ hj2))
  | [], _ :: _, _, hLen, _ => by cases hLen
  | _ :: _, [], _, hLen, _ => by cases hLen

theorem serializeMem_eq_fast (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey)
    (specs : List SerializedAccSpec) (dpairs : List (List BufPiece × Nat × SerializedAccSpec))
    (specsLen totalAccs : Nat)
    (hSp : txAccSpecs c metas signers = specs)
    (hPLen : (metas.zip specs).length = dpairs.length)
    (hAll : ∀ j (h1 : j < (metas.zip specs).length) (h2 : j < dpairs.length),
      (c.acctOrEmpty ((metas.zip specs)[j]'h1).1.key).data = baOfPieces (dpairs[j]'h2).1 ∧
      piecesLen (dpairs[j]'h2).1 = (dpairs[j]'h2).2.1 ∧
      ((metas.zip specs)[j]'h1).2 = (dpairs[j]'h2).2.2)
    (hLen : specs.length = specsLen) (hTot : totalAccsBytes specs = totalAccs) :
    serializeMem c metas signers ix progId =
      fastSerializeMem dpairs specsLen totalAccs ix progId := by
  have hSpecs : dpairs.map (·.2.2) = specs := by
    have hLenSpecs : specs.length = metas.length := hSp ▸ txAccSpecs_length c metas signers
    refine List.ext_getElem (by simp [← hPLen, hLenSpecs]) fun j h1 h2 => ?_
    have hj : j < dpairs.length := by simpa using h1
    have := (hAll j (hPLen ▸ hj) hj).2.2
    simpa using this.symm
  funext addr
  unfold serializeMem fastSerializeMem
  rw [hSp, hLen, hTot, hSpecs]
  dsimp only
  split
  · rfl
  · split
    · rfl
    · split
      · exact readAccsMem_eq_fast c (metas.zip specs) dpairs _ hPLen hAll
      · rfl

/-- Exact `SvmState` equality transporting `fastSerializeTxWithCpi` to `serializeTxWithCpi`. -/
theorem fastSerializeMem_eq_serializeTxWithCpi (c : Chain) (metas : List TxAccMeta)
    (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey) (hCpi : VerifyCpiHandler)
    (specs : List SerializedAccSpec) (dpairs : List (List BufPiece × Nat × SerializedAccSpec))
    (specsLen totalAccs : Nat)
    (hSp : txAccSpecs c metas signers = specs)
    (hPLen : (metas.zip specs).length = dpairs.length)
    (hAll : ∀ j (h1 : j < (metas.zip specs).length) (h2 : j < dpairs.length),
      (c.acctOrEmpty ((metas.zip specs)[j]'h1).1.key).data = baOfPieces (dpairs[j]'h2).1 ∧
      piecesLen (dpairs[j]'h2).1 = (dpairs[j]'h2).2.1 ∧
      ((metas.zip specs)[j]'h1).2 = (dpairs[j]'h2).2.2)
    (hLen : specs.length = specsLen) (hTot : totalAccsBytes specs = totalAccs) :
    serializeTxWithCpi c metas signers ix progId hCpi =
      fastSerializeTxWithCpi c specs dpairs specsLen totalAccs ix progId hCpi := by
  have hMem := serializeMem_eq_fast c metas signers ix progId specs dpairs specsLen totalAccs
    hSp hPLen hAll hLen hTot
  unfold serializeTxWithCpi serializeTx fastSerializeTxWithCpi callerPrivsOfSpecs
  rw [hMem, hSp]
  rfl

/-- Exact `SvmState` equality transporting `fastSerializeTx` to `serializeTx`. -/
theorem fastSerializeMem_eq_serializeTx (c : Chain) (metas : List TxAccMeta)
    (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (specs : List SerializedAccSpec) (dpairs : List (List BufPiece × Nat × SerializedAccSpec))
    (specsLen totalAccs : Nat)
    (hSp : txAccSpecs c metas signers = specs)
    (hPLen : (metas.zip specs).length = dpairs.length)
    (hAll : ∀ j (h1 : j < (metas.zip specs).length) (h2 : j < dpairs.length),
      (c.acctOrEmpty ((metas.zip specs)[j]'h1).1.key).data = baOfPieces (dpairs[j]'h2).1 ∧
      piecesLen (dpairs[j]'h2).1 = (dpairs[j]'h2).2.1 ∧
      ((metas.zip specs)[j]'h1).2 = (dpairs[j]'h2).2.2)
    (hLen : specs.length = specsLen) (hTot : totalAccsBytes specs = totalAccs) :
    serializeTx c metas signers ix progId =
      fastSerializeTx c specs dpairs specsLen totalAccs ix progId := by
  rw [← serializeTxWithCpi_default]
  exact fastSerializeMem_eq_serializeTxWithCpi c metas signers ix progId defaultCpiHandler
    specs dpairs specsLen totalAccs hSp hPLen hAll hLen hTot

/-! ### 3. Concrete `Chain` Builder & List-Lookup Eliminators -/

/-- Construct a `ChainAcct` from key, owner, lamports, data, and optional executable flag. -/
def mkAcct (key owner : Pubkey) (lamports : UInt64) (data : ByteArray)
    (executable : Bool := false) : ChainAcct :=
  ⟨key, owner, lamports, data, executable⟩

/-- Construct a concrete `Chain` from a slot and account list with `keysConsistent` proved once. -/
def mkChain (slot : UInt64) (accts : List ChainAcct)
    (epochStartTimestamp : UInt64 := 0) (epoch : UInt64 := 0)
    (leaderScheduleEpoch : UInt64 := 0) (unixTimestamp : UInt64 := 0)
    (rent : RentSysvar := {}) : Chain where
  slot := slot
  epochStartTimestamp := epochStartTimestamp
  epoch := epoch
  leaderScheduleEpoch := leaderScheduleEpoch
  unixTimestamp := unixTimestamp
  rent := rent
  accts := fun k => accts.find? (fun a => a.key == k)
  keysConsistent := fun _ _ h => by
    simpa only [beq_iff_eq] using List.find?_some h

theorem mkChain_accts (slot : UInt64) (accts : List ChainAcct) (k : Pubkey) :
    (mkChain slot accts).accts k = accts.find? (fun a => a.key == k) := rfl

theorem find?_key_hit {a : ChainAcct} {xs : List ChainAcct} {k : Pubkey} (h : a.key = k) :
    (a :: xs).find? (fun x => x.key == k) = some a :=
  List.find?_cons_of_pos (by
    rw [h]
    exact beq_self_eq_true k)

theorem find?_key_miss {a : ChainAcct} {xs : List ChainAcct} {k k' : Pubkey}
    (h : a.key = k') (hne : ¬ ((k' == k) = true)) :
    (a :: xs).find? (fun x => x.key == k) = xs.find? (fun x => x.key == k) :=
  List.find?_cons_of_neg (by
    rw [h]
    exact hne)

theorem acctOrEmpty_data_of_accts {c : Chain} {k : Pubkey} {a : ChainAcct}
    (h : c.accts k = some a) : (c.acctOrEmpty k).data = a.data := by
  unfold Chain.acctOrEmpty
  rw [h]

/-! ### 4. Decidable Step Witnesses (`stepOk`, `stepErrCode`, `stepOkU64`, `stepOkPred`) -/

/-- Decidable check that an `SvmStep` succeeded. -/
def stepOk {α : Type} (step : SvmStep α) : Bool :=
  match step with
  | .ok _ _ => true
  | .err _ _ => false

theorem of_stepOk {step : SvmStep Unit} (h : stepOk step = true) :
    ∃ sPost, step = .ok () sPost := by
  unfold stepOk at h
  cases step with
  | err _ _ => cases h
  | ok u sPost =>
    cases u
    exact ⟨sPost, rfl⟩

theorem of_stepOk_val {α : Type} {step : SvmStep α} (h : stepOk step = true) :
    ∃ r sPost, step = .ok r sPost := by
  unfold stepOk at h
  cases step with
  | err _ _ => cases h
  | ok r sPost => exact ⟨r, sPost, rfl⟩

/-- Decidable check that an `SvmStep` returned `.err code _` (checks error code only,
    without inspecting rollback state). -/
def stepErrCode {α : Type} (step : SvmStep α) (code : UInt64) : Bool :=
  match step with
  | .err e _ => e == code
  | .ok _ _ => false

theorem of_stepErrCode {α : Type} {step : SvmStep α} {code : UInt64}
    (h : stepErrCode step code = true) :
    ∃ sErr, step = .err code sErr := by
  unfold stepErrCode at h
  cases step with
  | ok _ _ => cases h
  | err e sErr => exact ⟨sErr, congrArg (SvmStep.err · sErr) (beq_iff_eq.mp h)⟩

/-- Decidable check that an `SvmStep Unit` succeeded with post-state `post.readU64 p = v`. -/
def stepOkU64 (step : SvmStep Unit) (p v : UInt64) : Bool :=
  match step with
  | .ok () post => post.readU64 p == v
  | .err _ _ => false

theorem of_stepOkU64 {step : SvmStep Unit} {p v : UInt64} (h : stepOkU64 step p v = true) :
    ∃ post, step = .ok () post ∧ post.readU64 p = v := by
  unfold stepOkU64 at h
  cases step with
  | err _ _ => cases h
  | ok u post =>
    cases u
    exact ⟨post, rfl, beq_iff_eq.mp h⟩

/-- Decidable check that an `SvmStep` succeeded and satisfied `pred r post = true`. -/
def stepOkPred {α : Type} (step : SvmStep α) (pred : α → SvmState → Bool) : Bool :=
  match step with
  | .ok r post => pred r post
  | .err _ _ => false

theorem of_stepOkPred {α : Type} {step : SvmStep α} {pred : α → SvmState → Bool}
    (h : stepOkPred step pred = true) :
    ∃ r post, step = .ok r post ∧ pred r post = true := by
  unfold stepOkPred at h
  cases step with
  | err _ _ => cases h
  | ok r post => exact ⟨r, post, rfl, h⟩

end LeanSVM.Verify.WitnessAuto

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.WitnessAuto."
