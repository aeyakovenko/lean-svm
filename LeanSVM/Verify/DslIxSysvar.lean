import LeanSVM.Verify.DslFeeds
import LeanSVM.Verify.IxWindow

/-!
# LeanSVM.Verify.DslIxSysvar

Deliverable for `lean-svm#128` Item `#27` — Instructions-Sysvar Introspection
(`Sysvar1nstructions1111111111111111111111111`):
- Canonical `sysvarInstructionsId : Pubkey` and key-pinning guard `requireIxSysvar`.
- Pure `ByteArray` decoders matching Solana Agave `solana_instructions_sysvar` layout:
  `ixSysvarNumInstructions`, `ixSysvarCurrentIndex`, `ixSysvarEntryOffset`, `decodeIxSysvarEntry`
  (`numAccounts`, `progOff`, `programId`, `dataLen`, `dataOff`), and data byte/word accessors.
- Declarative `Query` readers (`queryU16`, `queryIxSysvarNumInstructions`,
  `queryIxSysvarCurrentIndex`, `queryIxSysvarEntryOffset`, `queryIxSysvarEntry`,
  `queryIxSysvarCurrentEntry`, `queryIxSysvarDataByte`, `queryIxSysvarDataWord`, `queryIxSysvarAccountKey`) with full
  `bounded` and `eval_ok_iff` / `eval_eq` theorems.
- Direct `AccountView` (`SolanaM`) readers with `SvmState` ↔ `ByteArray` spec lemmas and
  atomic-tx / anti-CPI-wrapper predicates (`IxSysvarCurrentProgEq`, `IxSysvarSiblingProgEq`).
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslIxSysvar

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith
open LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.DslFeeds

/-! ### 1. Canonical Sysvar Pubkey & Little-Endian `u16` Helpers -/

/-- Canonical Solana Instructions Sysvar ID (`Sysvar1nstructions1111111111111111111111111`). -/
def sysvarInstructionsId : Pubkey :=
  ⟨0x66d17b1817d5a706, 0xc0c2fd5504d4da35, 0xa57556218fc624c1, 0x000000085fcbbadb⟩

/-- Little-endian 16-bit unsigned integer decoded from `ba` at byte offset `off`. -/
def byteArrayReadU16 (ba : ByteArray) (off : Nat) : UInt16 :=
  (byteArrayRead ba off).toUInt16 ||| ((byteArrayRead ba (off + 1)).toUInt16 <<< 8)

private theorem u64_add_1_toNat {o : UInt64} (h : o.toNat + 1 < 2 ^ 64) :
    (o + 1).toNat = o.toNat + 1 := by
  rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt h]

private theorem fits2_sub {ι : Type} {x : Query.Inputs ι} {i : ι} {off : UInt64}
    (h : Fits x i off 2) :
    Fits x i off 1 ∧ Fits x i (off + 1) 1 ∧ (off + 1).toNat = off.toNat + 1 := by
  unfold Fits AccountRegion.fits at h ⊢
  have hModLt : (UInt64.ofNat (x.acct i).data.size).toNat < 2 ^ 64 :=
    (UInt64.ofNat (x.acct i).data.size).toNat_lt
  have hA1 : (off + 1).toNat = off.toNat + 1 := u64_add_1_toNat (by omega)
  exact ⟨by omega, by
    rw [hA1]
    omega, hA1⟩

private theorem fits_of_le_size {ι : Type} {x : Query.Inputs ι} {i : ι} {off : UInt64} {w : Nat}
    (h : off.toNat + w ≤ (UInt64.ofNat (x.acct i).data.size).toNat) : Fits x i off w := h

/-- Require account slot `i` to have key `Sysvar1nstructions1111111111111111111111111`. -/
@[inline] def requireIxSysvar {ι : Type} {l : Nat} (i : ι)
    (err : UInt64 := Err.invalidAccountData) : Query ι l Unit :=
  requireKeyEqConst (.account i) sysvarInstructionsId err

theorem requireIxSysvar_bounded {ι : Type} {l : Nat} (i : ι) (err : UInt64) (x : Query.Inputs ι) :
    (requireIxSysvar (l := l) i err).bounded x :=
  requireKeyEqConst_bounded (.account i) sysvarInstructionsId err trivial

theorem requireIxSysvar_eval_ok_iff {ι : Type} {l : Nat} (i : ι) (err : UInt64) (x : Query.Inputs ι) :
    (requireIxSysvar (l := l) i err).eval x = .ok () ↔ x.key i = sysvarInstructionsId :=
  requireKeyEqConst_eval_ok_iff (.account i) sysvarInstructionsId err x

/-- Declarative `Query` reader for a little-endian `UInt16` at byte offset `off` in account `i`. -/
@[inline] def queryU16 {ι : Type} {l : Nat} (i : ι) (off : UInt64) : Query ι l UInt16 :=
  ⟨fun p => do
      let base := AccountView.dataPtr (p.slot i)
      let b0 ← loadU8 base off
      let b1 ← loadU8 base (off + 1)
      Pure.pure (b0.toUInt16 ||| (b1.toUInt16 <<< 8)),
    fun x => .ok (byteArrayReadU16 (x.acct i).data off.toNat),
    fun x => Fits x i off 2, by
    intro x p s h fit
    obtain ⟨h0, h1, hA1⟩ := fits2_sub fit
    have hb0 := h.byte i off h0
    have hb1 := h.byte i (off + 1) h1
    rw [hA1] at hb1
    simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, hb0, hb1,
      Query.result, byteArrayReadU16]⟩

theorem queryU16_eval {ι : Type} {l : Nat} (i : ι) (off : UInt64) (x : Query.Inputs ι) :
    (queryU16 (l := l) i off).eval x = .ok (byteArrayReadU16 (x.acct i).data off.toNat) := rfl

theorem queryU16_bounded {ι : Type} {l : Nat} (i : ι) (off : UInt64) {x : Query.Inputs ι}
    (h : Fits x i off 2) : (queryU16 (l := l) i off).bounded x := h

/-! ### 2. Pure `ByteArray` Decoders for the Instructions Sysvar -/

/-- Number of top-level instructions in the transaction (`u16` LE at offset 0). -/
def ixSysvarNumInstructions (ba : ByteArray) : UInt16 :=
  byteArrayReadU16 ba 0

/-- Index of the currently executing top-level instruction (`u16` LE at last 2 bytes `ba.size - 2`). -/
def ixSysvarCurrentIndex (ba : ByteArray) : UInt16 :=
  byteArrayReadU16 ba (ba.size - 2)

/-- Byte offset of serialized instruction `idx` (`u16` LE at `2 + 2 * idx`). -/
def ixSysvarEntryOffset (ba : ByteArray) (idx : Nat) : UInt16 :=
  byteArrayReadU16 ba (2 + 2 * idx)

/-- Decoded header & data slice pointers for an instruction entry inside the Instructions sysvar. -/
structure IxSysvarEntry where
  entryOff    : UInt64
  numAccounts : UInt16
  progOff     : UInt64
  programId   : Pubkey
  dataLen     : UInt16
  dataOff     : UInt64
  deriving DecidableEq, Repr

/-- Pure `ByteArray` decoder for serialized instruction `idx` inside the Instructions sysvar. -/
def decodeIxSysvarEntry (ba : ByteArray) (idx : Nat) : IxSysvarEntry :=
  let off : UInt64 := (ixSysvarEntryOffset ba idx).toUInt64
  let numAccs : UInt16 := byteArrayReadU16 ba off.toNat
  let progOff : UInt64 := off + 2 + numAccs.toUInt64 * 33
  let progId : Pubkey := byteArrayReadPubkey ba progOff.toNat
  let dLen : UInt16 := byteArrayReadU16 ba (progOff + 32).toNat
  { entryOff    := off
    numAccounts := numAccs
    progOff     := progOff
    programId   := progId
    dataLen     := dLen
    dataOff     := progOff + 34 }

/-- Read one instruction-data byte at relative offset `relOff` from a decoded `IxSysvarEntry`. -/
def decodeIxSysvarDataByte (ba : ByteArray) (e : IxSysvarEntry) (relOff : Nat) : UInt8 :=
  byteArrayRead ba (e.dataOff.toNat + relOff)

/-- Read one instruction-data `UInt64` word at relative offset `relOff` from a decoded `IxSysvarEntry`. -/
def decodeIxSysvarDataWord (ba : ByteArray) (e : IxSysvarEntry) (relOff : Nat) : UInt64 :=
  byteArrayReadU64 ba (e.dataOff.toNat + relOff)

/-- Key of account `j` of a decoded entry. An entry is a `u16` account count, then per account one flag byte and the
    32-byte key, then the program id. -/
def decodeIxSysvarAccountKey (ba : ByteArray) (e : IxSysvarEntry) (j : Nat) : Pubkey :=
  byteArrayReadPubkey ba (e.entryOff.toNat + 3 + 33 * j)

/-! ### 3. Bounds Predicates & Atomic-Tx Security Predicates -/

/-- Exact validity bounds ensuring serialized instruction `idx` fits cleanly inside `ba`. -/
def IxSysvarEntryFits (ba : ByteArray) (idx : UInt16) : Prop :=
  let sz := (UInt64.ofNat ba.size).toNat
  let off := (ixSysvarEntryOffset ba idx.toNat).toNat
  let numAccs := (byteArrayReadU16 ba off).toNat
  let progOff := off + 2 + numAccs * 33
  let dLen := (byteArrayReadU16 ba (progOff + 32)).toNat
  4 ≤ sz ∧
  idx.toNat < (ixSysvarNumInstructions ba).toNat ∧
  2 + 2 * idx.toNat + 2 ≤ sz ∧
  off + 2 ≤ sz ∧
  progOff + 34 ≤ sz ∧
  progOff + 34 + dLen ≤ sz

/-- Atomic-tx / anti-CPI-wrapper predicate: the top-level instruction at `currentIndex`
    invokes `expectedProg` directly (so this handler is NOT being called via an outer CPI wrapper). -/
def IxSysvarCurrentProgEq (ba : ByteArray) (expectedProg : Pubkey) : Prop :=
  let cur := ixSysvarCurrentIndex ba
  IxSysvarEntryFits ba cur ∧ (decodeIxSysvarEntry ba cur.toNat).programId = expectedProg

/-- Sibling-instruction predicate: top-level instruction `sibIdx` invokes `expectedProg`. -/
def IxSysvarSiblingProgEq (ba : ByteArray) (sibIdx : UInt16) (expectedProg : Pubkey) : Prop :=
  IxSysvarEntryFits ba sibIdx ∧ (decodeIxSysvarEntry ba sibIdx.toNat).programId = expectedProg

/-! ### 4. Declarative `Query` Introspection Combinators -/

section QueryIxSysvar
variable {ι : Type} {l : Nat}

/-- Read `num_instructions` (`u16` at offset 0) after checking `dataLen ≥ 4`. -/
@[inline] def queryIxSysvarNumInstructions (i : ι)
    (err : UInt64 := Err.invalidAccountData) : Query ι l UInt16 := do
  let sz ← Query.size i
  Query.check (4 <= sz) err
  queryU16 i 0

theorem queryIxSysvarNumInstructions_bounded (i : ι) (err : UInt64) (x : Query.Inputs ι) :
    (queryIxSysvarNumInstructions (l := l) i err).bounded x := by
  refine ⟨trivial, fun sz hSz => ⟨trivial, fun _ hCk => ?_⟩⟩
  simp only [Query.size, Except.ok.injEq] at hSz
  subst hSz
  simp only [Query.check] at hCk
  split at hCk
  · rename_i hGe
    have hLe : 4 ≤ (UInt64.ofNat (x.acct i).data.size).toNat := by
      simpa [UInt64.le_iff_toNat_le] using hGe
    have h0 : (0 : UInt64).toNat = 0 := rfl
    exact fits_of_le_size (by omega)
  · cases hCk

theorem queryIxSysvarNumInstructions_eval_ok_iff (i : ι) (err : UInt64) (x : Query.Inputs ι)
    (n : UInt16) :
    (queryIxSysvarNumInstructions (l := l) i err).eval x = .ok n ↔
      4 ≤ (UInt64.ofNat (x.acct i).data.size).toNat ∧
        n = ixSysvarNumInstructions (x.acct i).data := by
  unfold queryIxSysvarNumInstructions ixSysvarNumInstructions
  simp only [Query.query_bind, Query.size, Query.check, queryU16_eval, Except.ok.injEq]
  constructor
  · rintro ⟨_, rfl, _, hCk, hN⟩
    split at hCk
    · rename_i hGe
      have hLe : 4 ≤ (UInt64.ofNat (x.acct i).data.size).toNat := by
        simpa [UInt64.le_iff_toNat_le] using hGe
      exact ⟨hLe, hN.symm⟩
    · cases hCk
  · rintro ⟨hLe, rfl⟩
    have hGe : decide (4 ≤ UInt64.ofNat (x.acct i).data.size) = true := by
      rw [decide_eq_true_eq, UInt64.le_iff_toNat_le]
      exact hLe
    exact ⟨_, rfl, (), by simp [hGe], rfl⟩

/-- Read `current_index` (`u16` at `dataLen - 2`) after checking `dataLen ≥ 4`. -/
@[inline] def queryIxSysvarCurrentIndex (i : ι)
    (err : UInt64 := Err.invalidAccountData) : Query ι l UInt16 := do
  let sz ← Query.size i
  Query.check (4 <= sz) err
  queryU16 i (sz - 2)

theorem queryIxSysvarCurrentIndex_bounded (i : ι) (err : UInt64) (x : Query.Inputs ι) :
    (queryIxSysvarCurrentIndex (l := l) i err).bounded x := by
  refine ⟨trivial, fun sz hSz => ⟨trivial, fun _ hCk => ?_⟩⟩
  simp only [Query.size, Except.ok.injEq] at hSz
  subst hSz
  simp only [Query.check] at hCk
  split at hCk
  · rename_i hGe
    have h4 : (4 : UInt64) ≤ UInt64.ofNat (x.acct i).data.size := by simpa using hGe
    have h2 : (2 : UInt64) ≤ UInt64.ofNat (x.acct i).data.size :=
      UInt64.le_trans (by decide) h4
    have hSub : (UInt64.ofNat (x.acct i).data.size - 2).toNat =
        (UInt64.ofNat (x.acct i).data.size).toNat - 2 :=
      UInt64.toNat_sub_of_le _ _ h2
    have hLe : 4 ≤ (UInt64.ofNat (x.acct i).data.size).toNat := by
      simpa [UInt64.le_iff_toNat_le] using h4
    exact fits_of_le_size (by
      rw [hSub]
      omega)
  · cases hCk

theorem queryIxSysvarCurrentIndex_eval_ok_iff (i : ι) (err : UInt64) (x : Query.Inputs ι)
    (hSmall : (x.acct i).data.size < 2 ^ 64) (idx : UInt16) :
    (queryIxSysvarCurrentIndex (l := l) i err).eval x = .ok idx ↔
      4 ≤ (x.acct i).data.size ∧ idx = ixSysvarCurrentIndex (x.acct i).data := by
  have hSzNat : (UInt64.ofNat (x.acct i).data.size).toNat = (x.acct i).data.size := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hSmall]
  unfold queryIxSysvarCurrentIndex ixSysvarCurrentIndex
  simp only [Query.query_bind, Query.size, Query.check, queryU16_eval, Except.ok.injEq]
  constructor
  · rintro ⟨_, rfl, _, hCk, hIdx⟩
    split at hCk
    · rename_i hGe
      have h4 : (4 : UInt64) ≤ UInt64.ofNat (x.acct i).data.size := by simpa using hGe
      have h2 : (2 : UInt64) ≤ UInt64.ofNat (x.acct i).data.size :=
        UInt64.le_trans (by decide) h4
      have hSub : (UInt64.ofNat (x.acct i).data.size - 2).toNat = (x.acct i).data.size - 2 := by
        rw [UInt64.toNat_sub_of_le _ _ h2, hSzNat]
        rfl
      rw [hSub] at hIdx
      have hLe : 4 ≤ (x.acct i).data.size := by
        have h' := UInt64.le_iff_toNat_le.mp h4
        rw [hSzNat] at h'
        exact h'
      exact ⟨hLe, hIdx.symm⟩
    · cases hCk
  · rintro ⟨hLe, rfl⟩
    have h4 : (4 : UInt64) ≤ UInt64.ofNat (x.acct i).data.size := by
      rw [UInt64.le_iff_toNat_le, hSzNat]
      exact hLe
    have h2 : (2 : UInt64) ≤ UInt64.ofNat (x.acct i).data.size :=
      UInt64.le_trans (by decide) h4
    have hSub : (UInt64.ofNat (x.acct i).data.size - 2).toNat = (x.acct i).data.size - 2 := by
      rw [UInt64.toNat_sub_of_le _ _ h2, hSzNat]
      rfl
    have hGe : decide ((4 : UInt64) ≤ UInt64.ofNat (x.acct i).data.size) = true :=
      decide_eq_true h4
    refine ⟨_, rfl, (), by simp [hGe], ?_⟩
    rw [hSub]

/-- Read and bounds-check serialized instruction `idx` (`numAccounts`, `programId`, `dataLen`,
    `dataOff`) from Instructions sysvar account slot `i`. -/
@[inline] def queryIxSysvarEntry (i : ι) (idx : UInt16)
    (err : UInt64 := Err.invalidAccountData) : Query ι l IxSysvarEntry := do
  let sz ← Query.size i
  Query.check (4 <= sz) err
  let numIx ← queryU16 i 0
  Query.check (idx < numIx) err
  let tabOff : UInt64 := 2 + idx.toUInt64 * 2
  Query.check (tabOff + 2 <= sz) err
  let off16 ← queryU16 i tabOff
  let off : UInt64 := off16.toUInt64
  Query.check (off + 2 <= sz) err
  let numAccs ← queryU16 i off
  let progOff : UInt64 := off + 2 + numAccs.toUInt64 * 33
  Query.check (progOff + 34 <= sz) err
  let progId ← pubkeyField i progOff
  let dLen ← queryU16 i (progOff + 32)
  Query.check (progOff + 34 + dLen.toUInt64 <= sz) err
  Pure.pure ⟨off, numAccs, progOff, progId, dLen, progOff + 34⟩

private theorem tabOff_toNat (idx : UInt16) :
    (2 + idx.toUInt64 * 2 : UInt64).toNat = 2 + 2 * idx.toNat := by
  have hIdx : idx.toNat < 65536 := idx.toNat_lt
  have hMul : (idx.toUInt64 * 2).toNat = 2 * idx.toNat := by
    rw [UInt64.toNat_mul, UInt16.toNat_toUInt64, show (2 : UInt64).toNat = 2 from rfl,
      Nat.mod_eq_of_lt (by omega)]
    omega
  rw [UInt64.toNat_add, show (2 : UInt64).toNat = 2 from rfl, hMul, Nat.mod_eq_of_lt (by omega)]

private theorem progOff_toNat (off numAccs : UInt16) :
    (off.toUInt64 + 2 + numAccs.toUInt64 * 33 : UInt64).toNat =
      off.toNat + 2 + numAccs.toNat * 33 := by
  have h1 : off.toNat < 65536 := off.toNat_lt
  have h2 : numAccs.toNat < 65536 := numAccs.toNat_lt
  have hOff2 : (off.toUInt64 + 2).toNat = off.toNat + 2 := by
    rw [UInt64.toNat_add, UInt16.toNat_toUInt64, show (2 : UInt64).toNat = 2 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have hMul : (numAccs.toUInt64 * 33).toNat = numAccs.toNat * 33 := by
    rw [UInt64.toNat_mul, UInt16.toNat_toUInt64, show (33 : UInt64).toNat = 33 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  rw [UInt64.toNat_add, hOff2, hMul, Nat.mod_eq_of_lt (by omega)]

/-- `queryIxSysvarEntry` is unconditionally bounded (SIMD-0460 safe across all branches). -/
theorem queryIxSysvarEntry_bounded (i : ι) (idx : UInt16) (err : UInt64) (x : Query.Inputs ι) :
    (queryIxSysvarEntry (l := l) i idx err).bounded x := by
  have hIdxLt : idx.toNat < 65536 := idx.toNat_lt
  refine ⟨trivial, fun sz hSz => ⟨trivial, fun _ hCk1 => ?_⟩⟩
  simp only [Query.size, Except.ok.injEq] at hSz
  subst hSz
  simp only [Query.check] at hCk1
  split at hCk1
  · rename_i hGe4
    have hSz4 : 4 ≤ (UInt64.ofNat (x.acct i).data.size).toNat := by
      simpa [UInt64.le_iff_toNat_le] using hGe4
    have h0 : (0 : UInt64).toNat = 0 := rfl
    refine ⟨fits_of_le_size (by omega), fun numIx _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ hCk2 => ?_⟩⟩⟩
    simp only [Query.check] at hCk2
    split at hCk2
    · rename_i hTabLe
      have hTabNat := tabOff_toNat idx
      have hTabAdd : (2 + idx.toUInt64 * 2 + 2 : UInt64).toNat = 2 + 2 * idx.toNat + 2 := by
        rw [UInt64.toNat_add, hTabNat, show (2 : UInt64).toNat = 2 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      have hTabSz : 2 + 2 * idx.toNat + 2 ≤ (UInt64.ofNat (x.acct i).data.size).toNat := by
        have h' := UInt64.le_iff_toNat_le.mp (decide_eq_true_eq.mp hTabLe)
        rwa [hTabAdd] at h'
      refine ⟨fits_of_le_size (by
          rw [hTabNat]
          omega), fun off16 _ => ⟨trivial, fun _ hCk3 => ?_⟩⟩
      simp only [Query.check] at hCk3
      split at hCk3
      · rename_i hOffLe
        have hOffLt : off16.toNat < 65536 := off16.toNat_lt
        have hOffAdd : (off16.toUInt64 + 2 : UInt64).toNat = off16.toNat + 2 := by
          rw [UInt64.toNat_add, UInt16.toNat_toUInt64, show (2 : UInt64).toNat = 2 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        have hOffSz : off16.toNat + 2 ≤ (UInt64.ofNat (x.acct i).data.size).toNat := by
          have h' := UInt64.le_iff_toNat_le.mp (decide_eq_true_eq.mp hOffLe)
          rwa [hOffAdd] at h'
        refine ⟨fits_of_le_size (by
            rw [UInt16.toNat_toUInt64]
            omega), fun numAccs _ =>
          ⟨trivial, fun _ hCk4 => ?_⟩⟩
        simp only [Query.check] at hCk4
        split at hCk4
        · rename_i hProgLe
          have hNA : numAccs.toNat < 65536 := numAccs.toNat_lt
          have hPN := progOff_toNat off16 numAccs
          have hP34 : ((off16.toUInt64 + 2 + numAccs.toUInt64 * 33) + 34 : UInt64).toNat =
              off16.toNat + 2 + numAccs.toNat * 33 + 34 := by
            rw [UInt64.toNat_add, hPN, show (34 : UInt64).toNat = 34 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          have hP32 : ((off16.toUInt64 + 2 + numAccs.toUInt64 * 33) + 32 : UInt64).toNat =
              off16.toNat + 2 + numAccs.toNat * 33 + 32 := by
            rw [UInt64.toNat_add, hPN, show (32 : UInt64).toNat = 32 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          have hPSz : off16.toNat + 2 + numAccs.toNat * 33 + 34 ≤
              (UInt64.ofNat (x.acct i).data.size).toNat := by
            have h' := UInt64.le_iff_toNat_le.mp (decide_eq_true_eq.mp hProgLe)
            rwa [hP34] at h'
          refine ⟨fits_of_le_size (by
              rw [hPN]
              omega), fun _ _ =>
            ⟨fits_of_le_size (by
                rw [hP32]
                omega), fun _ _ =>
              ⟨trivial, fun _ _ => trivial⟩⟩⟩
        · cases hCk4
      · cases hCk3
    · cases hCk2
  · cases hCk1

/-- Exact pure semantics of `queryIxSysvarEntry`: succeeds iff `IxSysvarEntryFits` holds, returning
    the exact `decodeIxSysvarEntry (x.acct i).data idx.toNat`. -/
theorem queryIxSysvarEntry_eval_ok_iff (i : ι) (idx : UInt16) (err : UInt64)
    (x : Query.Inputs ι) (e : IxSysvarEntry) :
    (queryIxSysvarEntry (l := l) i idx err).eval x = .ok e ↔
      IxSysvarEntryFits (x.acct i).data idx ∧
        e = decodeIxSysvarEntry (x.acct i).data idx.toNat := by
  have hIdxLt : idx.toNat < 65536 := idx.toNat_lt
  have hTabNat := tabOff_toNat idx
  have hTabAdd : (2 + idx.toUInt64 * 2 + 2 : UInt64).toNat = 2 + 2 * idx.toNat + 2 := by
    rw [UInt64.toNat_add, hTabNat, show (2 : UInt64).toNat = 2 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  unfold queryIxSysvarEntry IxSysvarEntryFits decodeIxSysvarEntry ixSysvarEntryOffset
    ixSysvarNumInstructions
  simp only [Query.query_bind, Query.size, Query.check, queryU16_eval, pubkeyField,
    Pure.pure, Query.pure, Except.ok.injEq]
  have hCkEq : ∀ (b : Bool) (u : Unit), (if b = true then Except.ok () else Except.error err) = .ok u ↔
      b = true := by
    intro b u
    cases u
    cases b
    · simp
    · simp
  constructor
  · rintro ⟨_, rfl, _, h1, _, rfl, _, h2, _, h3, _, rfl, _, h4, _, rfl, _, h5, _, rfl, _, rfl, _, h6, hE⟩
    rw [hCkEq] at h1 h2 h3 h4 h5 h6
    have hSz4 : 4 ≤ (UInt64.ofNat (x.acct i).data.size).toNat := by
      simpa [UInt64.le_iff_toNat_le] using h1
    have hLtIx : idx.toNat < (byteArrayReadU16 (x.acct i).data 0).toNat := by
      simpa [UInt16.lt_iff_toNat_lt] using h2
    have hTabSz : 2 + 2 * idx.toNat + 2 ≤ (UInt64.ofNat (x.acct i).data.size).toNat := by
      have h' := UInt64.le_iff_toNat_le.mp (decide_eq_true_eq.mp h3)
      rwa [hTabAdd] at h'
    rw [hTabNat] at h4 h5 h6 hE
    let off16 := byteArrayReadU16 (x.acct i).data (2 + 2 * idx.toNat)
    have hOffLt : off16.toNat < 65536 := off16.toNat_lt
    have hOffAdd : (off16.toUInt64 + 2 : UInt64).toNat = off16.toNat + 2 := by
      rw [UInt64.toNat_add, UInt16.toNat_toUInt64, show (2 : UInt64).toNat = 2 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have hOffSz : off16.toNat + 2 ≤ (UInt64.ofNat (x.acct i).data.size).toNat := by
      have h' := UInt64.le_iff_toNat_le.mp (decide_eq_true_eq.mp h4)
      rwa [hOffAdd] at h'
    rw [UInt16.toNat_toUInt64] at h5 h6 hE
    let numAccs := byteArrayReadU16 (x.acct i).data off16.toNat
    have hNALt : numAccs.toNat < 65536 := numAccs.toNat_lt
    have hPN := progOff_toNat off16 numAccs
    have hP34 : ((off16.toUInt64 + 2 + numAccs.toUInt64 * 33) + 34 : UInt64).toNat =
        off16.toNat + 2 + numAccs.toNat * 33 + 34 := by
      rw [UInt64.toNat_add, hPN, show (34 : UInt64).toNat = 34 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have hP32 : ((off16.toUInt64 + 2 + numAccs.toUInt64 * 33) + 32 : UInt64).toNat =
        off16.toNat + 2 + numAccs.toNat * 33 + 32 := by
      rw [UInt64.toNat_add, hPN, show (32 : UInt64).toNat = 32 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have hPSz : off16.toNat + 2 + numAccs.toNat * 33 + 34 ≤
        (UInt64.ofNat (x.acct i).data.size).toNat := by
      have h' := UInt64.le_iff_toNat_le.mp (decide_eq_true_eq.mp h5)
      rwa [hP34] at h'
    let dLen := byteArrayReadU16 (x.acct i).data ((off16.toUInt64 + 2 + numAccs.toUInt64 * 33) + 32).toNat
    have hDLt : dLen.toNat < 65536 := dLen.toNat_lt
    have hDSz : off16.toNat + 2 + numAccs.toNat * 33 + 34 + dLen.toNat ≤
        (UInt64.ofNat (x.acct i).data.size).toNat := by
      have hAdd : ((off16.toUInt64 + 2 + numAccs.toUInt64 * 33) + 34 + dLen.toUInt64 : UInt64).toNat =
          off16.toNat + 2 + numAccs.toNat * 33 + 34 + dLen.toNat := by
        rw [UInt64.toNat_add, hP34, UInt16.toNat_toUInt64, Nat.mod_eq_of_lt (by omega)]
      have h' := UInt64.le_iff_toNat_le.mp (decide_eq_true_eq.mp h6)
      rwa [hAdd] at h'
    have hDLenEq : dLen = byteArrayReadU16 (x.acct i).data (off16.toNat + 2 + numAccs.toNat * 33 + 32) := by
      simp only [dLen, hP32]
    refine ⟨⟨hSz4, hLtIx, hTabSz, hOffSz, hPSz, by rwa [← hDLenEq]⟩, ?_⟩
    simpa [UInt16.toNat_toUInt64] using hE.symm
  · rintro ⟨⟨hSz4, hLtIx, hTabSz, hOffSz, hPSz, hDSz⟩, rfl⟩
    let off16 := byteArrayReadU16 (x.acct i).data (2 + 2 * idx.toNat)
    have hOffLt : off16.toNat < 65536 := off16.toNat_lt
    have hOffAdd : (off16.toUInt64 + 2 : UInt64).toNat = off16.toNat + 2 := by
      rw [UInt64.toNat_add, UInt16.toNat_toUInt64, show (2 : UInt64).toNat = 2 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    let numAccs := byteArrayReadU16 (x.acct i).data off16.toNat
    have hNALt : numAccs.toNat < 65536 := numAccs.toNat_lt
    have hPN := progOff_toNat off16 numAccs
    have hP34 : ((off16.toUInt64 + 2 + numAccs.toUInt64 * 33) + 34 : UInt64).toNat =
        off16.toNat + 2 + numAccs.toNat * 33 + 34 := by
      rw [UInt64.toNat_add, hPN, show (34 : UInt64).toNat = 34 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have hP32 : ((off16.toUInt64 + 2 + numAccs.toUInt64 * 33) + 32 : UInt64).toNat =
        off16.toNat + 2 + numAccs.toNat * 33 + 32 := by
      rw [UInt64.toNat_add, hPN, show (32 : UInt64).toNat = 32 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    let dLen := byteArrayReadU16 (x.acct i).data (off16.toNat + 2 + numAccs.toNat * 33 + 32)
    have hDLt : dLen.toNat < 65536 := dLen.toNat_lt
    have hDAdd : ((off16.toUInt64 + 2 + numAccs.toUInt64 * 33) + 34 + dLen.toUInt64 : UInt64).toNat =
        off16.toNat + 2 + numAccs.toNat * 33 + 34 + dLen.toNat := by
      rw [UInt64.toNat_add, hP34, UInt16.toNat_toUInt64, Nat.mod_eq_of_lt (by omega)]
    refine ⟨_, rfl, (), (hCkEq _ ()).mpr (by simpa [UInt64.le_iff_toNat_le] using hSz4),
      _, rfl, (), (hCkEq _ ()).mpr (by simpa [UInt16.lt_iff_toNat_lt] using hLtIx),
      (), (hCkEq _ ()).mpr (by
        rw [decide_eq_true_eq, UInt64.le_iff_toNat_le, hTabAdd]
        exact hTabSz),
      off16, by simp [off16, hTabNat],
      (), (hCkEq _ ()).mpr (by
        rw [decide_eq_true_eq, UInt64.le_iff_toNat_le, hOffAdd]
        exact hOffSz),
      numAccs, by simp [numAccs],
      (), (hCkEq _ ()).mpr (by
        rw [decide_eq_true_eq, UInt64.le_iff_toNat_le, hP34]
        exact hPSz),
      _, rfl, dLen, by simp [dLen, hP32],
      (), (hCkEq _ ()).mpr (by
        rw [decide_eq_true_eq, UInt64.le_iff_toNat_le, hDAdd]
        exact hDSz),
      ?_⟩
    simp [off16, numAccs, dLen, hP32, UInt16.toNat_toUInt64]

/-- Read the currently executing top-level instruction entry `(currentIndex, entry)` from
    Instructions sysvar account slot `i`. -/
@[inline] def queryIxSysvarCurrentEntry (i : ι)
    (err : UInt64 := Err.invalidAccountData) : Query ι l (UInt16 × IxSysvarEntry) := do
  let cur ← queryIxSysvarCurrentIndex i err
  let entry ← queryIxSysvarEntry i cur err
  Pure.pure (cur, entry)

theorem queryIxSysvarCurrentEntry_bounded (i : ι) (err : UInt64) (x : Query.Inputs ι) :
    (queryIxSysvarCurrentEntry (l := l) i err).bounded x :=
  ⟨queryIxSysvarCurrentIndex_bounded i err x, fun cur _ =>
    ⟨queryIxSysvarEntry_bounded i cur err x, fun _ _ => trivial⟩⟩

/-- Keep the entry-relative check specific to the reader. The absolute range in
    the sysvar account and the error path are shared across field widths.
    Expand before lowering so the byte and word guards keep their evaluation order. -/
@[macro_inline] def queryIxSysvarDataRead {α : Type} (i : ι) (off w : UInt64)
    (inEntry : Bool) (err : UInt64) (read : Query ι l α) : Query ι l α := do
  let sz ← Query.size i
  Query.check (inEntry && off + w <= sz && off < off + w) err
  read

theorem queryIxSysvarDataRead_bounded {α : Type} (i : ι) (off w : UInt64)
    (inEntry : Bool) (err : UInt64) (read : Query ι l α) (x : Query.Inputs ι)
    (hb : Fits x i off w.toNat → read.bounded x) :
    (queryIxSysvarDataRead i off w inEntry err read).bounded x := by
  refine ⟨trivial, fun sz hSz => ⟨trivial, fun _ hCk => ?_⟩⟩
  simp only [Query.size, Except.ok.injEq] at hSz
  subst hSz
  simp only [Query.check] at hCk
  split at hCk
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    apply hb
    apply fits_of_le_size
    apply (IxWindow.fits_iff off w _).mp
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp h.2)), h.1.2⟩
  · cases hCk

theorem queryIxSysvarDataRead_eval {α : Type} (i : ι) (off w : UInt64)
    (inEntry : Bool) (err : UInt64) (read : Query ι l α) (x : Query.Inputs ι) :
    (queryIxSysvarDataRead i off w inEntry err read).eval x =
      if inEntry && off + w <= UInt64.ofNat (x.acct i).data.size && off < off + w then
        read.eval x
      else .error err := by
  simp only [queryIxSysvarDataRead, Bind.bind, Query.bind, Query.size, Query.check, Except.bind]
  cases (inEntry && off + w <= UInt64.ofNat (x.acct i).data.size && off < off + w) <;> rfl

/-- Read a byte at relative offset `relOff` inside a previously decoded `IxSysvarEntry`'s
    instruction data (bounds-checked against `entry.dataLen` and account size). -/
@[inline] def queryIxSysvarDataByte (i : ι) (e : IxSysvarEntry) (relOff : UInt64)
    (err : UInt64 := Err.invalidInstructionData) : Query ι l UInt8 :=
  queryIxSysvarDataRead i (e.dataOff + relOff) 1
    (relOff < e.dataLen.toUInt64 && e.dataOff <= e.dataOff + relOff) err
    (Query.byte i (e.dataOff + relOff))

theorem queryIxSysvarDataByte_bounded (i : ι) (e : IxSysvarEntry) (relOff err : UInt64)
    (x : Query.Inputs ι) :
    (queryIxSysvarDataByte (l := l) i e relOff err).bounded x :=
  queryIxSysvarDataRead_bounded i (e.dataOff + relOff) 1
    (relOff < e.dataLen.toUInt64 && e.dataOff <= e.dataOff + relOff) err
    (Query.byte i (e.dataOff + relOff)) x (fun h => h)

/-- Read a `UInt64` word at relative offset `relOff` inside a decoded `IxSysvarEntry`'s
    instruction data (bounds-checked against `entry.dataLen` and account size). -/
@[inline] def queryIxSysvarDataWord (i : ι) (e : IxSysvarEntry) (relOff : UInt64)
    (err : UInt64 := Err.invalidInstructionData) : Query ι l UInt64 :=
  queryIxSysvarDataRead i (e.dataOff + relOff) 8
    (relOff + 8 <= e.dataLen.toUInt64 && relOff <= relOff + 8 &&
      e.dataOff <= e.dataOff + relOff) err
    (Query.word i (e.dataOff + relOff))

theorem queryIxSysvarDataWord_bounded (i : ι) (e : IxSysvarEntry) (relOff err : UInt64)
    (x : Query.Inputs ι) :
    (queryIxSysvarDataWord (l := l) i e relOff err).bounded x :=
  queryIxSysvarDataRead_bounded i (e.dataOff + relOff) 8
    (relOff + 8 <= e.dataLen.toUInt64 && relOff <= relOff + 8 &&
      e.dataOff <= e.dataOff + relOff) err
    (Query.word i (e.dataOff + relOff)) x (fun h => h)

/-- Read the key of account `j` of a previously decoded `IxSysvarEntry`. Refuses with `err` if the entry has no account
    `j` or the key is not inside the sysvar account. -/
@[inline] def queryIxSysvarAccountKey (i : ι) (e : IxSysvarEntry) (j : UInt16)
    (err : UInt64 := Err.invalidInstructionData) : Query ι l Pubkey := do
  let sz ← Query.size i
  Query.check (j < e.numAccounts && e.entryOff <= sz && 35 + j.toUInt64 * 33 <= sz - e.entryOff) err
  pubkeyField i (e.entryOff + 3 + j.toUInt64 * 33)

/-- The guard of `queryIxSysvarAccountKey` in `Nat`, and where the key then starts. -/
private theorem accountKey_guard (e : IxSysvarEntry) (j : UInt16) (sz : UInt64) :
    (j < e.numAccounts && e.entryOff <= sz && 35 + j.toUInt64 * 33 <= sz - e.entryOff) = true ↔
      j.toNat < e.numAccounts.toNat ∧ e.entryOff.toNat + 35 + 33 * j.toNat ≤ sz.toNat := by
  have small : j.toNat < 65536 := j.toNat_lt
  have need : (35 + j.toUInt64 * 33 : UInt64).toNat = 35 + 33 * j.toNat := by
    have times : (j.toUInt64 * 33).toNat = j.toNat * 33 := by
      rw [UInt64.toNat_mul, UInt16.toNat_toUInt64, show (33 : UInt64).toNat = 33 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    rw [UInt64.toNat_add, times, show (35 : UInt64).toNat = 35 from rfl, Nat.mod_eq_of_lt (by omega)]
    omega
  simp only [Bool.and_eq_true, decide_eq_true_eq, UInt16.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, and_assoc]
  refine and_congr_right fun _ => ?_
  rw [need]
  constructor
  · rintro ⟨inside, fits⟩
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr inside)] at fits
    omega
  · intro fits
    have inside : e.entryOff.toNat ≤ sz.toNat := by omega
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr inside)]
    omega

private theorem accountKey_at (e : IxSysvarEntry) (j : UInt16) (sz : UInt64)
    (fits : e.entryOff.toNat + 35 + 33 * j.toNat ≤ sz.toNat) :
    (e.entryOff + 3 + j.toUInt64 * 33 : UInt64).toNat = e.entryOff.toNat + 3 + 33 * j.toNat := by
  have small : j.toNat < 65536 := j.toNat_lt
  have bound := sz.toNat_lt
  have times : (j.toUInt64 * 33).toNat = j.toNat * 33 := by
    rw [UInt64.toNat_mul, UInt16.toNat_toUInt64, show (33 : UInt64).toNat = 33 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have three : (e.entryOff + 3).toNat = e.entryOff.toNat + 3 := by
    rw [UInt64.toNat_add, show (3 : UInt64).toNat = 3 from rfl, Nat.mod_eq_of_lt (by omega)]
  rw [UInt64.toNat_add, three, times, Nat.mod_eq_of_lt (by omega)]
  omega

theorem queryIxSysvarAccountKey_bounded (i : ι) (e : IxSysvarEntry) (j : UInt16) (err : UInt64)
    (x : Query.Inputs ι) : (queryIxSysvarAccountKey (l := l) i e j err).bounded x := by
  refine ⟨trivial, fun sz hSz => ⟨trivial, fun _ hCk => ?_⟩⟩
  simp only [Query.size, Except.ok.injEq] at hSz
  subst hSz
  simp only [Query.check] at hCk
  split at hCk
  · rename_i guard
    obtain ⟨_, fits⟩ := (accountKey_guard e j _).mp guard
    exact fits_of_le_size (by
      rw [accountKey_at e j _ fits]
      omega)
  · cases hCk

/-- Succeeds iff the entry has account `j` and its key is inside the sysvar account, with that key. -/
theorem queryIxSysvarAccountKey_eval_ok_iff (i : ι) (e : IxSysvarEntry) (j : UInt16) (err : UInt64)
    (x : Query.Inputs ι) (k : Pubkey) :
    (queryIxSysvarAccountKey (l := l) i e j err).eval x = .ok k ↔
      j.toNat < e.numAccounts.toNat ∧
        e.entryOff.toNat + 35 + 33 * j.toNat ≤ (UInt64.ofNat (x.acct i).data.size).toNat ∧
        k = decodeIxSysvarAccountKey (x.acct i).data e j.toNat := by
  have guard := accountKey_guard e j (UInt64.ofNat (x.acct i).data.size)
  unfold queryIxSysvarAccountKey decodeIxSysvarAccountKey
  simp only [Query.query_bind, Query.size, Query.check, pubkeyField, Except.ok.injEq]
  constructor
  · rintro ⟨_, rfl, _, checked, read⟩
    split at checked
    · rename_i held
      obtain ⟨has, fits⟩ := guard.mp held
      rw [accountKey_at e j _ fits] at read
      exact ⟨has, fits, read.symm⟩
    · cases checked
  · rintro ⟨has, fits, rfl⟩
    refine ⟨_, rfl, (), by rw [ite_eq_left (guard.mpr ⟨has, fits⟩)], ?_⟩
    rw [accountKey_at e j _ fits]

/-- On an entry that fits, every account index below the account count reads. -/
theorem queryIxSysvarAccountKey_of_fits (i : ι) (idx j : UInt16) (err : UInt64) (x : Query.Inputs ι)
    (entry : IxSysvarEntryFits (x.acct i).data idx)
    (has : j.toNat < (decodeIxSysvarEntry (x.acct i).data idx.toNat).numAccounts.toNat) :
    (queryIxSysvarAccountKey (l := l) i (decodeIxSysvarEntry (x.acct i).data idx.toNat) j err).eval x =
      .ok (decodeIxSysvarAccountKey (x.acct i).data (decodeIxSysvarEntry (x.acct i).data idx.toNat) j.toNat) := by
  refine (queryIxSysvarAccountKey_eval_ok_iff i _ j err x _).mpr ⟨has, ?_, rfl⟩
  obtain ⟨_, _, _, _, program, _⟩ := entry
  have off : (decodeIxSysvarEntry (x.acct i).data idx.toNat).entryOff.toNat =
      (ixSysvarEntryOffset (x.acct i).data idx.toNat).toNat := UInt16.toNat_toUInt64 _
  change j.toNat < (byteArrayReadU16 (x.acct i).data
    (ixSysvarEntryOffset (x.acct i).data idx.toNat).toUInt64.toNat).toNat at has
  rw [UInt16.toNat_toUInt64] at has
  rw [off]
  omega

end QueryIxSysvar

/-! ### 5. Direct `AccountView` (`SolanaM`) Readers & `SvmState` ↔ `ByteArray` Spec Lemmas -/

/-- Direct `AccountView` `u16` reader (two `loadU8`s, 0 heap). -/
@[inline] def readViewU16 (acc : AccountView) (off : UInt64) : SolanaM UInt16 := do
  let base := AccountView.dataPtr acc
  let b0 ← loadU8 base off
  let b1 ← loadU8 base (off + 1)
  Pure.pure (b0.toUInt16 ||| (b1.toUInt16 <<< 8))

theorem readViewU16_eq_decode {s : SvmState} {acc : AccountView} {ba : ByteArray}
    (hm : ViewDataMatches s acc ba) {off : UInt64}
    (hFit : off.toNat + 2 ≤ (UInt64.ofNat ba.size).toNat) :
    readViewU16 acc off s = .ok (byteArrayReadU16 ba off.toNat) s := by
  have hLim : (UInt64.ofNat ba.size).toNat < 2 ^ 64 := (UInt64.ofNat ba.size).toNat_lt
  have hA1 : (off + 1).toNat = off.toNat + 1 := u64_add_1_toNat (by omega)
  have h0 : loadU8 (AccountView.dataPtr acc) off s = .ok (byteArrayRead ba off.toNat) s := by
    simp only [loadU8, rawLoadU8]
    exact congrArg (fun v => SvmStep.ok v s) (rb_u8_of_mem hm.byteEq (by omega)).symm
  have h1 : loadU8 (AccountView.dataPtr acc) (off + 1) s = .ok (byteArrayRead ba (off.toNat + 1)) s := by
    simp only [loadU8, rawLoadU8]
    have hb := rb_u8_of_mem hm.byteEq (off := off + 1) (by
      rw [hA1]
      omega)
    rw [hA1] at hb
    exact congrArg (fun v => SvmStep.ok v s) hb.symm
  unfold readViewU16 byteArrayReadU16
  simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, h0, h1]

/-- Direct `AccountView` reader for `num_instructions` (at offset 0). -/
@[inline] def readIxSysvarNumInstructionsView (acc : AccountView) : SolanaM UInt16 :=
  readViewU16 acc 0

theorem readIxSysvarNumInstructionsView_eq_decode {s : SvmState} {acc : AccountView}
    {ba : ByteArray} (hm : ViewDataMatches s acc ba)
    (hFit : 2 ≤ (UInt64.ofNat ba.size).toNat) :
    readIxSysvarNumInstructionsView acc s = .ok (ixSysvarNumInstructions ba) s :=
  readViewU16_eq_decode hm (by simpa using hFit)

/-- Direct `AccountView` reader for `ixSysvarEntryOffset` at index `idx`. -/
@[inline] def readIxSysvarEntryOffsetView (acc : AccountView) (idx : UInt16) : SolanaM UInt16 :=
  readViewU16 acc (2 + idx.toUInt64 * 2)

theorem readIxSysvarEntryOffsetView_eq_decode {s : SvmState} {acc : AccountView}
    {ba : ByteArray} (hm : ViewDataMatches s acc ba) (idx : UInt16)
    (hFit : 2 + 2 * idx.toNat + 2 ≤ (UInt64.ofNat ba.size).toNat) :
    readIxSysvarEntryOffsetView acc idx s = .ok (ixSysvarEntryOffset ba idx.toNat) s := by
  have hTab := tabOff_toNat idx
  unfold readIxSysvarEntryOffsetView ixSysvarEntryOffset
  have h := readViewU16_eq_decode hm (off := 2 + idx.toUInt64 * 2) (by
    rw [hTab]
    exact hFit)
  rwa [hTab] at h

end LeanSVM.Verify.DslIxSysvar

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslIxSysvar."
