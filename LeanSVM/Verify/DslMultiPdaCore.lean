import LeanSVM.Verify.CryptoPda
import LeanSVM.Verify.Query
import LeanSVM.Verify.TxForward

/-!
# LeanSVM.Verify.DslMultiPdaCore

Core multi-seed PDA specification, 0-heap stack seed-table writer (`writeSeedEntries`), and
`PdaSpecN.signerGroup` (`lean-svm#137`, `#128 #19` gap).
-/

set_option autoImplicit false

namespace LeanSVM.Verify.DslMultiPda

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query
open LeanSVM.Verify.TxForward TxCommitFrame

/-! ### 1. Multi-Seed Specification (`SeedSrc`, `PdaSpecN`) -/

/-- Metadata preserved across pure stack operations and PDA syscalls. -/
def SameMeta (s s' : SvmState) : Prop :=
  s'.slot = s.slot ∧ s'.unixTimestamp = s.unixTimestamp ∧ s'.epoch = s.epoch ∧
  s'.cpiTrace = s.cpiTrace ∧ s'.callerProgramId = s.callerProgramId ∧ s'.cpiHandler = s.cpiHandler
theorem SameMeta.trans {a b c : SvmState} (h1 : SameMeta a b) (h2 : SameMeta b c) : SameMeta a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
    h2.2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.2.1.trans h1.2.2.2.2.1, h2.2.2.2.2.2.trans h1.2.2.2.2.2⟩
/-- Heterogeneous seed source for a multi-seed PDA derivation or CPI signer group. -/
inductive SeedSrc (ι : Type) where
  | key (i : ι) | field (i : ι) (off len : UInt64) | ix (off len : UInt64) | const (bytes : List UInt8)
/-- Multi-seed declarative PDA spec: 4B LE `tag`, `seeds` (≤ 14), `bump`, target program `prog`. -/
structure PdaSpecN (ι : Type) where
  tag   : UInt32
  seeds : List (SeedSrc ι)
  bump  : SeedSrc ι
  prog  : Query.Key ι := .program
/-- Pure slice of `len` bytes starting at `off` in `ba`. -/
def byteArraySlice (ba : ByteArray) (off len : Nat) : List UInt8 :=
  (List.range len).map fun j => byteArrayRead ba (off + j)
theorem byteArraySlice_length (ba : ByteArray) (off len : Nat) :
    (byteArraySlice ba off len).length = len := by simp [byteArraySlice]
namespace SeedSrc
variable {ι : Type}
/-- Pure byte sequence represented by a `SeedSrc` under transaction inputs `x`. -/
def bytes (x : Query.Inputs ι) : SeedSrc ι → List UInt8
  | .key i => pubkeyToBytes (x.key i)
  | .field i off len => byteArraySlice (x.acct i).data off.toNat len.toNat
  | .ix off len => byteArraySlice x.ix off.toNat len.toNat
  | .const bs => bs
/-- Byte length of a `SeedSrc` (≤ 32 when well-formed). -/
def byteLen : SeedSrc ι → Nat
  | .key _ => 32 | .field _ _ len => len.toNat | .ix _ len => len.toNat | .const bs => bs.length
/-- Inline stack scratch bytes consumed by a `SeedSrc` (nonzero only for `.const`). -/
def constSize : SeedSrc ι → Nat | .const bs => bs.length | _ => 0
theorem bytes_length (x : Query.Inputs ι) (src : SeedSrc ι) :
    (src.bytes x).length = src.byteLen := by
  cases src with
  | key i => simp [bytes, byteLen, pubkeyToBytes, u64ToLeBytes]
  | field i off len => simp [bytes, byteLen, byteArraySlice_length]
  | ix off len => simp [bytes, byteLen, byteArraySlice_length]
  | const bs => simp [bytes, byteLen]
/-- Well-formedness of a single `SeedSrc` with respect to transaction inputs `x` and `MAX_PDA_SEED_LEN`. -/
def Fits (x : Query.Inputs ι) : SeedSrc ι → Prop
  | .key _ => True
  | .field i off len => len.toNat ≤ 32 ∧ Query.Fits x i off len.toNat
  | .ix off len => len.toNat ≤ 32 ∧ off.toNat + len.toNat ≤ x.ix.size ∧ off.toNat + len.toNat < 2 ^ 64
  | .const bs => bs.length ≤ 32
/-- Pointer separation: external seed buffers lie strictly above stack pointer `sp` and do not wrap. -/
def PtrAbove (cur : Query.Cursor ι) (sp : UInt64) : SeedSrc ι → Prop
  | .key i => sp.toNat ≤ (AccountView.keyPtr (cur.slot i)).toNat ∧
      (AccountView.keyPtr (cur.slot i)).toNat + 32 ≤ 2 ^ 64
  | .field i off len => sp.toNat ≤ (AccountView.dataPtr (cur.slot i) + off).toNat ∧
      (AccountView.dataPtr (cur.slot i) + off).toNat + len.toNat ≤ 2 ^ 64
  | .ix off len => sp.toNat ≤ (cur.ix.ptr + off).toNat ∧
      (cur.ix.ptr + off).toNat + len.toNat ≤ 2 ^ 64
  | .const _ => True
end SeedSrc
/-- Total inline const scratch bytes for a list of `SeedSrc`. -/
def constBytesTotal {ι : Type} : List (SeedSrc ι) → Nat
  | [] => 0
  | s :: rest => s.constSize + constBytesTotal rest
namespace PdaSpecN
variable {ι : Type}
/-- Full seed-source list `[tag_le4] ++ seeds ++ [bump]` for `createProgramAddress` / `signerGroup`. -/
def allSeeds (s : PdaSpecN ι) : List (SeedSrc ι) := .const (u32ToLeBytes s.tag) :: (s.seeds ++ [s.bump])
/-- Prefix seed-source list `[tag_le4] ++ seeds` (without bump) for `tryFindProgramAddress`. -/
def prefixSeeds (s : PdaSpecN ι) : List (SeedSrc ι) := .const (u32ToLeBytes s.tag) :: s.seeds
/-- Pure concatenated seed bytes including `tag`, `seeds`, and `bump`. -/
def seedBytes (s : PdaSpecN ι) (x : Query.Inputs ι) : List UInt8 := (s.allSeeds).flatMap (SeedSrc.bytes x)
/-- Pure concatenated prefix seed bytes (`tag` + `seeds`, excluding `bump`). -/
def prefixSeedBytes (s : PdaSpecN ι) (x : Query.Inputs ι) : List UInt8 := (s.prefixSeeds).flatMap (SeedSrc.bytes x)
/-- Target program pubkey for PDA derivation. -/
def progKey (s : PdaSpecN ι) (x : Query.Inputs ι) : Pubkey := s.prog.get x
/-- Pure `createProgramAddress` match predicate (SHA-256 digest equals `expected` AND is off-curve). -/
def matchesPda (s : PdaSpecN ι) (x : Query.Inputs ι) (expected : Pubkey) : Bool :=
  let digest := Sha256.hash (s.seedBytes x ++ pubkeyToBytes (s.progKey x) ++ pdaMarkerBytes)
  (digest == pubkeyToBytes expected) && Ed25519.isOffCurveBytes digest
/-- Pure evaluation of `requirePda s acct err`. -/
def requirePdaEval (s : PdaSpecN ι) (acct : ι) (err : UInt64) (x : Query.Inputs ι) : Except UInt64 Unit :=
  if s.matchesPda x (x.key acct) then .ok () else .error err
/-- Pure decoder from `tryFindPda` output to `Except UInt64 (Pubkey × UInt8)`. -/
def decodeFindPdaResult (err : UInt64) : Option (List UInt8 × UInt8) → Except UInt64 (Pubkey × UInt8)
  | some (digest, bump) => .ok (bytesToPubkey digest, bump)
  | none => .error err
/-- Pure evaluation of `findPda s err` matching Agave `sol_try_find_program_address` (bump 255..1). -/
def findPdaEval (s : PdaSpecN ι) (err : UInt64) (x : Query.Inputs ι) : Except UInt64 (Pubkey × UInt8) :=
  decodeFindPdaResult err (tryFindPda (s.prefixSeedBytes x) (pubkeyToBytes (s.progKey x)))

/-- Pure `iff` characterization of `requirePdaEval` in terms of `CryptoPda.createProgramAddress`
    and `ConcreteIsOffCurvePda`. -/
theorem requirePda_eval_ok_iff (s : PdaSpecN ι) (acct : ι) (err : UInt64) (x : Query.Inputs ι) :
    s.requirePdaEval acct err x = .ok () ↔
      x.key acct = createProgramAddress (s.seedBytes x) (s.progKey x) ∧
      ConcreteIsOffCurvePda (x.key acct) := by
  unfold requirePdaEval matchesPda
  have hDigestEq : Sha256.hash (s.seedBytes x ++ pubkeyToBytes (s.progKey x) ++ pdaMarkerBytes) =
      createProgramAddressBytes (s.seedBytes x) (s.progKey x) := by
    unfold createProgramAddressBytes
    rw [sha256_eq_leanSvm_hash]
  rw [hDigestEq]
  constructor
  · intro h
    split at h
    · next hCond =>
      have hAnd := (Bool.and_eq_true _ _).mp hCond
      have hEqBytes : createProgramAddressBytes (s.seedBytes x) (s.progKey x) =
          pubkeyToBytes (x.key acct) := beq_iff_eq.mp hAnd.1
      have hOff : Ed25519.isOffCurveBytes (pubkeyToBytes (x.key acct)) = true := hEqBytes ▸ hAnd.2
      refine ⟨?_, (concreteIsOffCurvePda_iff_isOffCurveBytes _).mpr hOff⟩
      unfold createProgramAddress
      rw [hEqBytes, bytesToPubkey_pubkeyToBytes]
    · cases h
  · rintro ⟨hKey, hOff⟩
    have hEqBytes : createProgramAddressBytes (s.seedBytes x) (s.progKey x) =
        pubkeyToBytes (x.key acct) := by
      rw [hKey, createProgramAddress, pubkeyToBytes_bytesToPubkey _ (createProgramAddressBytes_length _ _)]
    have hOffB : Ed25519.isOffCurveBytes (pubkeyToBytes (x.key acct)) = true :=
      (concreteIsOffCurvePda_iff_isOffCurveBytes _).mp hOff
    simp [hEqBytes, hOffB]

/-- Pure `iff` characterization of `findPdaEval`. -/
theorem findPda_eval_ok_iff (s : PdaSpecN ι) (err : UInt64) (x : Query.Inputs ι)
    (pk : Pubkey) (bump : UInt8) :
    s.findPdaEval err x = .ok (pk, bump) ↔
      tryFindPda (s.prefixSeedBytes x) (pubkeyToBytes (s.progKey x)) =
        some (pubkeyToBytes pk, bump) := by
  have hGen : ∀ (r : Option (List UInt8 × UInt8)),
      (∀ d b, r = some (d, b) → d.length = 32) →
      (decodeFindPdaResult err r = .ok (pk, bump) ↔ r = some (pubkeyToBytes pk, bump)) := by
    intro r hLen
    cases r with
    | none => simp [decodeFindPdaResult]
    | some db =>
      rcases db with ⟨digest, b⟩
      have hd := hLen digest b rfl
      simp only [decodeFindPdaResult, Except.ok.injEq, Prod.mk.injEq, Option.some.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩
        exact ⟨(pubkeyToBytes_bytesToPubkey digest hd).symm, rfl⟩
      · rintro ⟨hDig, rfl⟩
        rw [hDig, bytesToPubkey_pubkeyToBytes]
        exact ⟨rfl, rfl⟩
  exact hGen (tryFindPda (s.prefixSeedBytes x) (pubkeyToBytes (s.progKey x)))
    (fun _ _ h => (tryFindPda_some_spec _ _ h).2.2.2.1)

/-- Every successful `findPdaEval` produces a canonical off-curve `createProgramAddress` with bump `∈ [1, 255]`. -/
theorem findPda_eval_ok_props {s : PdaSpecN ι} {err : UInt64} {x : Query.Inputs ι}
    {pk : Pubkey} {bump : UInt8} (hOk : s.findPdaEval err x = .ok (pk, bump)) :
    1 ≤ bump.toNat ∧ bump.toNat ≤ 255 ∧
    pk = createProgramAddress (s.prefixSeedBytes x ++ [bump]) (s.progKey x) ∧
    ConcreteIsOffCurvePda pk ∧
    (∀ b : Nat, bump.toNat < b → b ≤ 255 →
      Ed25519.isOffCurveBytes (Sha256.hash
        (s.prefixSeedBytes x ++ [UInt8.ofNat b] ++ pubkeyToBytes (s.progKey x) ++ pdaMarkerBytes)) = false) := by
  have hFind := (findPda_eval_ok_iff s err x pk bump).mp hOk
  have hSpec := tryFindPda_some_spec _ _ hFind
  refine ⟨hSpec.1, hSpec.2.1, ?_, (concreteIsOffCurvePda_iff_isOffCurveBytes _).mpr hSpec.2.2.2.2.1,
    hSpec.2.2.2.2.2⟩
  unfold createProgramAddress createProgramAddressBytes
  rw [sha256_eq_leanSvm_hash, ← hSpec.2.2.1, bytesToPubkey_pubkeyToBytes]

end PdaSpecN

/-! ### 2. Shared 0-Heap Stack Seed-Table Writer (`writeSeedEntries`) -/

/-- Fixed stack frame layout (`440B`, 8-byte aligned, 0B heap):
    - `[0, 256)`: up to 16 `(ptr: u64, len: u64)` `SolSignerSeedC` descriptors (`seedsArr`)
    - `[256, 272)`: `SolSignerSeedsC` `{ addr := buf, len := numSeeds }` (`signersArr`)
    - `[272, 304)`: 32-byte PDA output pubkey (`outAddr`)
    - `[304, 312)`: 1-byte output bump (`outBump`) + 7B alignment padding
    - `[312, 440)`: 128-byte inline scratch buffer for `.const` seed bytes (`constBuf`) -/
abbrev MULTI_PDA_FRAME : UInt64 := 440
abbrev MULTI_PDA_SIGNERS_OFF : UInt64 := 256
abbrev MULTI_PDA_OUT_ADDR_OFF : UInt64 := 272
abbrev MULTI_PDA_OUT_BUMP_OFF : UInt64 := 304
abbrev MULTI_PDA_CONST_OFF : UInt64 := 312
abbrev MULTI_PDA_CONST_CAP : Nat := 128

/-- Write a list of inline bytes at `dst` starting at `off`. -/
@[inline] def writeConstBytes (dst : Ptr) : UInt64 → List UInt8 → SolanaM Unit
  | _, [] => Pure.pure ()
  | off, b :: bs => do
    storeU8 dst off b
    writeConstBytes dst (off + 1) bs

/-- Write seed descriptors for `entries` into `buf + idx * 16`, storing any `.const` payloads
    into `buf + 312 + constOff`. Returns the next free offset inside `constBuf`. -/
@[inline] def writeSeedEntries {ι : Type} (buf : Ptr) (cur : Query.Cursor ι) :
    Nat → Nat → List (SeedSrc ι) → SolanaM Nat
  | _, constOff, [] => Pure.pure constOff
  | idx, constOff, src :: rest => do
    let descOff := UInt64.ofNat (idx * 16)
    match src with
    | .key i =>
      storeU64 buf descOff (AccountView.keyPtr (cur.slot i))
      storeU64 buf (descOff + 8) 32
      writeSeedEntries buf cur (idx + 1) constOff rest
    | .field i off len =>
      storeU64 buf descOff (AccountView.dataPtr (cur.slot i) + off)
      storeU64 buf (descOff + 8) len
      writeSeedEntries buf cur (idx + 1) constOff rest
    | .ix off len =>
      storeU64 buf descOff (cur.ix.ptr + off)
      storeU64 buf (descOff + 8) len
      writeSeedEntries buf cur (idx + 1) constOff rest
    | .const bs =>
      let ptr := buf + MULTI_PDA_CONST_OFF + UInt64.ofNat constOff
      writeConstBytes ptr 0 bs
      storeU64 buf descOff ptr
      storeU64 buf (descOff + 8) (UInt64.ofNat bs.length)
      writeSeedEntries buf cur (idx + 1) (constOff + bs.length) rest

/-- Read a 32-byte `Pubkey` from memory at `p`. -/
@[inline] def loadPubkey (p : Ptr) : SolanaM Pubkey := do
  let w0 ← loadU64 p 0
  let w1 ← loadU64 p 8
  let w2 ← loadU64 p 16
  let w3 ← loadU64 p 24
  Pure.pure ⟨w0, w1, w2, w3⟩
/-- Well-formedness and stack-disjointness bundle for `PdaSpecN` on `(x, cur, sp)`. -/
def PdaSpecN.Valid {ι : Type} (s : PdaSpecN ι) (x : Query.Inputs ι) (cur : Query.Cursor ι)
    (sp : UInt64) : Prop :=
  s.seeds.length ≤ 14 ∧ constBytesTotal s.allSeeds ≤ MULTI_PDA_CONST_CAP ∧ s.prog.fits x ∧
  sp.toNat ≤ (s.prog.ptr cur).toNat ∧ (s.prog.ptr cur).toNat + 32 ≤ 2 ^ 64 ∧
  ∀ e ∈ s.allSeeds, e.Fits x ∧ e.PtrAbove cur sp
/-- Stack-only (`0B` heap, `440B` stack) multi-seed `SolSignerSeedsC` builder returning `(signersArr, 1)`. -/
@[inline] def PdaSpecN.signerGroup {ι : Type} (s : PdaSpecN ι) (cur : Query.Cursor ι) :
    SolanaM (Ptr × Ptr) := do
  let buf ← stackAlloc MULTI_PDA_FRAME
  let entries := s.allSeeds
  let signersArr := buf + MULTI_PDA_SIGNERS_OFF
  storeU64 signersArr 0 buf
  storeU64 signersArr 8 (UInt64.ofNat entries.length)
  let _ ← writeSeedEntries buf cur 0 0 entries
  Pure.pure (signersArr, 1)
/-! ### 3. Core Stack-Lowering Soundness (`writeSeedEntries_spec`, `signerGroup_exec`) -/
theorem add_nat_toNat {p : UInt64} {k : Nat} (hNW : p.toNat + k < 2 ^ 64) :
    (p + UInt64.ofNat k).toNat = p.toNat + k := by
  have hk : (UInt64.ofNat k).toNat = k := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  rw [u64_add_toNat_noWrap (by omega), hk]

theorem memReadBytes_congr {m₁ m₂ : UInt64 → UInt8} {p : UInt64} :
    ∀ (n : Nat), (∀ i : Nat, i < n → m₁ (p + UInt64.ofNat i) = m₂ (p + UInt64.ofNat i)) →
      memReadBytes m₁ p n = memReadBytes m₂ p n
  | 0, _ => rfl
  | k + 1, h => by
    simp only [memReadBytes, show m₁ p = m₂ p from by simpa using h 0 (Nat.zero_lt_succ k)]
    congr 1
    refine memReadBytes_congr k fun i hi => ?_
    have hAdd : p + 1 + UInt64.ofNat i = p + UInt64.ofNat (i + 1) := by
      rw [UInt64.add_assoc]
      congr 1
      rw [show (1 : UInt64) = UInt64.ofNat 1 from rfl, ← UInt64.ofNat_add, Nat.add_comm]
    rw [hAdd]
    exact h (i + 1) (Nat.succ_lt_succ hi)

theorem writeU64_mem_out (s : SvmState) (a x v : UInt64)
    (hNoWrap : a.toNat + 8 ≤ 2 ^ 64) (hOut : x.toNat < a.toNat ∨ a.toNat + 8 ≤ x.toNat) :
    (s.writeU64 a v).mem x = s.mem x :=
  mem_writeU64_outside_span s a x v hNoWrap fun hIn => by
    unfold inSpan at hIn
    have : (8 : UInt64).toNat = 8 := rfl
    omega

private theorem writeConstBytes_spec (dst : Ptr) :
    ∀ (bs : List UInt8) (off : UInt64) (s : SvmState),
      dst.toNat + off.toNat + bs.length < 2 ^ 64 →
      ∃ s', writeConstBytes dst off bs s = .ok () s' ∧
        s'.stackSp = s.stackSp ∧ SameMeta s s' ∧
        memReadBytes s'.mem (dst + off) bs.length = bs ∧
        (∀ x : UInt64, x.toNat < dst.toNat + off.toNat ∨ dst.toNat + off.toNat + bs.length ≤ x.toNat →
          s'.mem x = s.mem x)
  | [], off, s, _ => ⟨s, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, fun _ _ => rfl⟩
  | b :: rest, off, s, hNW => by
    have hBL : (b :: rest).length = rest.length + 1 := rfl
    have h1Nat : (1 : UInt64).toNat = 1 := rfl
    have hOff1 : (off + 1).toNat = off.toNat + 1 := by
      rw [u64_add_toNat_noWrap (by omega), h1Nat]
    have hDstOff : (dst + off).toNat = dst.toNat + off.toNat :=
      u64_add_toNat_noWrap (by omega)
    have hNextPtr : dst + off + 1 = dst + (off + 1) := u64_add_assoc dst off 1
    obtain ⟨s', hRest, hSp, hMeta, hRead, hFrame⟩ :=
      writeConstBytes_spec dst rest (off + 1) (s.writeU8 (dst + off) b) (by omega)
    refine ⟨s', ?_, hSp, hMeta, ?_, ?_⟩
    · exact hRest
    · change s'.mem (dst + off) :: memReadBytes s'.mem (dst + off + 1) rest.length = b :: rest
      rw [hNextPtr, hRead]
      congr 1
      rw [hFrame (dst + off) (Or.inl (by omega))]
      change (if dst + off == dst + off then b else s.mem (dst + off)) = b
      rw [beq_self_eq_true]
      rfl
    · intro x hx
      rw [hFrame x (by omega)]
      have hNe : x ≠ dst + off := fun hEq => by
        have := congrArg UInt64.toNat hEq
        omega
      change (if x == dst + off then b else s.mem x) = s.mem x
      rw [beq_false_of_ne hNe]
      rfl

private theorem memReadBytes_decodes_slice {ι : Type} {l : Nat} {x : Query.Inputs ι}
    {cur : Query.Cursor ι} {s : SvmState} (hDec : Query.Decodes l x cur s)
    (src : SeedSrc ι) (hFit : src.Fits x) :
    match src with
    | .key i => memReadBytes s.mem (AccountView.keyPtr (cur.slot i)) 32 = pubkeyToBytes (x.key i)
    | .field i off len =>
      len.toNat ≤ 32 ∧
        memReadBytes s.mem (AccountView.dataPtr (cur.slot i) + off) len.toNat =
          byteArraySlice (x.acct i).data off.toNat len.toNat
    | .ix off len =>
      len.toNat ≤ 32 ∧
        memReadBytes s.mem (cur.ix.ptr + off) len.toNat =
          byteArraySlice x.ix off.toNat len.toNat
    | .const bs => bs.length ≤ 32 := by
  have hReadEq : ∀ (base : Ptr) (ba : ByteArray) (off len : Nat),
      (∀ j : Nat, j < len → s.mem (base + UInt64.ofNat j) = byteArrayRead ba (off + j)) →
      memReadBytes s.mem base len = byteArraySlice ba off len := fun base ba off len hAt => by
    induction len generalizing base off with
    | zero => rfl
    | succ k ih =>
      simp only [memReadBytes, byteArraySlice, List.range_succ_eq_map, List.map_cons,
        List.map_map, Nat.add_zero]
      have h0 : s.mem base = byteArrayRead ba off := by
        simpa [u64_add_0] using hAt 0 (Nat.zero_lt_succ k)
      rw [h0]
      congr 1
      have hSub := ih (base + 1) (off + 1) fun j hj => by
        have hAdd : base + 1 + UInt64.ofNat j = base + UInt64.ofNat (j + 1) := by
          rw [UInt64.add_assoc]
          congr 1
          rw [show (1 : UInt64) = UInt64.ofNat 1 from rfl, ← UInt64.ofNat_add, Nat.add_comm]
        rw [hAdd, show off + 1 + j = off + (j + 1) by omega]
        exact hAt (j + 1) (Nat.succ_lt_succ hj)
      rw [hSub]
      unfold byteArraySlice
      apply List.map_congr_left
      intro j _
      simp only [Function.comp_apply]
      congr 1
      omega
  cases src with
  | key i =>
    dsimp only
    have hK := hDec.key (.account i) trivial
    change readPubkey s (AccountView.keyPtr (cur.slot i)) = x.key i at hK
    rw [← hK]
    exact memReadBytes_32_eq_pubkeyToBytes s (AccountView.keyPtr (cur.slot i))
  | field i off len =>
    rcases hFit with ⟨hLe32, hFits⟩
    refine ⟨hLe32, hReadEq _ _ _ _ fun j hj => ?_⟩
    have hJ : (UInt64.ofNat j).toNat = j := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hOffJ : (off + UInt64.ofNat j).toNat = off.toNat + j := by
      unfold Query.Fits AccountRegion.fits at hFits
      have hMod : (UInt64.ofNat (x.acct i).data.size).toNat < 2 ^ 64 := UInt64.toNat_lt _
      rw [u64_add_toNat_noWrap (by omega), hJ]
    have hFit1 : Query.Fits x i (off + UInt64.ofNat j) 1 := by
      unfold Query.Fits AccountRegion.fits at hFits ⊢
      omega
    have hL := hDec.byte i (off + UInt64.ofNat j) hFit1
    unfold loadU8 rawLoadU8 SvmState.readU8 at hL
    rw [hOffJ] at hL
    have hEq := (SvmStep.ok.inj hL).1
    rw [← u64_add_assoc] at hEq
    exact hEq
  | ix off len =>
    rcases hFit with ⟨hLe32, hIxFit, hIxNW⟩
    refine ⟨hLe32, hReadEq _ _ _ _ fun j hj => ?_⟩
    have hJ : (UInt64.ofNat j).toNat = j := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hOffJ : (off + UInt64.ofNat j).toNat = off.toNat + j := by
      rw [u64_add_toNat_noWrap (by omega), hJ]
    have hL := hDec.argByteAt (off + UInt64.ofNat j) (by omega)
    unfold loadU8 rawLoadU8 SvmState.readU8 at hL
    rw [hOffJ] at hL
    have hEq := (SvmStep.ok.inj hL).1
    rw [← u64_add_assoc] at hEq
    exact hEq
  | const bs => exact hFit

/-- Exact inductive soundness of `writeSeedEntries`. -/
theorem writeSeedEntries_spec {ι : Type} {l : Nat} {x : Query.Inputs ι}
    {cur : Query.Cursor ι} {s0 : SvmState} (hDec : Query.Decodes l x cur s0)
    (buf sp0 : Ptr) (hBufLo : STACK_MEM_LO.toNat ≤ buf.toNat)
    (hBufEnd : buf.toNat + MULTI_PDA_FRAME.toNat ≤ sp0.toNat)
    (hSp0Lt : sp0.toNat ≤ STACK_MEM_HI.toNat) :
    ∀ (entries : List (SeedSrc ι)) (idx constOff : Nat) (s : SvmState),
      idx + entries.length ≤ 16 →
      constOff + constBytesTotal entries ≤ MULTI_PDA_CONST_CAP →
      (∀ e ∈ entries, e.Fits x ∧ e.PtrAbove cur sp0) →
      (∀ a : UInt64, sp0.toNat ≤ a.toNat → s.mem a = s0.mem a) →
      ∃ s', writeSeedEntries buf cur idx constOff entries s = .ok (constOff + constBytesTotal entries) s' ∧
        s'.stackSp = s.stackSp ∧ SameMeta s s' ∧
        decodeSignerSeedGroup s'.mem (buf + UInt64.ofNat (idx * 16)) entries.length =
          some (entries.flatMap (SeedSrc.bytes x)) ∧
        (∀ a : UInt64,
          (a.toNat < buf.toNat + idx * 16 ∨ buf.toNat + (idx + entries.length) * 16 ≤ a.toNat) →
          (a.toNat < buf.toNat + 312 + constOff ∨ buf.toNat + 312 + constOff + constBytesTotal entries ≤ a.toNat) →
          s'.mem a = s.mem a) := by
  have hStackLoPos : 0 < STACK_MEM_LO.toNat := by
    have hVal : STACK_MEM_LO.toNat = 0x200000000 := rfl
    omega
  have hStackHiLt : STACK_MEM_HI.toNat < 2 ^ 64 := UInt64.toNat_lt _
  have hFrameVal : MULTI_PDA_FRAME.toNat = 440 := rfl
  have hConstOffVal : MULTI_PDA_CONST_OFF.toNat = 312 := rfl
  have hCapVal : MULTI_PDA_CONST_CAP = 128 := rfl
  have hZeroNat : (0 : UInt64).toNat = 0 := rfl
  intro entries
  induction entries with
  | nil =>
    intro idx constOff s _ _ _ _
    exact ⟨s, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, fun _ _ _ => rfl⟩
  | cons src rest ih =>
    intro idx constOff s hLen hConst hAll hAbove
    have hConsLen : (src :: rest).length = rest.length + 1 := rfl
    have hConsConst : constBytesTotal (src :: rest) = src.constSize + constBytesTotal rest := rfl
    have hSrc := hAll src List.mem_cons_self
    have hRestAll : ∀ e ∈ rest, e.Fits x ∧ e.PtrAbove cur sp0 := fun e he =>
      hAll e (List.mem_cons_of_mem _ he)
    have hDescBase : (buf + UInt64.ofNat (idx * 16)).toNat = buf.toNat + idx * 16 :=
      add_nat_toNat (by omega)
    have hDesc8 : (buf + (UInt64.ofNat (idx * 16) + 8)).toNat = buf.toNat + idx * 16 + 8 := by
      have hIdx : (UInt64.ofNat (idx * 16)).toNat = idx * 16 := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have h1 : (UInt64.ofNat (idx * 16) + 8).toNat = idx * 16 + 8 := by
        have hNW : (UInt64.ofNat (idx * 16)).toNat + (8 : UInt64).toNat < 2 ^ 64 := by
          rw [hIdx, show (8 : UInt64).toNat = 8 from rfl]
          omega
        rw [u64_add_toNat_noWrap hNW, hIdx, show (8 : UInt64).toNat = 8 from rfl]
      rw [u64_add_toNat_noWrap (by omega), h1]
      omega
    have hDesc8Eq : buf + UInt64.ofNat (idx * 16) + 8 = buf + (UInt64.ofNat (idx * 16) + 8) :=
      u64_add_assoc _ _ _
    have hDesc16Eq : buf + UInt64.ofNat (idx * 16) + 16 = buf + UInt64.ofNat ((idx + 1) * 16) := by
      apply UInt64.toNat_inj.mp
      have hNW16 : (buf + UInt64.ofNat (idx * 16)).toNat + (16 : UInt64).toNat < 2 ^ 64 := by
        rw [hDescBase, show (16 : UInt64).toNat = 16 from rfl]
        omega
      rw [u64_add_toNat_noWrap hNW16, hDescBase, show (16 : UInt64).toNat = 16 from rfl,
        add_nat_toNat (by omega)]
      omega
    have hDecSrc := memReadBytes_decodes_slice hDec src hSrc.1
    have hStep : ∀ (sMid : SvmState) (addr slen : UInt64),
        sMid.stackSp = s.stackSp → SameMeta s sMid →
        slen.toNat = src.byteLen → src.byteLen ≤ 32 →
        (slen ≠ 0 → addr ≠ 0) →
        memReadBytes sMid.mem addr slen.toNat = src.bytes x →
        (∀ a : UInt64, a.toNat < buf.toNat + idx * 16 ∨ buf.toNat + (idx + 1) * 16 ≤ a.toNat →
          a.toNat < buf.toNat + 312 + constOff ∨ buf.toNat + 312 + constOff + src.constSize ≤ a.toNat →
          sMid.mem a = s.mem a) →
        sMid.readU64 (buf + UInt64.ofNat (idx * 16)) = addr →
        sMid.readU64 (buf + UInt64.ofNat (idx * 16) + 8) = slen →
        (∀ j : Nat, j < slen.toNat →
          ((addr + UInt64.ofNat j).toNat < buf.toNat + (idx + 1) * 16 ∨
            buf.toNat + (idx + 1 + rest.length) * 16 ≤ (addr + UInt64.ofNat j).toNat) ∧
          ((addr + UInt64.ofNat j).toNat < buf.toNat + 312 + (constOff + src.constSize) ∨
            buf.toNat + 312 + (constOff + src.constSize) + constBytesTotal rest ≤
              (addr + UInt64.ofNat j).toNat)) →
        ∃ s', writeSeedEntries buf cur (idx + 1) (constOff + src.constSize) rest sMid =
            .ok (constOff + constBytesTotal (src :: rest)) s' ∧
          s'.stackSp = s.stackSp ∧ SameMeta s s' ∧
          decodeSignerSeedGroup s'.mem (buf + UInt64.ofNat (idx * 16)) (src :: rest).length =
            some ((src :: rest).flatMap (SeedSrc.bytes x)) ∧
          (∀ a : UInt64,
            (a.toNat < buf.toNat + idx * 16 ∨ buf.toNat + (idx + (src :: rest).length) * 16 ≤ a.toNat) →
            (a.toNat < buf.toNat + 312 + constOff ∨
              buf.toNat + 312 + constOff + constBytesTotal (src :: rest) ≤ a.toNat) →
            s'.mem a = s.mem a) := by
      intro sMid addr slen hSpM hMetaM hLenEq hLe32 hNz hBytesM hFrameM hR0 hR1 hDisjAddr
      have hAboveM : ∀ a : UInt64, sp0.toNat ≤ a.toNat → sMid.mem a = s0.mem a := fun a ha => by
        have hOutC : buf.toNat + 312 + constOff + src.constSize ≤ a.toNat := by
          unfold constBytesTotal at hConst
          omega
        rw [hFrameM a (Or.inr (by omega)) (Or.inr hOutC)]
        exact hAbove a ha
      obtain ⟨s', hRest, hSp', hMeta', hDecRest, hFrameRest⟩ :=
        ih (idx + 1) (constOff + src.constSize) sMid (by omega)
          (by omega) hRestAll hAboveM
      have hConstSum : constOff + src.constSize + constBytesTotal rest =
          constOff + constBytesTotal (src :: rest) := by omega
      rw [hConstSum] at hRest
      refine ⟨s', hRest, hSp'.trans hSpM, hMetaM.trans hMeta', ?_, ?_⟩
      · change decodeSignerSeedGroup s'.mem (buf + UInt64.ofNat (idx * 16)) (rest.length + 1) = _
        unfold decodeSignerSeedGroup
        have hAddrPres : memReadU64 s'.mem (buf + UInt64.ofNat (idx * 16)) = addr := by
          have hEq : s'.readU64 (buf + UInt64.ofNat (idx * 16)) =
              sMid.readU64 (buf + UInt64.ofNat (idx * 16)) :=
            readU64_eq_of_memEqRange (by omega) fun a ha => by
              unfold inSpan at ha
              rw [hDescBase, show (8 : UInt64).toNat = 8 from rfl] at ha
              exact hFrameRest a (Or.inl (by omega)) (Or.inl (by omega))
          exact hEq.trans hR0
        have hLenPres : memReadU64 s'.mem (buf + UInt64.ofNat (idx * 16) + 8) = slen := by
          have hD8Lt : (buf + UInt64.ofNat (idx * 16) + 8).toNat + 8 ≤ 2 ^ 64 := by
            rw [hDesc8Eq, hDesc8]
            omega
          have hEq : s'.readU64 (buf + UInt64.ofNat (idx * 16) + 8) =
              sMid.readU64 (buf + UInt64.ofNat (idx * 16) + 8) :=
            readU64_eq_of_memEqRange hD8Lt fun a ha => by
              unfold inSpan at ha
              rw [hDesc8Eq, hDesc8, show (8 : UInt64).toNat = 8 from rfl] at ha
              exact hFrameRest a (Or.inl (by omega)) (Or.inl (by omega))
          exact hEq.trans hR1
        have hGtF : decide (slen > MAX_PDA_SEED_LEN) = false := by
          rw [decide_eq_false_iff_not, gt_iff_lt, UInt64.lt_iff_toNat_lt]
          have : MAX_PDA_SEED_LEN.toNat = 32 := rfl
          omega
        have hNzF : (slen != 0 && addr == 0) = false := by
          by_cases hZ : slen = 0
          · simp [hZ]
          · simp [beq_false_of_ne (hNz hZ)]
        have hBytes' : memReadBytes s'.mem addr slen.toNat = src.bytes x := by
          rw [memReadBytes_congr slen.toNat fun j hj =>
            hFrameRest _ (hDisjAddr j hj).1 (hDisjAddr j hj).2]
          exact hBytesM
        simp only [hAddrPres, hLenPres, hGtF, hNzF, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
          hDesc16Eq, hDecRest, hBytes']
        rfl
      · intro a ha1 ha2
        have h1 : a.toNat < buf.toNat + (idx + 1) * 16 ∨ buf.toNat + (idx + 1 + rest.length) * 16 ≤ a.toNat := by
          simp only [List.length_cons] at ha1
          omega
        have h2 : a.toNat < buf.toNat + 312 + (constOff + src.constSize) ∨
            buf.toNat + 312 + (constOff + src.constSize) + constBytesTotal rest ≤ a.toNat := by
          unfold constBytesTotal at ha2
          omega
        rw [hFrameRest a h1 h2]
        have hM1 : a.toNat < buf.toNat + idx * 16 ∨ buf.toNat + (idx + 1) * 16 ≤ a.toNat := by
          simp only [List.length_cons] at ha1
          omega
        have hM2 : a.toNat < buf.toNat + 312 + constOff ∨
            buf.toNat + 312 + constOff + src.constSize ≤ a.toNat := by
          unfold constBytesTotal at ha2
          omega
        exact hFrameM a hM1 hM2
    have hTwoStore : ∀ (s1 : SvmState) (addr slen : UInt64),
        let s2 := (s1.writeU64 (buf + UInt64.ofNat (idx * 16)) addr).writeU64
          (buf + (UInt64.ofNat (idx * 16) + 8)) slen
        s2.readU64 (buf + UInt64.ofNat (idx * 16)) = addr ∧
        s2.readU64 (buf + UInt64.ofNat (idx * 16) + 8) = slen ∧
        (∀ a : UInt64, a.toNat < buf.toNat + idx * 16 ∨ buf.toNat + (idx + 1) * 16 ≤ a.toNat →
          s2.mem a = s1.mem a) := fun s1 addr slen => by
      refine ⟨?_, ?_, ?_⟩
      · rw [readU64_eq_of_memEqRange (by omega) fun a ha => writeU64_mem_out _ _ a slen (by omega)
          (Or.inl (by
            unfold inSpan at ha
            rw [hDescBase, show (8 : UInt64).toNat = 8 from rfl] at ha
            omega))]
        exact readU64_writeU64_same' s1 _ addr
      · rw [hDesc8Eq]
        exact readU64_writeU64_same' _ _ slen
      · intro a ha
        rw [writeU64_mem_out _ _ a slen (by omega) (by omega),
          writeU64_mem_out _ _ a addr (by omega) (by omega)]
    cases src with
    | key i =>
      obtain ⟨hLo, hHi⟩ := hSrc.2
      obtain ⟨hR0, hR1, hFr⟩ := hTwoStore s (AccountView.keyPtr (cur.slot i)) 32
      have hAddrNz : AccountView.keyPtr (cur.slot i) ≠ 0 := fun h => by
        have := congrArg UInt64.toNat h
        omega
      let sMid := (s.writeU64 (buf + UInt64.ofNat (idx * 16)) (AccountView.keyPtr (cur.slot i))).writeU64
        (buf + (UInt64.ofNat (idx * 16) + 8)) 32
      have hBytesM : memReadBytes sMid.mem (AccountView.keyPtr (cur.slot i)) 32 = pubkeyToBytes (x.key i) := by
        rw [memReadBytes_congr 32 fun j hj => by
          have hJ : (AccountView.keyPtr (cur.slot i) + UInt64.ofNat j).toNat =
              (AccountView.keyPtr (cur.slot i)).toNat + j := add_nat_toNat (by omega)
          rw [hFr _ (Or.inr (by omega)), hAbove _ (by omega)]]
        exact hDecSrc
      have h32Nat : (32 : UInt64).toNat = 32 := rfl
      obtain ⟨s', hTail, hRest⟩ := hStep sMid (AccountView.keyPtr (cur.slot i)) 32 rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        h32Nat (Nat.le_refl 32) (fun _ => hAddrNz) hBytesM (fun a ha _ => hFr a ha) hR0 hR1 fun j hj => by
          rw [h32Nat] at hj
          have hJ : (AccountView.keyPtr (cur.slot i) + UInt64.ofNat j).toNat =
              (AccountView.keyPtr (cur.slot i)).toNat + j := add_nat_toNat (by omega)
          exact ⟨Or.inr (by omega), Or.inr (by omega)⟩
      refine ⟨s', ?_, hRest⟩
      simp only [writeSeedEntries, Bind.bind, SolanaM.bind, storeU64, rawStoreU64]
      exact hTail
    | field i off len =>
      obtain ⟨hLo, hHi⟩ := hSrc.2
      obtain ⟨hR0, hR1, hFr⟩ := hTwoStore s (AccountView.dataPtr (cur.slot i) + off) len
      have hAddrNz : AccountView.dataPtr (cur.slot i) + off ≠ 0 := fun h => by
        have := congrArg UInt64.toNat h
        omega
      let sMid := (s.writeU64 (buf + UInt64.ofNat (idx * 16)) (AccountView.dataPtr (cur.slot i) + off)).writeU64
        (buf + (UInt64.ofNat (idx * 16) + 8)) len
      have hBytesM : memReadBytes sMid.mem (AccountView.dataPtr (cur.slot i) + off) len.toNat =
          byteArraySlice (x.acct i).data off.toNat len.toNat := by
        rw [memReadBytes_congr len.toNat fun j hj => by
          have hJ : (AccountView.dataPtr (cur.slot i) + off + UInt64.ofNat j).toNat =
              (AccountView.dataPtr (cur.slot i) + off).toNat + j := add_nat_toNat (by omega)
          rw [hFr _ (Or.inr (by omega)), hAbove _ (by omega)]]
        exact hDecSrc.2
      obtain ⟨s', hTail, hRest⟩ := hStep sMid (AccountView.dataPtr (cur.slot i) + off) len
        rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        rfl hDecSrc.1 (fun _ => hAddrNz) hBytesM (fun a ha _ => hFr a ha) hR0 hR1 fun j hj => by
          have hJ : (AccountView.dataPtr (cur.slot i) + off + UInt64.ofNat j).toNat =
              (AccountView.dataPtr (cur.slot i) + off).toNat + j := add_nat_toNat (by omega)
          exact ⟨Or.inr (by omega), Or.inr (by omega)⟩
      refine ⟨s', ?_, hRest⟩
      simp only [writeSeedEntries, Bind.bind, SolanaM.bind, storeU64, rawStoreU64]
      exact hTail
    | ix off len =>
      obtain ⟨hLo, hHi⟩ := hSrc.2
      obtain ⟨hR0, hR1, hFr⟩ := hTwoStore s (cur.ix.ptr + off) len
      have hAddrNz : cur.ix.ptr + off ≠ 0 := fun h => by
        have := congrArg UInt64.toNat h
        omega
      let sMid := (s.writeU64 (buf + UInt64.ofNat (idx * 16)) (cur.ix.ptr + off)).writeU64
        (buf + (UInt64.ofNat (idx * 16) + 8)) len
      have hBytesM : memReadBytes sMid.mem (cur.ix.ptr + off) len.toNat =
          byteArraySlice x.ix off.toNat len.toNat := by
        rw [memReadBytes_congr len.toNat fun j hj => by
          have hJ : (cur.ix.ptr + off + UInt64.ofNat j).toNat = (cur.ix.ptr + off).toNat + j :=
            add_nat_toNat (by omega)
          rw [hFr _ (Or.inr (by omega)), hAbove _ (by omega)]]
        exact hDecSrc.2
      obtain ⟨s', hTail, hRest⟩ := hStep sMid (cur.ix.ptr + off) len rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        rfl hDecSrc.1 (fun _ => hAddrNz) hBytesM (fun a ha _ => hFr a ha) hR0 hR1 fun j hj => by
          have hJ : (cur.ix.ptr + off + UInt64.ofNat j).toNat = (cur.ix.ptr + off).toNat + j :=
            add_nat_toNat (by omega)
          exact ⟨Or.inr (by omega), Or.inr (by omega)⟩
      refine ⟨s', ?_, hRest⟩
      simp only [writeSeedEntries, Bind.bind, SolanaM.bind, storeU64, rawStoreU64]
      exact hTail
    | const bs =>
      have hCS : (SeedSrc.const bs : SeedSrc ι).constSize = bs.length := rfl
      have hBsLe : bs.length ≤ 32 := hSrc.1
      have hConstPtr : (buf + MULTI_PDA_CONST_OFF + UInt64.ofNat constOff).toNat = buf.toNat + 312 + constOff := by
        have h1 : (buf + MULTI_PDA_CONST_OFF).toNat = buf.toNat + 312 := by
          rw [u64_add_toNat_noWrap (by omega), hConstOffVal]
        rw [add_nat_toNat (by omega), h1]
      obtain ⟨sC, hWC, hSpC, hMetaC, hReadC, hFrC⟩ :=
        writeConstBytes_spec (buf + MULTI_PDA_CONST_OFF + UInt64.ofNat constOff) bs 0 s (by omega)
      obtain ⟨hR0, hR1, hFr⟩ :=
        hTwoStore sC (buf + MULTI_PDA_CONST_OFF + UInt64.ofNat constOff) (UInt64.ofNat bs.length)
      let sMid := (sC.writeU64 (buf + UInt64.ofNat (idx * 16))
        (buf + MULTI_PDA_CONST_OFF + UInt64.ofNat constOff)).writeU64
        (buf + (UInt64.ofNat (idx * 16) + 8)) (UInt64.ofNat bs.length)
      have hAddrNz : buf + MULTI_PDA_CONST_OFF + UInt64.ofNat constOff ≠ 0 := fun h => by
        have := congrArg UInt64.toNat h
        omega
      have hLenNat : (UInt64.ofNat bs.length).toNat = bs.length := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hBytesM : memReadBytes sMid.mem (buf + MULTI_PDA_CONST_OFF + UInt64.ofNat constOff)
          (UInt64.ofNat bs.length).toNat = bs := by
        rw [hLenNat, memReadBytes_congr bs.length fun j hj => by
          have hJ : (buf + MULTI_PDA_CONST_OFF + UInt64.ofNat constOff + UInt64.ofNat j).toNat =
              buf.toNat + 312 + constOff + j := by
            rw [add_nat_toNat (by omega), hConstPtr]
          exact hFr _ (Or.inr (by omega))]
        simpa [u64_add_0] using hReadC
      obtain ⟨s', hTail, hRest⟩ := hStep sMid (buf + MULTI_PDA_CONST_OFF + UInt64.ofNat constOff)
        (UInt64.ofNat bs.length) hSpC hMetaC hLenNat hBsLe (fun _ => hAddrNz) hBytesM
        (fun a ha1 ha2 => by
          rw [hFr a ha1, hFrC a (by omega)])
        hR0 hR1 fun j hj => by
          rw [hLenNat] at hj
          have hJ : (buf + MULTI_PDA_CONST_OFF + UInt64.ofNat constOff + UInt64.ofNat j).toNat =
              buf.toNat + 312 + constOff + j := by
            rw [add_nat_toNat (by omega), hConstPtr]
          exact ⟨Or.inr (by omega), Or.inl (by omega)⟩
      refine ⟨s', ?_, hRest⟩
      simp only [writeSeedEntries, Bind.bind, SolanaM.bind, hWC, storeU64, rawStoreU64]
      exact hTail

end LeanSVM.Verify.DslMultiPda
