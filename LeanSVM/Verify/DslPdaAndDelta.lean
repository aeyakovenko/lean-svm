import LeanSVM.Verify.CryptoPda
import LeanSVM.Verify.Cpi
import LeanSVM.Verify.DslTrailAndMatcher
import LeanSVM.Verify.Token2022Cpi

/-!
# LeanSVM.Verify.DslPdaAndDelta

Closes the three Issue #128 23:48Z addendum items in one clean, zero-allocation leaf:
1. **Item #19 (In-program SHA-256 PDA verification)**: `PdaSpec`, `writePdaMarker`,
   and `requirePdaEq` computing exact FIPS 180-4 SHA-256 via `sol_sha256`
   (`0B` heap, `160B` stack) with ONE generic soundness + completeness + frame theorem
   (`requirePdaEq_ok_iff`, `requirePdaEq_ok_frame`) eliminating 396L hand proofs like
   `verifyRewAuthPda_spec`.
2. **Item #11 refinement (Optional flag-gated account)**: `optAccountWhen` and
   `optAccountWhenCheck` gating a trailing/optional account on a stored `Bool` flag with exact
   `optAccountWhen_ok_iff` / `optAccountWhenCheck_ok_iff`.
3. **Item #12 refinement (Named before/after balance-delta read across CPI)**:
   `cpiReadBeforeAfter` and `balanceDeltaAcrossCpi` measuring exact received tokens by reading
   a vault's SPL/Token-2022 balance before and after a CPI, with exact `balanceDeltaAcrossCpi_ok_iff`
   and direct Token-2022 bridge `balanceDeltaAcrossCpi_eq_token2022_transferChecked`.
-/

set_option autoImplicit false

namespace LeanSVM.Verify.DslPdaAndDelta

open LeanSVM LeanSVM.Verify LeanSVM.Verify.DslTrailAndMatcher

/-! ### 1. Item #19: In-Program SHA-256 PDA Verification (`PdaSpec`, `requirePdaEq`) -/

/-- Canonical 21-byte `"ProgramDerivedAddress"` marker split into 4 LE integer constants
    (`"ProgramD"` = 8B, `"erivedAd"` = 8B, `"dres"` = 4B, `'s'` = 1B). -/
abbrev PDA_MARKER_W0 : UInt64 := 0x446d6172676f7250
abbrev PDA_MARKER_W1 : UInt64 := 0x6441646576697265
abbrev PDA_MARKER_W2 : UInt32 := 0x73657264
abbrev PDA_MARKER_B20 : UInt8 := 115

/-- Write the 21-byte `"ProgramDerivedAddress"` ASCII marker at `p` in 4 stores (0B heap). -/
@[inline] def writePdaMarker (p : Ptr) : SolanaM Unit := do
  storeU64 p 0 PDA_MARKER_W0
  storeU64 p 8 PDA_MARKER_W1
  storeU32 p 16 PDA_MARKER_W2
  storeU8 p 20 PDA_MARKER_B20

/-- Declarative PDA derivation specification for `(tag: u32 LE, seed: 32B pubkey ptr, bump: u8,
    programId: 32B pubkey ptr)`. -/
structure PdaSpec where
  tag    : UInt32
  seed   : Ptr
  bump   : UInt8
  progId : Ptr

/-- Pure specification of the 32-byte SHA-256 PDA digest for `(tag, seed, bump, progId)`. -/
def expectedPdaBytes (tag : UInt32) (seed progId : Pubkey) (bump : UInt8) : List UInt8 :=
  Sha256.hash (u32ToLeBytes tag ++ pubkeyToBytes seed ++ [bump] ++ pubkeyToBytes progId ++ pdaMarkerBytes)

theorem expectedPdaBytes_eq_crypto (tag : UInt32) (seed progId : Pubkey) (bump : UInt8) :
    expectedPdaBytes tag seed progId bump =
      LeanSVM.Verify.sha256
        (u32ToLeBytes tag ++ pubkeyToBytes seed ++ [bump] ++ pubkeyToBytes progId ++ pdaMarkerBytes) :=
  (LeanSVM.Verify.sha256_eq_leanSvm_hash _).symm

/-- Recompute `SHA-256(tag || seed || bump || progId || "ProgramDerivedAddress")` on the stack
    via `sol_sha256` (`0B` heap, `160B` stack) and require equality with `pdaAcc`'s 32-byte key. -/
@[inline] def requirePdaEq (spec : PdaSpec) (pdaAcc : AccountView)
    (err : UInt64 := Err.invalidSeeds) : SolanaM Unit := do
  let buf ← stackAlloc 160
  storeU64 buf 0 (buf + 112)
  storeU64 buf 8 4
  storeU64 buf 16 spec.seed
  storeU64 buf 24 32
  storeU64 buf 32 (buf + 116)
  storeU64 buf 40 1
  storeU64 buf 48 spec.progId
  storeU64 buf 56 32
  storeU64 buf 64 (buf + 120)
  storeU64 buf 72 21
  storeU32 buf 112 spec.tag
  storeU8 buf 116 spec.bump
  writePdaMarker (buf + 120)
  let rc ← LeanSVM.sha256 buf 5 (buf + 80)
  SolanaM.require (rc == 0) err
  let eq ← pubkeyEq (buf + 80) (AccountView.keyPtr pdaAcc)
  SolanaM.require eq err

section PdaSoundness

private theorem pdaMarkerBytes_eq_split :
    u64ToLeBytes PDA_MARKER_W0 ++ u64ToLeBytes PDA_MARKER_W1 ++
      u32ToLeBytes PDA_MARKER_W2 ++ [PDA_MARKER_B20] = pdaMarkerBytes := by
  decide

private theorem add_k_toNat {a : UInt64} {k : Nat} (hNW : a.toNat + k < 2 ^ 64) :
    (a + UInt64.ofNat k).toNat = a.toNat + k := by
  have hk : (UInt64.ofNat k).toNat = k := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  rw [u64_add_toNat_noWrap (by omega), hk]

private theorem ne_of_toNat_ne {a b : UInt64} (h : a.toNat ≠ b.toNat) : a ≠ b :=
  fun e => h (congrArg UInt64.toNat e)

/-- A four-byte read at the address of a nonwrapping UInt32 store returns its little-endian bytes. -/
theorem memReadBytes_4_writeU32_same (s : SvmState) (a : UInt64) (v : UInt32)
    (hNW : a.toNat + 4 ≤ 2 ^ 64) :
    memReadBytes (s.writeU32 a v).mem a 4 = u32ToLeBytes v := by
  have h1 : (a + 1).toNat = a.toNat + 1 := add_k_toNat (k := 1) (by omega)
  have h2a : (a + 2).toNat = a.toNat + 2 := add_k_toNat (k := 2) (by omega)
  have h3a : (a + 3).toNat = a.toNat + 3 := add_k_toNat (k := 3) (by omega)
  have h1_1 : (a + 1 + 1).toNat = a.toNat + 2 := by simpa [h1] using add_k_toNat (a := a + 1) (k := 1) (by omega)
  have hp2 : a + 1 + 1 = a + 2 := UInt64.toNat_inj.mp (h1_1.trans h2a.symm)
  have h2_1 : (a + 2 + 1).toNat = a.toNat + 3 := by simpa [h2a] using add_k_toNat (a := a + 2) (k := 1) (by omega)
  have hb0 : v.toUInt16.toUInt8 = v.toUInt8 := UInt8.toNat_inj.mp (by simp [UInt32.toNat_toUInt8])
  have hb2 : (v >>> 16).toUInt16.toUInt8 = (v >>> 16).toUInt8 := UInt8.toNat_inj.mp (by simp [UInt32.toNat_toUInt8])
  have hb1 : (v.toUInt16 >>> 8).toUInt8 = (v >>> 8).toUInt8 := UInt8.toNat_inj.mp <| by
    simp only [UInt16.toNat_toUInt8, UInt16.toNat_shiftRight, UInt32.toNat_toUInt16,
      UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow,
      show (8 : UInt16).toNat % 16 = 8 from rfl, show (8 : UInt32).toNat % 32 = 8 from rfl]
    omega
  have hb3 : ((v >>> 16).toUInt16 >>> 8).toUInt8 = (v >>> 24).toUInt8 := UInt8.toNat_inj.mp <| by
    simp only [UInt16.toNat_toUInt8, UInt16.toNat_shiftRight, UInt32.toNat_toUInt16,
      UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow,
      show (8 : UInt16).toNat % 16 = 8 from rfl, show (16 : UInt32).toNat % 32 = 16 from rfl,
      show (24 : UInt32).toNat % 32 = 24 from rfl]
    omega
  simp only [memReadBytes, hp2, u32ToLeBytes, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8,
    beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, hb0, hb1, hb2, hb3,
    beq_false_of_ne (ne_of_toNat_ne (a := a) (b := a + 1) (by omega)),
    beq_false_of_ne (ne_of_toNat_ne (a := a) (b := a + 2) (by omega)),
    beq_false_of_ne (ne_of_toNat_ne (a := a) (b := a + 2 + 1) (by omega)),
    beq_false_of_ne (ne_of_toNat_ne (a := a + 1) (b := a + 2) (by omega)),
    beq_false_of_ne (ne_of_toNat_ne (a := a + 1) (b := a + 2 + 1) (by omega)),
    beq_false_of_ne (ne_of_toNat_ne (a := a + 2) (b := a + 2 + 1) (by omega))]

private theorem memReadBytes_congr {m₁ m₂ : UInt64 → UInt8} {p : UInt64} :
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

private theorem writeU32_mem_out (s : SvmState) (a x : UInt64) (v : UInt32)
    (hNoWrap : a.toNat + 4 ≤ 2 ^ 64) (hOut : x.toNat < a.toNat ∨ a.toNat + 4 ≤ x.toNat) :
    (s.writeU32 a v).mem x = s.mem x :=
  mem_writeU32_outside s a x v hNoWrap fun hIn => by
    unfold inSpan at hIn
    have : (4 : UInt64).toNat = 4 := rfl
    omega

private theorem writeU64_mem_out (s : SvmState) (a x v : UInt64)
    (hNoWrap : a.toNat + 8 ≤ 2 ^ 64) (hOut : x.toNat < a.toNat ∨ a.toNat + 8 ≤ x.toNat) :
    (s.writeU64 a v).mem x = s.mem x :=
  mem_writeU64_outside_span s a x v hNoWrap fun hIn => by
    unfold inSpan at hIn
    have : (8 : UInt64).toNat = 8 := rfl
    omega

private theorem readBytes_outside_writeU8 {s : SvmState} {a p : UInt64} {v : UInt8} {n : Nat}
    (hNW : p.toNat + n ≤ 2 ^ 64) (hOut : a.toNat < p.toNat ∨ p.toNat + n ≤ a.toNat) :
    (s.writeU8 a v).readBytes p n = s.readBytes p n := by
  simp only [SvmState.readBytes_eq_memReadBytes]
  refine memReadBytes_congr n fun i hi => ?_
  have hpi : (p + UInt64.ofNat i).toNat = p.toNat + i := add_k_toNat (by omega)
  simp [SvmState.writeU8, ne_of_toNat_ne (a := p + UInt64.ofNat i) (b := a) (by omega)]

private theorem readBytes_outside_writeU32 {s : SvmState} {a p : UInt64} {v : UInt32} {n : Nat}
    (hNWp : p.toNat + n ≤ 2 ^ 64) (hNWa : a.toNat + 4 ≤ 2 ^ 64)
    (hOut : a.toNat + 4 ≤ p.toNat ∨ p.toNat + n ≤ a.toNat) :
    (s.writeU32 a v).readBytes p n = s.readBytes p n := by
  simp only [SvmState.readBytes_eq_memReadBytes]
  refine memReadBytes_congr n fun i hi => ?_
  have hpi : (p + UInt64.ofNat i).toNat = p.toNat + i := add_k_toNat (by omega)
  exact writeU32_mem_out s a (p + UInt64.ofNat i) v hNWa (by omega)

private theorem readBytes_outside_writeU64 {s : SvmState} {a p : UInt64} {v : UInt64} {n : Nat}
    (hNWp : p.toNat + n ≤ 2 ^ 64) (hNWa : a.toNat + 8 ≤ 2 ^ 64)
    (hOut : a.toNat + 8 ≤ p.toNat ∨ p.toNat + n ≤ a.toNat) :
    (s.writeU64 a v).readBytes p n = s.readBytes p n := by
  simp only [SvmState.readBytes_eq_memReadBytes]
  refine memReadBytes_congr n fun i hi => ?_
  have hpi : (p + UInt64.ofNat i).toNat = p.toNat + i := add_k_toNat (by omega)
  exact writeU64_mem_out s a (p + UInt64.ofNat i) v hNWa (by omega)

private theorem readBytes_writeU64_same (s : SvmState) (a v : UInt64) :
    (s.writeU64 a v).readBytes a 8 = u64ToLeBytes v := by
  rw [SvmState.readBytes_eq_memReadBytes, memReadBytes_8_eq_u64ToLeBytes]
  exact congrArg u64ToLeBytes (SvmState.readU64_writeU64_same s a v)

private theorem readBytes_writePdaMarker (s : SvmState) (p : Ptr) (hNW : p.toNat + 21 ≤ 2 ^ 64) :
    ∃ s', writePdaMarker p s = .ok () s' ∧
      s'.readBytes p 21 = pdaMarkerBytes ∧
      s'.stackSp = s.stackSp ∧ s'.slot = s.slot ∧ s'.cpiTrace = s.cpiTrace ∧
      ∀ x : Ptr, (x.toNat < p.toNat ∨ p.toNat + 21 ≤ x.toNat) → s'.mem x = s.mem x := by
  have hp8 : (p + 8).toNat = p.toNat + 8 := add_k_toNat (k := 8) (by omega)
  have hp16 : (p + 16).toNat = p.toNat + 16 := add_k_toNat (k := 16) (by omega)
  have hp20 : (p + 20).toNat = p.toNat + 20 := add_k_toNat (k := 20) (by omega)
  unfold writePdaMarker
  simp only [storeU64, storeU32, storeU8, rawStoreU64, rawStoreU32, rawStoreU8,
    Bind.bind, SolanaM.bind, u64_add_0]
  refine ⟨_, rfl, ?_, rfl, rfl, rfl, ?_⟩
  · let s1 := s.writeU64 p PDA_MARKER_W0
    let s2 := s1.writeU64 (p + 8) PDA_MARKER_W1
    let s3 := s2.writeU32 (p + 16) PDA_MARKER_W2
    let s4 := s3.writeU8 (p + 20) PDA_MARKER_B20
    have hSp1 : s4.readBytes p 21 = s4.readBytes p 8 ++ s4.readBytes (p + 8) 13 := by
      simp only [SvmState.readBytes_eq_memReadBytes]
      exact memReadBytes_add s4.mem p 8 13
    have hSp2 : s4.readBytes (p + 8) 13 = s4.readBytes (p + 8) 8 ++ s4.readBytes (p + 16) 5 := by
      simp only [SvmState.readBytes_eq_memReadBytes]
      simpa [u64_add_assoc, show (8 : UInt64) + 8 = 16 from rfl] using memReadBytes_add s4.mem (p + 8) 8 5
    have hSp3 : s4.readBytes (p + 16) 5 = s4.readBytes (p + 16) 4 ++ s4.readBytes (p + 20) 1 := by
      simp only [SvmState.readBytes_eq_memReadBytes]
      simpa [u64_add_assoc, show (16 : UInt64) + 4 = 20 from rfl] using memReadBytes_add s4.mem (p + 16) 4 1
    have hb0 : s4.readBytes p 8 = u64ToLeBytes PDA_MARKER_W0 := by
      rw [readBytes_outside_writeU8 (by omega) (by omega),
        readBytes_outside_writeU32 (by omega) (by omega) (by omega),
        readBytes_outside_writeU64 (by omega) (by omega) (by omega)]
      exact readBytes_writeU64_same s p PDA_MARKER_W0
    have hb1 : s4.readBytes (p + 8) 8 = u64ToLeBytes PDA_MARKER_W1 := by
      rw [readBytes_outside_writeU8 (by omega) (by omega),
        readBytes_outside_writeU32 (by omega) (by omega) (by omega)]
      exact readBytes_writeU64_same s1 (p + 8) PDA_MARKER_W1
    have hb2 : s4.readBytes (p + 16) 4 = u32ToLeBytes PDA_MARKER_W2 := by
      rw [readBytes_outside_writeU8 (by omega) (by omega), SvmState.readBytes_eq_memReadBytes]
      exact memReadBytes_4_writeU32_same s2 (p + 16) PDA_MARKER_W2 (by omega)
    have hb3 : s4.readBytes (p + 20) 1 = [PDA_MARKER_B20] := by
      simp [SvmState.readBytes, SvmState.readU8, s4, SvmState.writeU8]
    rw [hSp1, hSp2, hSp3, hb0, hb1, hb2, hb3, ← List.append_assoc, ← List.append_assoc,
      pdaMarkerBytes_eq_split]
  · intro x hx
    have hNe20 : x ≠ p + 20 := ne_of_toNat_ne (by omega)
    have h4 : ((((s.writeU64 p PDA_MARKER_W0).writeU64 (p + 8) PDA_MARKER_W1).writeU32 (p + 16)
        PDA_MARKER_W2).writeU8 (p + 20) PDA_MARKER_B20).mem x =
        (((s.writeU64 p PDA_MARKER_W0).writeU64 (p + 8) PDA_MARKER_W1).writeU32 (p + 16)
          PDA_MARKER_W2).mem x := by simp [SvmState.writeU8, hNe20]
    rw [h4, writeU32_mem_out _ (p + 16) x PDA_MARKER_W2 (by omega) (by omega),
      writeU64_mem_out _ (p + 8) x PDA_MARKER_W1 (by omega) (by omega),
      writeU64_mem_out _ p x PDA_MARKER_W0 (by omega) (by omega)]

private theorem readPubkey_congr {s₁ s₂ : SvmState} {p : Ptr}
    (hNW : p.toNat + 32 ≤ 2 ^ 64)
    (hEq : ∀ x : Ptr, p.toNat ≤ x.toNat → x.toNat < p.toNat + 32 → s₁.mem x = s₂.mem x) :
    readPubkey s₁ p = readPubkey s₂ p := by
  apply pubkeyToBytes_injective
  rw [← memReadBytes_32_eq_pubkeyToBytes, ← memReadBytes_32_eq_pubkeyToBytes]
  refine memReadBytes_congr 32 fun i hi => ?_
  have hpi : (p + UInt64.ofNat i).toNat = p.toNat + i := add_k_toNat (by omega)
  exact hEq (p + UInt64.ofNat i) (by omega) (by omega)

private theorem readBytes_32_eq_pubkeyToBytes (s : SvmState) (p : Ptr) :
    s.readBytes p 32 = pubkeyToBytes (readPubkey s p) := by
  rw [SvmState.readBytes_eq_memReadBytes, memReadBytes_32_eq_pubkeyToBytes]

private theorem stackAlloc_160_exact (s : SvmState) :
    stackAlloc 160 s = .ok (s.stackSp - 160) { s with stackSp := s.stackSp - 160 } := rfl

private theorem readU64_congr {s₁ s₂ : SvmState} {p : Ptr}
    (hNW : p.toNat + 8 ≤ 2 ^ 64)
    (hEq : ∀ x : Ptr, p.toNat ≤ x.toNat → x.toNat < p.toNat + 8 → s₁.mem x = s₂.mem x) :
    s₁.readU64 p = s₂.readU64 p := by
  apply u64ToLeBytes_injective
  rw [← memReadU64_eq_readU64, ← memReadU64_eq_readU64,
    ← memReadBytes_8_eq_u64ToLeBytes, ← memReadBytes_8_eq_u64ToLeBytes]
  refine memReadBytes_congr 8 fun i hi => ?_
  have hpi : (p + UInt64.ofNat i).toNat = p.toNat + i := add_k_toNat (by omega)
  exact hEq (p + UInt64.ofNat i) (by omega) (by omega)

private def writeU64Table (buf : Ptr) : Nat → List UInt64 → SvmState → SvmState
  | _, [], s => s
  | off, v :: rest, s => writeU64Table buf (off + 8) rest (s.writeU64 (buf + UInt64.ofNat off) v)

private theorem writeU64Table_meta (buf : Ptr) :
    ∀ (off : Nat) (vs : List UInt64) (s : SvmState),
      (writeU64Table buf off vs s).stackSp = s.stackSp ∧
      (writeU64Table buf off vs s).slot = s.slot ∧
      (writeU64Table buf off vs s).cpiTrace = s.cpiTrace
  | _, [], _ => ⟨rfl, rfl, rfl⟩
  | off, _ :: rest, _ => writeU64Table_meta buf (off + 8) rest _

private theorem writeU64Table_mem_out (buf : Ptr) :
    ∀ (off : Nat) (vs : List UInt64) (s : SvmState) (x : Ptr),
      buf.toNat + off + 8 * vs.length ≤ 2 ^ 64 →
      (x.toNat < buf.toNat + off ∨ buf.toNat + off + 8 * vs.length ≤ x.toNat) →
      (writeU64Table buf off vs s).mem x = s.mem x
  | _, [], _, _, _, _ => rfl
  | off, v :: rest, s, x, hNW, hOut => by
    simp only [writeU64Table, List.length_cons] at hNW hOut ⊢
    have hRec := writeU64Table_mem_out buf (off + 8) rest (s.writeU64 (buf + UInt64.ofNat off) v) x
      (by omega) (by omega)
    have hOff : (buf + UInt64.ofNat off).toNat = buf.toNat + off := add_k_toNat (by omega)
    rw [hRec, writeU64_mem_out s (buf + UInt64.ofNat off) x v (by omega) (by omega)]

private theorem writeU64Table_read_get (buf : Ptr) :
    ∀ (off : Nat) (vs : List UInt64) (s : SvmState) (i : Nat) (hi : i < vs.length),
      buf.toNat + off + 8 * vs.length ≤ 2 ^ 64 →
      (writeU64Table buf off vs s).readU64 (buf + UInt64.ofNat (off + 8 * i)) = vs[i]
  | off, v :: rest, s, 0, _, hNW => by
    simp only [writeU64Table, List.length_cons, Nat.mul_zero, Nat.add_zero,
      List.getElem_cons_zero] at hNW ⊢
    have hOff : (buf + UInt64.ofNat off).toNat = buf.toNat + off := add_k_toNat (by omega)
    have hOut : (writeU64Table buf (off + 8) rest (s.writeU64 (buf + UInt64.ofNat off) v)).readU64
        (buf + UInt64.ofNat off) =
        (s.writeU64 (buf + UInt64.ofNat off) v).readU64 (buf + UInt64.ofNat off) :=
      readU64_congr (by omega) fun x _ hx2 =>
        writeU64Table_mem_out buf (off + 8) rest _ x (by omega) (Or.inl (by omega))
    rw [hOut, SvmState.readU64_writeU64_same]
  | off, _ :: rest, s, i + 1, hi, hNW => by
    simp only [writeU64Table, List.length_cons, List.getElem_cons_succ] at hNW hi ⊢
    have hIdx : off + 8 * (i + 1) = off + 8 + 8 * i := by omega
    rw [hIdx]
    exact writeU64Table_read_get buf (off + 8) rest _ i (Nat.lt_of_succ_lt_succ hi) (by omega)

private theorem buf_off_toNat {buf sp k : UInt64} (hBuf : buf.toNat = sp.toNat - 160)
    (hSpLo : 160 ≤ sp.toNat) (hSpLt : sp.toNat < 2 ^ 64) (hk : k.toNat ≤ 160) :
    (buf + k).toNat = buf.toNat + k.toNat := u64_add_toNat_noWrap (by omega)

private theorem nw_of_off {buf sp a : UInt64} {k w : Nat} (hBuf : buf.toNat = sp.toNat - 160)
    (hSpLo : 160 ≤ sp.toNat) (hSpHi : sp.toNat < 2 ^ 64) (ha : a.toNat = buf.toNat + k)
    (hk : k + w ≤ 160) : a.toNat + w ≤ 2 ^ 64 := by omega

private theorem above_out {buf sp x a : UInt64} {k w : Nat} (hBuf : buf.toNat = sp.toNat - 160)
    (hSpLo : 160 ≤ sp.toNat) (hx : sp.toNat ≤ x.toNat) (ha : a.toNat = buf.toNat + k)
    (hk : k + w ≤ 160) : x.toNat < a.toNat ∨ a.toNat + w ≤ x.toNat := Or.inr (by omega)

private theorem below_out {buf x a : UInt64} {k w : Nat} (hx : x.toNat < buf.toNat + 80)
    (ha : a.toNat = buf.toNat + k) (hk : 80 ≤ k) :
    x.toNat < a.toNat ∨ a.toNat + w ≤ x.toNat := Or.inl (by omega)

private theorem ne_of_above {buf sp x a : UInt64} {k : Nat} (hBuf : buf.toNat = sp.toNat - 160)
    (hSpLo : 160 ≤ sp.toNat) (hx : sp.toNat ≤ x.toNat) (ha : a.toNat = buf.toNat + k)
    (hk : k < 160) : x ≠ a := ne_of_toNat_ne (by omega)

private theorem ne_of_below {buf x a : UInt64} {k : Nat} (hx : x.toNat < buf.toNat + 80)
    (ha : a.toNat = buf.toNat + k) (hk : 80 ≤ k) : x ≠ a := ne_of_toNat_ne (by omega)

private theorem ne_zero_of_pos {a : UInt64} (h : 0 < a.toNat) : a ≠ 0 :=
  ne_of_toNat_ne (by
    have : (0 : UInt64).toNat = 0 := rfl
    omega)

private theorem sub_160_mod_8 {n : Nat} (h : 160 ≤ n) (ha : n % 8 = 0) : (n - 160) % 8 = 0 := by omega

private theorem buf_pos_of_room {buf sp : UInt64} (hBuf : buf.toNat = sp.toNat - 160)
    (hRoom : STACK_MEM_LO.toNat + 160 ≤ sp.toNat) : 0 < buf.toNat := by
  have : STACK_MEM_LO.toNat = 0x200000000 := rfl
  omega

private theorem off_pos_of_pos {buf a : UInt64} {k : Nat}
    (hPos : 0 < buf.toNat) (ha : a.toNat = buf.toNat + k) : 0 < a.toNat := by omega

/-- Factored single-source execution reduction for `requirePdaEq`: returns the exact post-SHA
    state `sSha` with digest equality, full memory frame above `s.stackSp`, and metadata frame. -/
private theorem requirePdaEq_exec (spec : PdaSpec) (pdaAcc : AccountView) (err : UInt64)
    {s : SvmState}
    (hRoom : STACK_MEM_LO.toNat + 160 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAlign : s.stackSp.toNat % 8 = 0)
    (hSeedHi : s.stackSp.toNat ≤ spec.seed.toNat ∧ spec.seed.toNat + 32 ≤ 2 ^ 64)
    (hProgHi : s.stackSp.toNat ≤ spec.progId.toNat ∧ spec.progId.toNat + 32 ≤ 2 ^ 64)
    (hPdaHi : s.stackSp.toNat ≤ (AccountView.keyPtr pdaAcc).toNat ∧
              (AccountView.keyPtr pdaAcc).toNat + 32 ≤ 2 ^ 64) :
    ∃ sSha : SvmState,
      requirePdaEq spec pdaAcc err s =
        SolanaM.require (decide (readPubkey sSha (s.stackSp - 160 + 80) = accKey s pdaAcc)) err sSha ∧
      pubkeyToBytes (readPubkey sSha (s.stackSp - 160 + 80)) =
        expectedPdaBytes spec.tag (readPubkey s spec.seed) (readPubkey s spec.progId) spec.bump ∧
      sSha.slot = s.slot ∧ sSha.cpiTrace = s.cpiTrace ∧ sSha.stackSp = s.stackSp - 160 ∧
      ∀ x : Ptr, s.stackSp.toNat ≤ x.toNat → sSha.mem x = s.mem x := by
  have hSpLo : 160 ≤ s.stackSp.toNat := Nat.le_trans (Nat.le_add_left 160 STACK_MEM_LO.toNat) hRoom.1
  have hSpLt : s.stackSp.toNat < 2 ^ 64 := s.stackSp.toNat_lt
  have hAlloc := stackAlloc_160_exact s
  obtain ⟨buf, hBufEq⟩ : ∃ b : UInt64, b = s.stackSp - 160 := ⟨_, rfl⟩
  have hBufNat : buf.toNat = s.stackSp.toNat - 160 := by
    rw [hBufEq]
    exact UInt64.toNat_sub_of_le s.stackSp 160 (UInt64.le_iff_toNat_le.mpr hSpLo)
  have hBufOff : ∀ (k : UInt64), k.toNat ≤ 160 → (buf + k).toNat = buf.toNat + k.toNat :=
    fun k hk => buf_off_toNat hBufNat hSpLo hSpLt hk
  have h0 : buf.toNat = buf.toNat + 0 := (Nat.add_zero _).symm
  have h80 : (buf + 80).toNat = buf.toNat + 80 := hBufOff 80 (by decide)
  have h112 : (buf + 112).toNat = buf.toNat + 112 := hBufOff 112 (by decide)
  have h116 : (buf + 116).toNat = buf.toNat + 116 := hBufOff 116 (by decide)
  have h120 : (buf + 120).toNat = buf.toNat + 120 := hBufOff 120 (by decide)
  have hNWTab : buf.toNat + 0 + 8 * 10 ≤ 2 ^ 64 := nw_of_off hBufNat hSpLo hSpLt h0 (by decide)
  have hNW80 : (buf + 80).toNat + 32 ≤ 2 ^ 64 := nw_of_off hBufNat hSpLo hSpLt h80 (by decide)
  have hNW112 : (buf + 112).toNat + 4 ≤ 2 ^ 64 := nw_of_off hBufNat hSpLo hSpLt h112 (by decide)
  have hMarkNW : (buf + 120).toNat + 21 ≤ 2 ^ 64 := nw_of_off hBufNat hSpLo hSpLt h120 (by decide)
  have hBufPos : 0 < buf.toNat := buf_pos_of_room hBufNat hRoom.1
  have hBufNe0 : buf ≠ 0 := ne_zero_of_pos hBufPos
  have h80Ne0 : buf + 80 ≠ 0 := ne_zero_of_pos (off_pos_of_pos hBufPos h80)
  have hBufAlign : buf.toNat % 8 = 0 := hBufNat ▸ sub_160_mod_8 hSpLo hAlign
  let descs : List UInt64 :=
    [buf + 112, 4, spec.seed, 32, buf + 116, 1, spec.progId, 32, buf + 120, 21]
  obtain ⟨sA, hsA⟩ : ∃ t : SvmState, t = { s with stackSp := buf } := ⟨_, rfl⟩
  obtain ⟨s9, hs9⟩ : ∃ t : SvmState, t = writeU64Table buf 0 descs sA := ⟨_, rfl⟩
  obtain ⟨s10, hs10⟩ : ∃ t : SvmState, t = s9.writeU32 (buf + 112) spec.tag := ⟨_, rfl⟩
  obtain ⟨s11, hs11⟩ : ∃ t : SvmState, t = s10.writeU8 (buf + 116) spec.bump := ⟨_, rfl⟩
  obtain ⟨sPre, hMark, hMarkBytes, hPreSp, hPreSlot, hPreTrace, hMarkFrame⟩ :=
    readBytes_writePdaMarker s11 (buf + 120) hMarkNW
  have h11Meta : s11.stackSp = buf ∧ s11.slot = s.slot ∧ s11.cpiTrace = s.cpiTrace := by
    have hm := writeU64Table_meta buf 0 descs sA
    simp only [hs11, hs10, hs9, SvmState.writeU8, SvmState.writeU32, SvmState.writeU16]
    rw [hm.1, hm.2.1, hm.2.2, hsA]
    exact ⟨rfl, rfl, rfl⟩
  have hPreMem : ∀ x : Ptr, s.stackSp.toNat ≤ x.toNat → sPre.mem x = s.mem x := fun x hx => by
    have hNe116 : x ≠ buf + 116 := ne_of_above hBufNat hSpLo hx h116 (by decide)
    have hm11 : s11.mem x = s10.mem x := by simp [hs11, SvmState.writeU8, hNe116]
    have hm10 : s10.mem x = s9.mem x :=
      hs10 ▸ writeU32_mem_out s9 (buf + 112) x spec.tag hNW112 (above_out hBufNat hSpLo hx h112 (by decide))
    have hOutTab : x.toNat < buf.toNat + 0 ∨ buf.toNat + 0 + 8 * descs.length ≤ x.toNat :=
      above_out hBufNat hSpLo hx h0 (w := 80) (by decide)
    have hm9 : s9.mem x = s.mem x := by
      rw [hs9, writeU64Table_mem_out buf 0 descs sA x hNWTab hOutTab, hsA]
    exact (hMarkFrame x (above_out hBufNat hSpLo hx h120 (by decide))).trans (hm11.trans (hm10.trans hm9))
  have hTail : ∀ x : Ptr, x.toNat < buf.toNat + 80 → sPre.mem x = s9.mem x := fun x hx => by
    have hNe116 : x ≠ buf + 116 := ne_of_below hx h116 (by decide)
    have hm11 : s11.mem x = s10.mem x := by simp [hs11, SvmState.writeU8, hNe116]
    have hm10 : s10.mem x = s9.mem x :=
      hs10 ▸ writeU32_mem_out s9 (buf + 112) x spec.tag hNW112 (below_out hx h112 (by decide))
    exact (hMarkFrame x (below_out hx h120 (by decide))).trans (hm11.trans hm10)
  have hPreDesc : ∀ (i : Nat) (hi : i < 10),
      sPre.readU64 (buf + UInt64.ofNat (8 * i)) = descs[i] := fun i hi => by
    have hbk : (buf + UInt64.ofNat (8 * i)).toNat = buf.toNat + 8 * i :=
      add_k_toNat (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hi (by decide)) _)
        (by
          rw [Nat.add_zero] at hNWTab
          exact hNWTab))
    have hnw : (buf + UInt64.ofNat (8 * i)).toNat + 8 ≤ 2 ^ 64 :=
      nw_of_off hBufNat hSpLo hSpLt hbk (Nat.le_trans (Nat.add_le_add_right
        (Nat.mul_le_mul_left 8 (Nat.le_sub_one_of_lt hi)) 8) (by decide))
    have hEq : sPre.readU64 (buf + UInt64.ofNat (8 * i)) = s9.readU64 (buf + UInt64.ofNat (8 * i)) :=
      readU64_congr hnw fun x _ hx2 => hTail x (Nat.lt_of_lt_of_le hx2 (by
        rw [hbk]
        exact Nat.add_le_add_left (Nat.le_trans (Nat.add_le_add_right
          (Nat.mul_le_mul_left 8 (Nat.le_sub_one_of_lt hi)) 8) (by decide)) _))
    rw [hEq, hs9]
    simpa [Nat.zero_add] using writeU64Table_read_get buf 0 descs sA i hi hNWTab
  have hD0 : sPre.readU64 buf = buf + 112 := by
    have h0' : sPre.readU64 (buf + 0) = buf + 112 := hPreDesc 0 (by decide)
    rw [u64_add_0] at h0'
    exact h0'
  have hSliceVec :
      sPre.readSliceVec buf 5 =
        u32ToLeBytes spec.tag ++ pubkeyToBytes (readPubkey s spec.seed) ++
          [spec.bump] ++ pubkeyToBytes (readPubkey s spec.progId) ++ pdaMarkerBytes := by
    have hTag : sPre.readBytes (buf + 112) 4 = u32ToLeBytes spec.tag := by
      rw [SvmState.readBytes_eq_memReadBytes, ← memReadBytes_4_writeU32_same s9 (buf + 112) spec.tag hNW112]
      refine memReadBytes_congr 4 fun i hi => ?_
      have hbi : (buf + 112 + UInt64.ofNat i).toNat = buf.toNat + 112 + i := by
        rw [add_k_toNat (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi _) hNW112), h112]
      have hLt116 : (buf + 112 + UInt64.ofNat i).toNat < (buf + 116).toNat := by
        rw [hbi, h116]
        exact Nat.add_lt_add_left hi _
      have hNe116 : buf + 112 + UInt64.ofNat i ≠ buf + 116 := ne_of_toNat_ne (Nat.ne_of_lt hLt116)
      have hLt120 : (buf + 112 + UInt64.ofNat i).toNat < (buf + 120).toNat := by
        rw [hbi, h120]
        exact Nat.lt_trans (Nat.add_lt_add_left hi _) (Nat.add_lt_add_left (by decide) _)
      rw [hMarkFrame _ (Or.inl hLt120), hs11]
      simp [SvmState.writeU8, hNe116, hs10]
    have hBump : sPre.readBytes (buf + 116) 1 = [spec.bump] := by
      simp only [SvmState.readBytes, SvmState.readU8]
      rw [hMarkFrame _ (Or.inl (h116.symm ▸ h120.symm ▸ Nat.add_lt_add_left (by decide) _)), hs11]
      simp [SvmState.writeU8]
    have hSeed : sPre.readBytes spec.seed 32 = pubkeyToBytes (readPubkey s spec.seed) :=
      (readBytes_32_eq_pubkeyToBytes sPre spec.seed).trans (congrArg pubkeyToBytes
        (readPubkey_congr hSeedHi.2 fun x hx1 _ => hPreMem x (Nat.le_trans hSeedHi.1 hx1)))
    have hProg : sPre.readBytes spec.progId 32 = pubkeyToBytes (readPubkey s spec.progId) :=
      (readBytes_32_eq_pubkeyToBytes sPre spec.progId).trans (congrArg pubkeyToBytes
        (readPubkey_congr hProgHi.2 fun x hx1 _ => hPreMem x (Nat.le_trans hProgHi.1 hx1)))
    simp only [SvmState.readSliceVec, u64_add_assoc,
      show (16 : UInt64) + 8 = 24 from rfl, show (16 : UInt64) + 16 = 32 from rfl,
      show (32 : UInt64) + 8 = 40 from rfl, show (32 : UInt64) + 16 = 48 from rfl,
      show (48 : UInt64) + 8 = 56 from rfl, show (48 : UInt64) + 16 = 64 from rfl,
      show (64 : UInt64) + 8 = 72 from rfl,
      hD0,
      show sPre.readU64 (buf + 8) = 4 from hPreDesc 1 (by decide),
      show sPre.readU64 (buf + 16) = spec.seed from hPreDesc 2 (by decide),
      show sPre.readU64 (buf + 24) = 32 from hPreDesc 3 (by decide),
      show sPre.readU64 (buf + 32) = buf + 116 from hPreDesc 4 (by decide),
      show sPre.readU64 (buf + 40) = 1 from hPreDesc 5 (by decide),
      show sPre.readU64 (buf + 48) = spec.progId from hPreDesc 6 (by decide),
      show sPre.readU64 (buf + 56) = 32 from hPreDesc 7 (by decide),
      show sPre.readU64 (buf + 64) = buf + 120 from hPreDesc 8 (by decide),
      show sPre.readU64 (buf + 72) = 21 from hPreDesc 9 (by decide),
      show (4 : UInt64).toNat = 4 from rfl, show (32 : UInt64).toNat = 32 from rfl,
      show (1 : UInt64).toNat = 1 from rfl, show (21 : UInt64).toNat = 21 from rfl,
      hTag, hSeed, hBump, hProg, hMarkBytes, List.append_nil, List.append_assoc]
  obtain ⟨sSha, hShaRun, hShaDig, hShaFrame⟩ := (sysSha256_spec buf 5 (buf + 80) sPre).2
    h80Ne0 (Or.inr ⟨hBufNe0, hBufAlign⟩) (by decide) hNW80
  have hShaMeta : sSha.slot = sPre.slot ∧ sSha.cpiTrace = sPre.cpiTrace ∧ sSha.stackSp = sPre.stackSp := by
    unfold sysSha256 at hShaRun
    split at hShaRun
    · cases hShaRun
    · cases hShaRun
      exact ⟨rfl, rfl, rfl⟩
  have hPdaKey : readPubkey sSha (AccountView.keyPtr pdaAcc) = accKey s pdaAcc :=
    readPubkey_congr hPdaHi.2 fun x hx1 _ =>
      (hShaFrame x (above_out hBufNat hSpLo (Nat.le_trans hPdaHi.1 hx1) h80 (by decide))).trans
        (hPreMem x (Nat.le_trans hPdaHi.1 hx1))
  have hDigKey : pubkeyToBytes (readPubkey sSha (buf + 80)) =
      expectedPdaBytes spec.tag (readPubkey s spec.seed) (readPubkey s spec.progId) spec.bump := by
    rw [← readBytes_32_eq_pubkeyToBytes, hShaDig, show (5 : UInt64).toNat = 5 from rfl, hSliceVec]
    rfl
  refine ⟨sSha, ?_, hBufEq ▸ hDigKey, hShaMeta.1.trans (hPreSlot.trans h11Meta.2.1),
    hShaMeta.2.1.trans (hPreTrace.trans h11Meta.2.2),
    hShaMeta.2.2.trans (hPreSp.trans (h11Meta.1.trans hBufEq)),
    fun x hx => (hShaFrame x (above_out hBufNat hSpLo hx h80 (by decide))).trans (hPreMem x hx)⟩
  unfold requirePdaEq
  simp only [Bind.bind, SolanaM.bind, hAlloc, ← hBufEq, storeU64, storeU32, storeU8,
    rawStoreU64, rawStoreU32, rawStoreU8]
  rw [← hsA]
  change (do
    let _ ← fun _ => writePdaMarker (buf + 120)
      (((writeU64Table buf 0 descs sA).writeU32 (buf + 112) spec.tag).writeU8 (buf + 116) spec.bump)
    let rc ← LeanSVM.sha256 buf 5 (buf + 80)
    SolanaM.require (rc == 0) err
    let eq ← pubkeyEq (buf + 80) (AccountView.keyPtr pdaAcc)
    SolanaM.require eq err) sA = _
  rw [← hs9, ← hs10, ← hs11]
  have hShaM : LeanSVM.sha256 buf 5 (buf + 80) sPre = .ok 0 sSha := hShaRun
  have hPe : pubkeyEq (buf + 80) (AccountView.keyPtr pdaAcc) sSha =
      .ok (decide (readPubkey sSha (buf + 80) = accKey s pdaAcc)) sSha :=
    (pubkeyEq_ok_iff ..).mpr ⟨by rw [hPdaKey], rfl⟩
  simp only [Bind.bind, SolanaM.bind, hMark, hShaM, SolanaM.require, beq_self_eq_true, ↓reduceIte,
    SolanaM.pure, hPe]

/-- **Generic Soundness & Completeness Theorem for `requirePdaEq` (Item #19)**:
    Eliminates 396L per-program hand proofs like `verifyRewAuthPda_spec`! -/
theorem requirePdaEq_ok_iff (spec : PdaSpec) (pdaAcc : AccountView) (err : UInt64) {s : SvmState}
    (hRoom : STACK_MEM_LO.toNat + 160 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAlign : s.stackSp.toNat % 8 = 0)
    (hSeedHi : s.stackSp.toNat ≤ spec.seed.toNat ∧ spec.seed.toNat + 32 ≤ 2 ^ 64)
    (hProgHi : s.stackSp.toNat ≤ spec.progId.toNat ∧ spec.progId.toNat + 32 ≤ 2 ^ 64)
    (hPdaHi : s.stackSp.toNat ≤ (AccountView.keyPtr pdaAcc).toNat ∧
              (AccountView.keyPtr pdaAcc).toNat + 32 ≤ 2 ^ 64) :
    (∃ s', requirePdaEq spec pdaAcc err s = .ok () s') ↔
      pubkeyToBytes (accKey s pdaAcc) =
        expectedPdaBytes spec.tag (readPubkey s spec.seed) (readPubkey s spec.progId) spec.bump := by
  obtain ⟨sSha, hRun, hDig, _, _, _, _⟩ :=
    requirePdaEq_exec spec pdaAcc err hRoom hAlign hSeedHi hProgHi hPdaHi
  rw [hRun]
  exact ⟨fun ⟨_, hOk⟩ => by rw [← of_decide_eq_true ((require_ok_iff ..).mp hOk).1, hDig],
    fun hM => ⟨sSha, (require_ok_iff ..).mpr
      ⟨decide_eq_true (pubkeyToBytes_injective (hDig.trans hM.symm)), rfl⟩⟩⟩

/-- **Generic Soundness + Frame Theorem for `requirePdaEq` (Item #19)**:
    Extracts exact SHA-256 PDA digest equality PLUS preservation of all memory `≥ s.stackSp`
    (all account memory), `slot`, `cpiTrace`, and `stackSp = s.stackSp - 160`. -/
theorem requirePdaEq_ok_frame (spec : PdaSpec) (pdaAcc : AccountView) (err : UInt64) {s s' : SvmState}
    (hRoom : STACK_MEM_LO.toNat + 160 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAlign : s.stackSp.toNat % 8 = 0)
    (hSeedHi : s.stackSp.toNat ≤ spec.seed.toNat ∧ spec.seed.toNat + 32 ≤ 2 ^ 64)
    (hProgHi : s.stackSp.toNat ≤ spec.progId.toNat ∧ spec.progId.toNat + 32 ≤ 2 ^ 64)
    (hPdaHi : s.stackSp.toNat ≤ (AccountView.keyPtr pdaAcc).toNat ∧
              (AccountView.keyPtr pdaAcc).toNat + 32 ≤ 2 ^ 64)
    (hOk : requirePdaEq spec pdaAcc err s = .ok () s') :
    pubkeyToBytes (accKey s pdaAcc) =
      expectedPdaBytes spec.tag (readPubkey s spec.seed) (readPubkey s spec.progId) spec.bump ∧
    s'.slot = s.slot ∧ s'.cpiTrace = s.cpiTrace ∧ s'.stackSp = s.stackSp - 160 ∧
    ∀ x : Ptr, s.stackSp.toNat ≤ x.toNat → s'.mem x = s.mem x := by
  obtain ⟨sSha, hRun, hDig, hSlot, hTrace, hSp, hFrame⟩ :=
    requirePdaEq_exec spec pdaAcc err hRoom hAlign hSeedHi hProgHi hPdaHi
  rw [hRun] at hOk
  obtain ⟨hDec, rfl⟩ := (require_ok_iff ..).mp hOk
  exact ⟨by rw [← of_decide_eq_true hDec, hDig], hSlot, hTrace, hSp, hFrame⟩

end PdaSoundness

/-! ### 2. Item #11 Refinement: Optional Flag-Gated Trailing Account (`optAccountWhen`) -/

/-- Resolve an optional trailing account gated by a stored boolean `flag`:
    - When `flag = false`, returns `none` without inspecting the trail cursor.
    - When `flag = true`, requires `tc.count > 0` AND a non-duplicate account view marker
      (`ABI.nonDupMarker = 0xFF`) at `tc.start`, returning `some tc.start`. -/
@[inline] def optAccountWhen (flag : Bool) (tc : TrailCursor)
    (errMissing : UInt64 := Err.notEnoughAccountKeys)
    (errDup : UInt64 := Err.invalidAccountData) : SolanaM (Option AccountView) :=
  if !flag then pure none
  else do
    SolanaM.require (tc.count > 0) errMissing
    let dup ← rawLoadU8 tc.start
    SolanaM.require (dup == ABI.nonDupMarker) errDup
    pure (some tc.start)

theorem optAccountWhen_ok_iff (flag : Bool) (tc : TrailCursor) (errMissing errDup : UInt64)
    (res : Option AccountView) (s s' : SvmState) :
    optAccountWhen flag tc errMissing errDup s = .ok res s' ↔
      s' = s ∧ ((flag = false ∧ res = none) ∨
        (flag = true ∧ tc.count > 0 ∧ s.readU8 tc.start = ABI.nonDupMarker ∧ res = some tc.start)) := by
  cases flag with
  | false =>
    simp only [optAccountWhen, Bool.not_false, ↓reduceIte, Pure.pure, SolanaM.pure,
      SvmStep.ok.injEq, true_and, Bool.false_eq_true, false_and, or_false]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h2.symm, h1.symm⟩, fun ⟨h1, h2⟩ => ⟨h2.symm, h1.symm⟩⟩
  | true =>
    unfold optAccountWhen
    by_cases hPos : tc.count > 0
    · by_cases hDup : s.readU8 tc.start = ABI.nonDupMarker
      · simp only [Bool.not_true, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
          Bind.bind, SolanaM.bind, SolanaM.require, hPos, decide_true, rawLoadU8, hDup,
          beq_self_eq_true, Pure.pure, SolanaM.pure, SvmStep.ok.injEq, true_and, false_and, false_or]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h2.symm, h1.symm⟩, fun ⟨h1, h2⟩ => ⟨h2.symm, h1.symm⟩⟩
      · simp only [Bool.not_true, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
          Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.pure, hPos, decide_true, rawLoadU8,
          beq_false_of_ne hDup, SolanaM.fail, hDup, false_and, false_or, and_false, iff_false]
        rintro ⟨⟩
    · simp only [Bool.not_true, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
        Bind.bind, SolanaM.bind, SolanaM.require, hPos, decide_false, SolanaM.fail,
        false_and, false_or, and_false, iff_false]
      rintro ⟨⟩

/-- Resolve AND validate an optional flag-gated trailing account with check `chk`. -/
@[inline] def optAccountWhenCheck (flag : Bool) (tc : TrailCursor)
    (chk : AccountView → SolanaM Unit) (errMissing : UInt64 := Err.notEnoughAccountKeys)
    (errDup : UInt64 := Err.invalidAccountData) : SolanaM (Option AccountView) := do
  match (← optAccountWhen flag tc errMissing errDup) with
  | none => pure none
  | some acc =>
    chk acc
    pure (some acc)

theorem optAccountWhenCheck_ok_iff (flag : Bool) (tc : TrailCursor)
    (chk : AccountView → SolanaM Unit) (errMissing errDup : UInt64)
    (res : Option AccountView) (s s' : SvmState) :
    optAccountWhenCheck flag tc chk errMissing errDup s = .ok res s' ↔
      (flag = false ∧ res = none ∧ s' = s) ∨
      (flag = true ∧ tc.count > 0 ∧ s.readU8 tc.start = ABI.nonDupMarker ∧
        res = some tc.start ∧ chk tc.start s = .ok () s') := by
  unfold optAccountWhenCheck
  constructor
  · intro h
    rcases (bind_ok_iff ..).mp h with ⟨opt, s1, hOpt, hTail⟩
    obtain ⟨rfl, hCase⟩ := (optAccountWhen_ok_iff flag tc errMissing errDup opt s s1).mp hOpt
    rcases hCase with ⟨rfl, rfl⟩ | ⟨rfl, hPos, hDup, rfl⟩
    · obtain ⟨hR, rfl⟩ := (pure_ok_iff ..).mp hTail
      exact Or.inl ⟨rfl, hR, rfl⟩
    · rcases (bind_ok_iff ..).mp hTail with ⟨_, s2, hChk, hRet⟩
      obtain ⟨hR, rfl⟩ := (pure_ok_iff ..).mp hRet
      exact Or.inr ⟨rfl, hPos, hDup, hR, hChk⟩
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, hPos, hDup, rfl, hChk⟩)
    · have hOpt := (optAccountWhen_ok_iff false tc errMissing errDup none s' s').mpr
        ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
      simp [Bind.bind, SolanaM.bind, hOpt, Pure.pure, SolanaM.pure]
    · have hOpt := (optAccountWhen_ok_iff true tc errMissing errDup (some tc.start) s s).mpr
        ⟨rfl, Or.inr ⟨rfl, hPos, hDup, rfl⟩⟩
      simp [Bind.bind, SolanaM.bind, hOpt, hChk, Pure.pure, SolanaM.pure]

/-! ### 3. Item #12 Refinement: Named Before/After Balance-Delta Read Across CPI -/

/-- Read a `UInt64` word at byte offset `off` inside `acct` BEFORE and AFTER executing `cpi`,
    requiring `after >= before` and returning `(before, after, after - before)`. -/
@[inline] def cpiReadBeforeAfter (acct : AccountView) (off : UInt64)
    (cpi : SolanaM Unit) (errUnderflow : UInt64 := Err.insufficientFunds) :
    SolanaM (UInt64 × UInt64 × UInt64) := do
  let before ← loadU64 (AccountView.dataPtr acct) off
  cpi
  let after ← loadU64 (AccountView.dataPtr acct) off
  SolanaM.require (after >= before) errUnderflow
  pure (before, after, after - before)

/-- Measure the exact SPL / Token-2022 balance delta received by `vaultTokAcc` (offset 64)
    across a CPI call (RewardModule pattern). -/
@[inline] def balanceDeltaAcrossCpi (vaultTokAcc : AccountView) (cpi : SolanaM Unit)
    (errUnderflow : UInt64 := Err.insufficientFunds) : SolanaM UInt64 := do
  pure (← cpiReadBeforeAfter vaultTokAcc 64 cpi errUnderflow).2.2

theorem cpiReadBeforeAfter_ok_iff (acct : AccountView) (off : UInt64)
    (cpi : SolanaM Unit) (errUnderflow before after delta : UInt64) (s post : SvmState) :
    cpiReadBeforeAfter acct off cpi errUnderflow s = .ok (before, after, delta) post ↔
      cpi s = .ok () post ∧
      before = s.readU64 (AccountView.dataPtr acct + off) ∧
      after = post.readU64 (AccountView.dataPtr acct + off) ∧
      before ≤ after ∧ delta = after - before ∧ delta.toNat + before.toNat = after.toNat := by
  unfold cpiReadBeforeAfter
  constructor
  · intro h
    simp only [Bind.bind, SolanaM.bind, loadU64, rawLoadU64] at h
    cases hCpi : cpi s with
    | err _ _ => simp [hCpi] at h
    | ok u mid =>
      cases u
      simp only [hCpi] at h
      rcases (bind_ok_iff ..).mp h with ⟨_, s1, hReq, hRet⟩
      obtain ⟨hGe, rfl⟩ := (require_ok_iff ..).mp hReq
      obtain ⟨hEq, rfl⟩ := (pure_ok_iff ..).mp hRet
      have hLe : s.readU64 (AccountView.dataPtr acct + off) ≤
          post.readU64 (AccountView.dataPtr acct + off) := of_decide_eq_true hGe
      rcases Prod.mk.inj hEq with ⟨rfl, h2⟩
      rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl, rfl, hLe, rfl, by
        rw [UInt64.toNat_sub_of_le _ _ hLe]
        exact Nat.sub_add_cancel (UInt64.le_iff_toNat_le.mp hLe)⟩
  · rintro ⟨hCpi, rfl, rfl, hLe, rfl, _⟩
    simp [Bind.bind, SolanaM.bind, loadU64, rawLoadU64, hCpi, SolanaM.require,
      decide_eq_true hLe, Pure.pure, SolanaM.pure]

theorem balanceDeltaAcrossCpi_ok_iff (vaultTokAcc : AccountView) (cpi : SolanaM Unit)
    (errUnderflow delta : UInt64) (s post : SvmState) :
    balanceDeltaAcrossCpi vaultTokAcc cpi errUnderflow s = .ok delta post ↔
      cpi s = .ok () post ∧
      s.readU64 (AccountView.dataPtr vaultTokAcc + 64) ≤
        post.readU64 (AccountView.dataPtr vaultTokAcc + 64) ∧
      delta = post.readU64 (AccountView.dataPtr vaultTokAcc + 64) -
        s.readU64 (AccountView.dataPtr vaultTokAcc + 64) ∧
      delta.toNat + (s.readU64 (AccountView.dataPtr vaultTokAcc + 64)).toNat =
        (post.readU64 (AccountView.dataPtr vaultTokAcc + 64)).toNat := by
  unfold balanceDeltaAcrossCpi
  constructor
  · intro h
    rcases (bind_ok_iff ..).mp h with ⟨⟨b, a, d⟩, s1, hR, hRet⟩
    obtain ⟨hD, rfl⟩ := (pure_ok_iff ..).mp hRet
    obtain ⟨hCpi, rfl, rfl, hLe, rfl, hAdd⟩ :=
      (cpiReadBeforeAfter_ok_iff vaultTokAcc 64 cpi errUnderflow b a d s post).mp hR
    exact ⟨hCpi, hLe, hD, hD ▸ hAdd⟩
  · rintro ⟨hCpi, hLe, rfl, hAdd⟩
    have hR := (cpiReadBeforeAfter_ok_iff vaultTokAcc 64 cpi errUnderflow
      (s.readU64 (AccountView.dataPtr vaultTokAcc + 64))
      (post.readU64 (AccountView.dataPtr vaultTokAcc + 64))
      (post.readU64 (AccountView.dataPtr vaultTokAcc + 64) -
        s.readU64 (AccountView.dataPtr vaultTokAcc + 64)) s post).mpr
      ⟨hCpi, rfl, rfl, hLe, rfl, hAdd⟩
    simp [Bind.bind, SolanaM.bind, hR, Pure.pure, SolanaM.pure]

/-- Direct Token-2022 bridge: when a CPI executes zero-fee `token2022CpiHandler` `TransferChecked`
    into `vaultTokAcc` (`dst.dataPtr = AccountView.dataPtr vaultTokAcc`), the measured
    `balanceDeltaAcrossCpi` equals the exact transferred `amount`! -/
theorem balanceDeltaAcrossCpi_eq_token2022_transferChecked
    (vaultTokAcc : AccountView) (cpi : SolanaM Unit) (errUnderflow delta : UInt64)
    {s post : SvmState} {inv : CpiInvocation} {src mint dst auth : CpiAccountInfo}
    (hDstPtr : dst.dataPtr = AccountView.dataPtr vaultTokAcc)
    (h22 : isToken2022Inv s.mem inv) (hOp : s.mem inv.dataPtr = 12)
    (hInfos : inv.infos = [src, mint, dst, auth])
    (hDist : memEq32 s.mem src.keyPtr dst.keyPtr = false)
    (hFeeZero : Token2022Cpi.transferFee s.mem inv mint (memReadU64 s.mem (inv.dataPtr + 1)) = 0)
    (hTokOk : token2022CpiHandler s.mem inv = (0, post.mem))
    (hRun : balanceDeltaAcrossCpi vaultTokAcc cpi errUnderflow s = .ok delta post) :
    delta = memReadU64 s.mem (inv.dataPtr + 1) := by
  obtain ⟨_, _, _, hAdd⟩ := (balanceDeltaAcrossCpi_ok_iff ..).mp hRun
  obtain ⟨_, _, _, _, _, hDstBal, _, _, _⟩ :=
    token2022_transferChecked_exact_delta h22 hOp hInfos hDist hFeeZero hTokOk
  rw [hDstPtr] at hDstBal
  rw [← memReadU64_eq_readU64 s, ← memReadU64_eq_readU64 post] at hAdd
  exact UInt64.toNat_inj.mp (by omega)

end LeanSVM.Verify.DslPdaAndDelta
