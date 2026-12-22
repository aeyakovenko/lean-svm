import LeanSVM.Verify.DslPdaAndDelta
import LeanSVM.Verify.VerifiedCpiHandler
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.DslPdaQueryCore

Core pure specification and stack-lowering soundness for declarative PDA checks (`lean-svm#128` `#19`):
- `pdaMatchesBytes`: pure deterministic `Pubkey::create_program_address` (`Sha256.hash` + `Ed25519.isOffCurveBytes`).
- `PdaSeedSpec`: 4B LE tag + up to two optional `Query.Key` pubkeys + 1B bump + program ID `Query.Key`.
- `requirePdaMatches` & `requirePdaMatches_exec`: 0-heap (`112B` stack) lowering via `sol_create_program_address`
  with exact `.ok` / `.err` reduction, `MemStackOr` framing, and full metadata preservation.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslPdaQuery

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward TxCommitFrame

/-! ### 1. Pure Deterministic PDA Specification (`pdaMatchesBytes`) -/

def flattenSeedBytes (seeds : List ByteArray) : List UInt8 :=
  seeds.foldr (fun ba acc => ba.data.toList ++ acc) []

/-- Pure `Pubkey::create_program_address` predicate (`Sha256.hash` + `Ed25519.isOffCurveBytes`).
    Irreducible, so that the unifier does not evaluate the hash when it compares two checks on concrete keys. -/
@[irreducible] def pdaMatchesBytes (seeds : List ByteArray) (pid : Pubkey) (expected : Pubkey) : Bool :=
  let digest := Sha256.hash (flattenSeedBytes seeds ++ pubkeyToBytes pid ++ pdaMarkerBytes)
  (digest == pubkeyToBytes expected) && Ed25519.isOffCurveBytes digest

theorem pdaMatchesBytes_eq_true_iff (seeds : List ByteArray) (pid expected : Pubkey) :
    pdaMatchesBytes seeds pid expected = true ↔
      Sha256.hash (flattenSeedBytes seeds ++ pubkeyToBytes pid ++ pdaMarkerBytes) =
        pubkeyToBytes expected ∧ Ed25519.isOffCurveBytes (pubkeyToBytes expected) = true := by
  unfold pdaMatchesBytes
  simp only [Bool.and_eq_true, beq_iff_eq]
  exact ⟨fun ⟨hDig, hOff⟩ => ⟨hDig, hDig ▸ hOff⟩, fun ⟨hDig, hOff⟩ => ⟨hDig, hDig.symm ▸ hOff⟩⟩

theorem pdaMatchesBytes_eq_false_iff (seeds : List ByteArray) (pid expected : Pubkey) :
    pdaMatchesBytes seeds pid expected = false ↔
      ¬ (Sha256.hash (flattenSeedBytes seeds ++ pubkeyToBytes pid ++ pdaMarkerBytes) =
          pubkeyToBytes expected ∧ Ed25519.isOffCurveBytes (pubkeyToBytes expected) = true) := by
  rw [← pdaMatchesBytes_eq_true_iff]
  cases pdaMatchesBytes seeds pid expected
  · simp
  · simp

theorem pdaMatchesBytes_iff_cryptoPda (seeds : List ByteArray) (pid expected : Pubkey) :
    pdaMatchesBytes seeds pid expected = true ↔
      createProgramAddressBytes (flattenSeedBytes seeds) pid = pubkeyToBytes expected ∧
      ConcreteIsOffCurvePda expected := by
  rw [pdaMatchesBytes_eq_true_iff, createProgramAddressBytes, sha256_eq_leanSvm_hash,
    concreteIsOffCurvePda_iff_isOffCurveBytes]

/-! ### 2. Declarative `PdaSeedSpec` & `requirePdaMatches` -/

structure PdaSeedSpec (ι : Type) where
  tag   : UInt32
  seed1 : Option (Query.Key ι) := none
  seed2 : Option (Query.Key ι) := none
  bump  : UInt8
  prog  : Query.Key ι := .program

namespace PdaSeedSpec
variable {ι : Type}

def seedList (spec : PdaSeedSpec ι) (x : Query.Inputs ι) : List ByteArray :=
  [ByteArray.mk (u32ToLeBytes spec.tag).toArray] ++
  (match spec.seed1 with | none => [] | some k => [ByteArray.mk (pubkeyToBytes (k.get x)).toArray]) ++
  (match spec.seed2 with | none => [] | some k => [ByteArray.mk (pubkeyToBytes (k.get x)).toArray]) ++
  [ByteArray.mk #[spec.bump]]

def flatBytes (spec : PdaSeedSpec ι) (x : Query.Inputs ι) : List UInt8 :=
  u32ToLeBytes spec.tag ++
  (match spec.seed1 with | none => [] | some k => pubkeyToBytes (k.get x)) ++
  (match spec.seed2 with | none => [] | some k => pubkeyToBytes (k.get x)) ++
  [spec.bump]

theorem flattenSeedBytes_seedList (spec : PdaSeedSpec ι) (x : Query.Inputs ι) :
    flattenSeedBytes (spec.seedList x) = spec.flatBytes x := by
  unfold seedList flatBytes flattenSeedBytes
  cases spec.seed1 with
  | none =>
    cases spec.seed2 with
    | none => simp
    | some _ => simp [List.append_assoc]
  | some _ =>
    cases spec.seed2 with
    | none => simp [List.append_assoc]
    | some _ => simp [List.append_assoc]

def fits (spec : PdaSeedSpec ι) (x : Query.Inputs ι) : Prop :=
  spec.prog.fits x ∧ (match spec.seed1 with | none => True | some k => k.fits x) ∧
  (match spec.seed2 with | none => True | some k => k.fits x)

def ptrsAbove (spec : PdaSeedSpec ι) (p : Query.Cursor ι) (sp : UInt64) : Prop :=
  (sp.toNat ≤ (spec.prog.ptr p).toNat ∧ (spec.prog.ptr p).toNat + 32 ≤ 2 ^ 64) ∧
  (match spec.seed1 with | none => True | some k => sp.toNat ≤ (k.ptr p).toNat ∧ (k.ptr p).toNat + 32 ≤ 2 ^ 64) ∧
  (match spec.seed2 with | none => True | some k => sp.toNat ≤ (k.ptr p).toNat ∧ (k.ptr p).toNat + 32 ≤ 2 ^ 64)

end PdaSeedSpec

/-- Stack-only (`0B` heap, `112B` stack) `SolanaM` lowering via `sol_create_program_address`. -/
@[inline] def requirePdaMatches {ι : Type} (spec : PdaSeedSpec ι) (expected : Query.Key ι)
    (p : Query.Cursor ι) (err : UInt64 := Err.invalidSeeds) : SolanaM Unit := do
  let buf ← stackAlloc 112
  storeU64 buf 0 (buf + 96)
  storeU64 buf 8 4
  let (s1Ptr, s1Len) : Ptr × UInt64 := match spec.seed1 with | none => (buf + 96, 0) | some k => (k.ptr p, 32)
  storeU64 buf 16 s1Ptr
  storeU64 buf 24 s1Len
  let (s2Ptr, s2Len) : Ptr × UInt64 := match spec.seed2 with | none => (buf + 96, 0) | some k => (k.ptr p, 32)
  storeU64 buf 32 s2Ptr
  storeU64 buf 40 s2Len
  storeU64 buf 48 (buf + 100)
  storeU64 buf 56 1
  storeU32 buf 96 spec.tag
  storeU8 buf 100 spec.bump
  let rc ← LeanSVM.createProgramAddress buf 4 (spec.prog.ptr p) (buf + 64)
  SolanaM.require (rc == 0) err
  let eq ← pubkeyEq (buf + 64) (expected.ptr p)
  SolanaM.require eq err

/-! ### 3. Exact Execution Reduction & `MemStackOr` Soundness -/

/-- Metadata preserved across pure stack operations and `sol_create_program_address`. -/
def SameMeta (s s' : SvmState) : Prop :=
  s'.slot = s.slot ∧ s'.unixTimestamp = s.unixTimestamp ∧ s'.epoch = s.epoch ∧
  s'.cpiTrace = s.cpiTrace ∧ s'.callerProgramId = s.callerProgramId ∧ s'.cpiHandler = s.cpiHandler

theorem SameMeta.trans {a b c : SvmState} (h1 : SameMeta a b) (h2 : SameMeta b c) : SameMeta a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
    h2.2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.2.1.trans h1.2.2.2.2.1, h2.2.2.2.2.2.trans h1.2.2.2.2.2⟩

private theorem ne_of_toNat_ne {a b : UInt64} (h : a.toNat ≠ b.toNat) : a ≠ b :=
  fun e => h (congrArg UInt64.toNat e)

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

private theorem memReadBytes_4_writeU32_same (s : SvmState) (a : UInt64) (v : UInt32)
    (hNW : a.toNat + 4 ≤ 2 ^ 64) : memReadBytes (s.writeU32 a v).mem a 4 = u32ToLeBytes v := by
  have h1 : (a + 1).toNat = a.toNat + 1 := u64_add_ofNat_toNat_noWrap (k := 1) (by omega)
  have h2 : (a + 2).toNat = a.toNat + 2 := u64_add_ofNat_toNat_noWrap (k := 2) (by omega)
  have h11 : (a + 1 + 1).toNat = a.toNat + 2 := by
    simpa [h1] using u64_add_ofNat_toNat_noWrap (a := a + 1) (k := 1) (by omega)
  have hp2 : a + 1 + 1 = a + 2 := UInt64.toNat_inj.mp (h11.trans h2.symm)
  have h21 : (a + 2 + 1).toNat = a.toNat + 3 := by
    simpa [h2] using u64_add_ofNat_toNat_noWrap (a := a + 2) (k := 1) (by omega)
  have hb0 : v.toUInt16.toUInt8 = v.toUInt8 := UInt8.toNat_inj.mp (by simp [UInt32.toNat_toUInt8])
  have hb2 : (v >>> 16).toUInt16.toUInt8 = (v >>> 16).toUInt8 :=
    UInt8.toNat_inj.mp (by simp [UInt32.toNat_toUInt8])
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

private theorem writeU32_out (s : SvmState) (a x : UInt64) (v : UInt32) (hNW : a.toNat + 4 ≤ 2 ^ 64)
    (hOut : x.toNat < a.toNat ∨ a.toNat + 4 ≤ x.toNat) : (s.writeU32 a v).mem x = s.mem x :=
  mem_writeU32_outside s a x v hNW fun hIn => by
    unfold inSpan at hIn
    have : (4 : UInt64).toNat = 4 := rfl
    omega

private theorem writeU64_out (s : SvmState) (a x v : UInt64) (hNW : a.toNat + 8 ≤ 2 ^ 64)
    (hOut : x.toNat < a.toNat ∨ a.toNat + 8 ≤ x.toNat) : (s.writeU64 a v).mem x = s.mem x :=
  mem_writeU64_outside_span s a x v hNW fun hIn => by
    unfold inSpan at hIn
    have : (8 : UInt64).toNat = 8 := rfl
    omega

private theorem readU64_congr {s₁ s₂ : SvmState} {p : Ptr} (hNW : p.toNat + 8 ≤ 2 ^ 64)
    (hEq : ∀ x : Ptr, p.toNat ≤ x.toNat → x.toNat < p.toNat + 8 → s₁.mem x = s₂.mem x) :
    s₁.readU64 p = s₂.readU64 p := by
  apply u64ToLeBytes_injective
  rw [← memReadU64_eq_readU64, ← memReadU64_eq_readU64,
    ← memReadBytes_8_eq_u64ToLeBytes, ← memReadBytes_8_eq_u64ToLeBytes]
  refine memReadBytes_congr 8 fun i hi => ?_
  have hpi := u64_add_ofNat_toNat_noWrap (a := p) (k := i) (by omega)
  exact hEq (p + UInt64.ofNat i) (by omega) (by omega)

private theorem readPubkey_congr {s₁ s₂ : SvmState} {p : Ptr} (hNW : p.toNat + 32 ≤ 2 ^ 64)
    (hEq : ∀ x : Ptr, p.toNat ≤ x.toNat → x.toNat < p.toNat + 32 → s₁.mem x = s₂.mem x) :
    readPubkey s₁ p = readPubkey s₂ p := by
  apply pubkeyToBytes_injective
  rw [← memReadBytes_32_eq_pubkeyToBytes, ← memReadBytes_32_eq_pubkeyToBytes]
  refine memReadBytes_congr 32 fun i hi => ?_
  have hpi := u64_add_ofNat_toNat_noWrap (a := p) (k := i) (by omega)
  exact hEq (p + UInt64.ofNat i) (by omega) (by omega)

private def writeU64Table (buf : Ptr) : Nat → List UInt64 → SvmState → SvmState
  | _, [], s => s
  | off, v :: rest, s => writeU64Table buf (off + 8) rest (s.writeU64 (buf + UInt64.ofNat off) v)

private theorem writeU64Table_meta (buf : Ptr) :
    ∀ (off : Nat) (vs : List UInt64) (s : SvmState),
      (writeU64Table buf off vs s).stackSp = s.stackSp ∧ SameMeta s (writeU64Table buf off vs s)
  | _, [], _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | off, _ :: rest, _ => writeU64Table_meta buf (off + 8) rest _

private theorem writeU64Table_out (buf : Ptr) :
    ∀ (off : Nat) (vs : List UInt64) (s : SvmState) (x : Ptr),
      buf.toNat + off + 8 * vs.length ≤ 2 ^ 64 →
      (x.toNat < buf.toNat + off ∨ buf.toNat + off + 8 * vs.length ≤ x.toNat) →
      (writeU64Table buf off vs s).mem x = s.mem x
  | _, [], _, _, _, _ => rfl
  | off, v :: rest, s, x, hNW, hOut => by
    simp only [writeU64Table, List.length_cons] at hNW hOut ⊢
    have hOff := u64_add_ofNat_toNat_noWrap (a := buf) (k := off) (by omega)
    rw [writeU64Table_out buf (off + 8) rest _ x (by omega) (by omega),
      writeU64_out s (buf + UInt64.ofNat off) x v (by omega) (by omega)]

private theorem writeU64Table_get (buf : Ptr) :
    ∀ (off : Nat) (vs : List UInt64) (s : SvmState) (i : Nat) (hi : i < vs.length),
      buf.toNat + off + 8 * vs.length ≤ 2 ^ 64 →
      (writeU64Table buf off vs s).readU64 (buf + UInt64.ofNat (off + 8 * i)) = vs[i]
  | off, v :: rest, s, 0, _, hNW => by
    simp only [writeU64Table, List.length_cons, Nat.mul_zero, Nat.add_zero, List.getElem_cons_zero] at hNW ⊢
    have hOff := u64_add_ofNat_toNat_noWrap (a := buf) (k := off) (by omega)
    rw [readU64_congr (by omega) fun x _ hx2 =>
        writeU64Table_out buf (off + 8) rest _ x (by omega) (Or.inl (by omega)),
      SvmState.readU64_writeU64_same]
  | off, _ :: rest, s, i + 1, hi, hNW => by
    simp only [writeU64Table, List.length_cons, List.getElem_cons_succ] at hNW hi ⊢
    rw [show off + 8 * (i + 1) = off + 8 + 8 * i from by omega]
    exact writeU64Table_get buf (off + 8) rest _ i (Nat.lt_of_succ_lt_succ hi) (by omega)

private theorem writeU8_meta (s : SvmState) (a : UInt64) (v : UInt8) :
    (s.writeU8 a v).stackSp = s.stackSp ∧ SameMeta s (s.writeU8 a v) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem writeU32_meta (s : SvmState) (a : UInt64) (v : UInt32) :
    (s.writeU32 a v).stackSp = s.stackSp ∧ SameMeta s (s.writeU32 a v) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem writeBytes_meta (s : SvmState) (p : UInt64) (bs : List UInt8) :
    (s.writeBytes p bs).stackSp = s.stackSp ∧ SameMeta s (s.writeBytes p bs) := by
  induction bs generalizing s p with
  | nil => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | cons _ _ ih => exact ih _ _

private theorem sysCreateProgramAddress_ok_meta {a b c d rc : UInt64} {s s' : SvmState}
    (h : sysCreateProgramAddress a b c d s = .ok rc s') : s'.stackSp = s.stackSp ∧ SameMeta s s' := by
  unfold sysCreateProgramAddress at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases hDec : decodeSignerSeedGroup s.mem a b.toNat with
      | none =>
        rw [hDec] at h
        cases h
      | some bs =>
        rw [hDec] at h
        dsimp only at h
        generalize Sha256.hash (bs ++ s.readBytes c 32 ++ pdaMarkerBytes) = dig at h
        cases hOff : Ed25519.isOffCurveBytes dig with
        | false =>
          rw [hOff] at h
          cases h
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        | true =>
          rw [hOff] at h
          cases hAddr : (d == 0) with
          | true =>
            rw [hAddr] at h
            cases h
          | false =>
            rw [hAddr] at h
            cases h
            exact writeBytes_meta s d dig

/-- Single-source execution reduction for `requirePdaMatches`: exact `.ok`/`.err` semantics
    for BOTH off-curve matches and on-curve/spoofed rejections, with full `MemStackOr` + metadata. -/
theorem requirePdaMatches_exec {ι : Type} {l : Nat} (spec : PdaSeedSpec ι) (expected : Query.Key ι)
    (err : UInt64) {x : Query.Inputs ι} {p : Query.Cursor ι} {s : SvmState}
    (hDec : Query.Decodes l x p s) (hFits : spec.fits x ∧ expected.fits x)
    (hRoom : STACK_MEM_LO.toNat + 112 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAlign : s.stackSp.toNat % 8 = 0)
    (hPtrs : spec.ptrsAbove p s.stackSp ∧
      s.stackSp.toNat ≤ (expected.ptr p).toNat ∧ (expected.ptr p).toNat + 32 ≤ 2 ^ 64) :
    let matched := pdaMatchesBytes (spec.seedList x) (spec.prog.get x) (expected.get x)
    ∃ s' : SvmState,
      requirePdaMatches spec expected p err s = (if matched then .ok () s' else .err err s') ∧
      MemStackOr s s' (fun _ => False) ∧ SameMeta s s' ∧ s'.stackSp = s.stackSp - 112 ∧
      ∀ a : Ptr, s.stackSp.toNat ≤ a.toNat → s'.mem a = s.mem a := by
  dsimp only
  have hSpLo : 112 ≤ s.stackSp.toNat := Nat.le_trans (Nat.le_add_left 112 STACK_MEM_LO.toNat) hRoom.1
  have hSpLt : s.stackSp.toNat < 2 ^ 64 := s.stackSp.toNat_lt
  obtain ⟨buf, hBufEq⟩ : ∃ b : UInt64, b = s.stackSp - 112 := ⟨_, rfl⟩
  have hBufNat : buf.toNat = s.stackSp.toNat - 112 :=
    hBufEq ▸ UInt64.toNat_sub_of_le s.stackSp 112 (UInt64.le_iff_toNat_le.mpr hSpLo)
  have h64 : (buf + 64).toNat = buf.toNat + 64 := u64_add_ofNat_toNat_noWrap (k := 64) (by omega)
  have h96 : (buf + 96).toNat = buf.toNat + 96 := u64_add_ofNat_toNat_noWrap (k := 96) (by omega)
  have h100 : (buf + 100).toNat = buf.toNat + 100 := u64_add_ofNat_toNat_noWrap (k := 100) (by omega)
  have hStackLoPos : 0 < STACK_MEM_LO.toNat := by decide
  have hZero : (0 : UInt64).toNat = 0 := rfl
  have hBufNe0 : buf ≠ 0 := ne_of_toNat_ne (by omega)
  have h64Ne0 : buf + 64 ≠ 0 := ne_of_toNat_ne (by omega)
  have h96Ne0 : buf + 96 ≠ 0 := ne_of_toNat_ne (by omega)
  have h100Ne0 : buf + 100 ≠ 0 := ne_of_toNat_ne (by omega)
  have hProgPos := hPtrs.1.1.1
  have hProgNe0 : spec.prog.ptr p ≠ 0 := ne_of_toNat_ne (by omega)
  let s1Pair : Ptr × UInt64 := match spec.seed1 with | none => (buf + 96, 0) | some k => (k.ptr p, 32)
  let s2Pair : Ptr × UInt64 := match spec.seed2 with | none => (buf + 96, 0) | some k => (k.ptr p, 32)
  let descs : List UInt64 := [buf + 96, 4, s1Pair.1, s1Pair.2, s2Pair.1, s2Pair.2, buf + 100, 1]
  obtain ⟨sA, hsA⟩ : ∃ t : SvmState, t = { s with stackSp := buf } := ⟨_, rfl⟩
  obtain ⟨sTab, hsTab⟩ : ∃ t : SvmState, t = writeU64Table buf 0 descs sA := ⟨_, rfl⟩
  obtain ⟨sTag, hsTag⟩ : ∃ t : SvmState, t = sTab.writeU32 (buf + 96) spec.tag := ⟨_, rfl⟩
  obtain ⟨sPre, hsPre⟩ : ∃ t : SvmState, t = sTag.writeU8 (buf + 100) spec.bump := ⟨_, rfl⟩
  have hPreMeta : sPre.stackSp = buf ∧ SameMeta s sPre := by
    have hmA : sA.stackSp = buf ∧ SameMeta s sA := by
      rw [hsA]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hmTab : sTab.stackSp = sA.stackSp ∧ SameMeta sA sTab := hsTab ▸ writeU64Table_meta buf 0 descs sA
    have hmTag : sTag.stackSp = sTab.stackSp ∧ SameMeta sTab sTag := hsTag ▸ writeU32_meta sTab (buf + 96) spec.tag
    have hmPre : sPre.stackSp = sTag.stackSp ∧ SameMeta sTag sPre := hsPre ▸ writeU8_meta sTag (buf + 100) spec.bump
    exact ⟨hmPre.1.trans (hmTag.1.trans (hmTab.1.trans hmA.1)),
      hmA.2.trans (hmTab.2.trans (hmTag.2.trans hmPre.2))⟩
  have hNWTab : buf.toNat + 0 + 8 * descs.length ≤ 2 ^ 64 := by
    simp only [descs, List.length_cons, List.length_nil]
    omega
  have hNW96 : (buf + 96).toNat + 4 ≤ 2 ^ 64 := by omega
  have hNW64 : (buf + 64).toNat + 32 ≤ 2 ^ 64 := by omega
  have hPreAbove : ∀ a : Ptr, s.stackSp.toNat ≤ a.toNat → sPre.mem a = s.mem a := fun a ha => by
    have hOutTab : a.toNat < buf.toNat + 0 ∨ buf.toNat + 0 + 8 * descs.length ≤ a.toNat := by
      simp only [descs, List.length_cons, List.length_nil]
      exact Or.inr (by omega)
    have hm1 : sPre.mem a = sTag.mem a := by
      simp [hsPre, SvmState.writeU8, ne_of_toNat_ne (a := a) (b := buf + 100) (by omega)]
    have hm2 : sTag.mem a = sTab.mem a := hsTag ▸ writeU32_out sTab (buf + 96) a spec.tag hNW96 (Or.inr (by omega))
    have hm3 : sTab.mem a = s.mem a := by rw [hsTab, writeU64Table_out buf 0 descs sA a hNWTab hOutTab, hsA]
    exact hm1.trans (hm2.trans hm3)
  have hPreDesc : ∀ (i : Nat) (hi : i < 8),
      memReadU64 sPre.mem (buf + UInt64.ofNat (8 * i)) = descs[i] := fun i hi => by
    rw [memReadU64_eq_readU64]
    have hbk := u64_add_ofNat_toNat_noWrap (a := buf) (k := 8 * i) (by omega)
    have hEq : sPre.readU64 (buf + UInt64.ofNat (8 * i)) = sTab.readU64 (buf + UInt64.ofNat (8 * i)) :=
      readU64_congr (by omega) fun a ha1 ha2 => by
        have hm1 : sPre.mem a = sTag.mem a := by
          simp [hsPre, SvmState.writeU8, ne_of_toNat_ne (a := a) (b := buf + 100) (by omega)]
        exact hm1.trans (hsTag ▸ writeU32_out sTab (buf + 96) a spec.tag hNW96 (Or.inl (by omega)))
    rw [hEq, hsTab]
    simpa [Nat.zero_add] using writeU64Table_get buf 0 descs sA i hi hNWTab
  have hTagBytes : memReadBytes sPre.mem (buf + 96) 4 = u32ToLeBytes spec.tag := by
    rw [← memReadBytes_4_writeU32_same sTab (buf + 96) spec.tag hNW96]
    refine memReadBytes_congr 4 fun i hi => ?_
    have hbi := u64_add_ofNat_toNat_noWrap (a := buf + 96) (k := i) (by omega)
    simp [hsPre, SvmState.writeU8, ne_of_toNat_ne (a := buf + 96 + UInt64.ofNat i) (b := buf + 100) (by omega), hsTag]
  have hBumpBytes : memReadBytes sPre.mem (buf + 100) 1 = [spec.bump] := by simp [memReadBytes, hsPre, SvmState.writeU8]
  have hOptSeed : ∀ (ok : Option (Query.Key ι)),
      (match ok with | none => True | some k => k.fits x) →
      (match ok with | none => True | some k => s.stackSp.toNat ≤ (k.ptr p).toNat ∧ (k.ptr p).toNat + 32 ≤ 2 ^ 64) →
      let pair : Ptr × UInt64 := match ok with | none => (buf + 96, 0) | some k => (k.ptr p, 32)
      (pair.2 > MAX_PDA_SEED_LEN || (pair.2 != 0 && pair.1 == 0)) = false ∧
      memReadBytes sPre.mem pair.1 pair.2.toNat =
        (match ok with | none => [] | some k => pubkeyToBytes (k.get x)) := fun ok hOkF hOkP => by
    cases ok with
    | none => exact ⟨by simp [MAX_PDA_SEED_LEN], rfl⟩
    | some k =>
      have hkLo := hOkP.1
      have hkNe0 : k.ptr p ≠ 0 := ne_of_toNat_ne (by omega)
      refine ⟨by simp [MAX_PDA_SEED_LEN, hkNe0], ?_⟩
      change memReadBytes sPre.mem (k.ptr p) 32 = pubkeyToBytes (k.get x)
      rw [memReadBytes_32_eq_pubkeyToBytes,
        readPubkey_congr hOkP.2 fun a ha1 _ => hPreAbove a (Nat.le_trans hOkP.1 ha1), hDec.key k hOkF]
  obtain ⟨hS1Ok, hS1Bytes⟩ := hOptSeed spec.seed1 hFits.1.2.1 hPtrs.1.2.1
  obtain ⟨hS2Ok, hS2Bytes⟩ := hOptSeed spec.seed2 hFits.1.2.2 hPtrs.1.2.2
  have hDecodeSeeds : decodeSignerSeedGroup sPre.mem buf 4 = some (spec.flatBytes x) := by
    have hD0 : memReadU64 sPre.mem buf = buf + 96 := by
      have h0 := hPreDesc 0 (by decide)
      rwa [show (8 * 0 : Nat) = 0 from rfl, show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at h0
    simp only [decodeSignerSeedGroup, u64_add_assoc,
      show (16 : UInt64) + 8 = 24 from rfl, show (16 : UInt64) + 16 = 32 from rfl,
      show (32 : UInt64) + 8 = 40 from rfl, show (32 : UInt64) + 16 = 48 from rfl,
      show (48 : UInt64) + 8 = 56 from rfl, hD0,
      show memReadU64 sPre.mem (buf + 8) = 4 from hPreDesc 1 (by decide),
      show memReadU64 sPre.mem (buf + 16) = s1Pair.1 from hPreDesc 2 (by decide),
      show memReadU64 sPre.mem (buf + 24) = s1Pair.2 from hPreDesc 3 (by decide),
      show memReadU64 sPre.mem (buf + 32) = s2Pair.1 from hPreDesc 4 (by decide),
      show memReadU64 sPre.mem (buf + 40) = s2Pair.2 from hPreDesc 5 (by decide),
      show memReadU64 sPre.mem (buf + 48) = buf + 100 from hPreDesc 6 (by decide),
      show memReadU64 sPre.mem (buf + 56) = 1 from hPreDesc 7 (by decide),
      s1Pair, s2Pair, hS1Ok, hS2Ok, hTagBytes, hS1Bytes, hS2Bytes, hBumpBytes,
      show ((4 : UInt64) > MAX_PDA_SEED_LEN || ((4 : UInt64) != 0 && buf + 96 == 0)) = false from by
        simp [MAX_PDA_SEED_LEN, h96Ne0],
      show ((1 : UInt64) > MAX_PDA_SEED_LEN || ((1 : UInt64) != 0 && buf + 100 == 0)) = false from by
        simp [MAX_PDA_SEED_LEN, h100Ne0],
      Bool.false_eq_true, ↓reduceIte,
      show (4 : UInt64).toNat = 4 from rfl, show (1 : UInt64).toNat = 1 from rfl,
      List.append_nil, List.append_assoc, PdaSeedSpec.flatBytes]
  have hProgBytes : sPre.readBytes (spec.prog.ptr p) 32 = pubkeyToBytes (spec.prog.get x) := by
    rw [SvmState.readBytes_eq_memReadBytes, memReadBytes_32_eq_pubkeyToBytes,
      readPubkey_congr hPtrs.1.1.2 fun a ha1 _ => hPreAbove a (Nat.le_trans hPtrs.1.1.1 ha1),
      hDec.key spec.prog hFits.1.1]
  have hAlloc : stackAlloc 112 s = .ok buf sA := by
    rw [hsA, hBufEq]
    rfl
  have hRunPre : requirePdaMatches spec expected p err s =
      (LeanSVM.createProgramAddress buf 4 (spec.prog.ptr p) (buf + 64) >>= fun rc =>
        SolanaM.require (rc == 0) err >>= fun _ =>
          pubkeyEq (buf + 64) (expected.ptr p) >>= fun eq => SolanaM.require eq err) sPre := by
    unfold requirePdaMatches
    simp only [Bind.bind, SolanaM.bind, hAlloc, storeU64, storeU32, storeU8,
      rawStoreU64, rawStoreU32, rawStoreU8]
    change (LeanSVM.createProgramAddress buf 4 (spec.prog.ptr p) (buf + 64) >>= fun rc =>
      SolanaM.require (rc == 0) err >>= fun _ =>
        pubkeyEq (buf + 64) (expected.ptr p) >>= fun eq => SolanaM.require eq err)
      (((writeU64Table buf 0 descs sA).writeU32 (buf + 96) spec.tag).writeU8 (buf + 100) spec.bump) = _
    rw [← hsTab, ← hsTag, ← hsPre]
    rfl
  let digest := Sha256.hash (spec.flatBytes x ++ pubkeyToBytes (spec.prog.get x) ++ pdaMarkerBytes)
  have hCpaSpec := (sysCreateProgramAddress_spec buf 4 (spec.prog.ptr p) (buf + 64) sPre).2
    (spec.flatBytes x) hProgNe0 (by decide) (Or.inr ⟨hBufNe0, by omega⟩) hDecodeSeeds
  dsimp only at hCpaSpec
  rw [hProgBytes] at hCpaSpec
  have hMatchEq : pdaMatchesBytes (spec.seedList x) (spec.prog.get x) (expected.get x) =
      ((digest == pubkeyToBytes (expected.get x)) && Ed25519.isOffCurveBytes digest) := by
    unfold pdaMatchesBytes
    rw [spec.flattenSeedBytes_seedList]
  have hFrameOf : ∀ {t : SvmState}, (∀ a : Ptr, s.stackSp.toNat ≤ a.toNat → t.mem a = s.mem a) →
      MemStackOr s t (fun _ => False) := fun hAb a hNot =>
    hAb a (Nat.le_trans hRoom.2 (Nat.le_of_not_lt fun hLt => hNot (Or.inl hLt)))
  cases hOff : Ed25519.isOffCurveBytes digest with
  | false =>
    have hCpaRun : LeanSVM.createProgramAddress buf 4 (spec.prog.ptr p) (buf + 64) sPre = .ok 1 sPre :=
      hCpaSpec.1 hOff
    refine ⟨sPre, ?_, hFrameOf hPreAbove, hPreMeta.2, hPreMeta.1.trans hBufEq, hPreAbove⟩
    rw [hMatchEq, hOff, Bool.and_false, hRunPre]
    simp only [Bind.bind, SolanaM.bind, hCpaRun, SolanaM.require, SolanaM.fail,
      show ((1 : UInt64) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  | true =>
    obtain ⟨sCpa, hCpaRun, hCpaDig, hCpaFrame⟩ := hCpaSpec.2 hOff h64Ne0 hNW64
    have hCpaMeta := sysCreateProgramAddress_ok_meta hCpaRun
    have hCpaAbove : ∀ a : Ptr, s.stackSp.toNat ≤ a.toNat → sCpa.mem a = s.mem a := fun a ha =>
      (hCpaFrame a (Or.inr (by omega))).trans (hPreAbove a ha)
    have hExpKey : readPubkey sCpa (expected.ptr p) = expected.get x := by
      rw [readPubkey_congr hPtrs.2.2 fun a ha1 _ => hCpaAbove a (Nat.le_trans hPtrs.2.1 ha1),
        hDec.key expected hFits.2]
    have hDigBytes : pubkeyToBytes (readPubkey sCpa (buf + 64)) = digest := by
      rw [← memReadBytes_32_eq_pubkeyToBytes, ← SvmState.readBytes_eq_memReadBytes, hCpaDig]
    have hEqBool : decide (readPubkey sCpa (buf + 64) = expected.get x) =
        (digest == pubkeyToBytes (expected.get x)) := by
      cases hB : (digest == pubkeyToBytes (expected.get x)) with
      | true => rw [decide_eq_true (pubkeyToBytes_injective (hDigBytes.trans (beq_iff_eq.mp hB)))]
      | false =>
        refine decide_eq_false fun hEq => ?_
        have hBytesEq : digest = pubkeyToBytes (expected.get x) := hDigBytes.symm.trans (congrArg pubkeyToBytes hEq)
        rw [hBytesEq, beq_self_eq_true] at hB
        cases hB
    have hPe : pubkeyEq (buf + 64) (expected.ptr p) sCpa = .ok (digest == pubkeyToBytes (expected.get x)) sCpa := by
      rw [← hEqBool]
      exact (pubkeyEq_ok_iff ..).mpr ⟨by rw [hExpKey], rfl⟩
    refine ⟨sCpa, ?_, hFrameOf hCpaAbove, hPreMeta.2.trans hCpaMeta.2,
      hCpaMeta.1.trans (hPreMeta.1.trans hBufEq), hCpaAbove⟩
    rw [hMatchEq, hOff, Bool.and_true, hRunPre]
    have hCpaRunM : LeanSVM.createProgramAddress buf 4 (spec.prog.ptr p) (buf + 64) sPre = .ok 0 sCpa := hCpaRun
    simp only [Bind.bind, SolanaM.bind, hCpaRunM, SolanaM.require, SolanaM.pure,
      beq_self_eq_true, ↓reduceIte, hPe]
    cases (digest == pubkeyToBytes (expected.get x)) with
    | false => rfl
    | true => rfl

end LeanSVM.Verify.DslPdaQuery

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslPdaQuery."
