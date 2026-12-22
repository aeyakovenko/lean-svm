import LeanSVM.Verify.DslPdaQuery
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.DslPdaExtCore

Core extended PDA seed specifications and zero-heap (`144B` stack) lowering (`lean-svm#137`):
- `PdaSeedItem`: empty, 32B `Query.Key`, or 8B LE `u64` from instruction data (`u64Ix`),
  account data (`u64Field`), or literal constant (`u64Const`).
- `PdaBump`: 1B bump from literal constant (`const`), instruction byte (`ix`), or account byte (`field`).
- `PdaSeedSpecExt` & `VerifiedPdaCheckExt`: 4B LE tag + up to 3 seeds + 1B bump + program ID.
- `requirePdaMatchesExt` & `requirePdaMatchesExt_exec`: exact `.ok`/`.err` reduction with
  `MemStackOr`, `SameMeta`, and `TxSlotBundle` pointer discharge (`ptrsAbove_slotCursor`).
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslPdaExt

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward TxCommitFrame
open LeanSVM.Verify.DslPdaQuery

/-! ### 1. Extended PDA Seed Items, Dynamic Bumps & `PdaSeedSpecExt` -/

/-- A single PDA seed item: empty, 32-byte `Query.Key`, or 8-byte LE `u64`
    from instruction data, an account data field, or a literal constant. -/
inductive PdaSeedItem (ι : Type) where
  | none
  | key (k : Query.Key ι)
  | u64Ix (off : UInt64)
  | u64Field (i : ι) (off : UInt64)
  | u64Const (v : UInt64)

/-- Source for the 1-byte PDA bump: literal constant, instruction byte, or account field byte. -/
inductive PdaBump (ι : Type) where
  | const (b : UInt8)
  | ix (off : UInt64)
  | field (i : ι) (off : UInt64)

/-- Extended PDA specification supporting 4B LE tag + up to 3 seeds (32B keys or 8B LE `u64`s)
    + 1B bump + program ID (same-program or cross-program). -/
structure PdaSeedSpecExt (ι : Type) where
  tag   : UInt32
  seed1 : PdaSeedItem ι := .none
  seed2 : PdaSeedItem ι := .none
  seed3 : PdaSeedItem ι := .none
  bump  : PdaBump ι
  prog  : Query.Key ι := .program

namespace PdaSeedItem
variable {ι : Type}

def bytes (x : Query.Inputs ι) : PdaSeedItem ι → List UInt8
  | .none => []
  | .key k => pubkeyToBytes (k.get x)
  | .u64Ix off => u64ToLeBytes (byteArrayReadU64 x.ix off.toNat)
  | .u64Field i off => u64ToLeBytes (byteArrayReadU64 (x.acct i).data off.toNat)
  | .u64Const v => u64ToLeBytes v

def seedList (x : Query.Inputs ι) : PdaSeedItem ι → List ByteArray
  | .none => []
  | item => [ByteArray.mk (item.bytes x).toArray]

theorem flattenSeedBytes_seedList (item : PdaSeedItem ι) (x : Query.Inputs ι) :
    flattenSeedBytes (item.seedList x) = item.bytes x := by
  cases item with
  | none => rfl
  | key _ => simp [seedList, flattenSeedBytes]
  | u64Ix _ => simp [seedList, flattenSeedBytes]
  | u64Field _ _ => simp [seedList, flattenSeedBytes]
  | u64Const _ => simp [seedList, flattenSeedBytes]

def fits (x : Query.Inputs ι) : PdaSeedItem ι → Prop
  | .none => True
  | .key k => k.fits x
  | .u64Ix off => off.toNat + 8 ≤ x.ix.size
  | .u64Field i off => Query.Fits x i off 8
  | .u64Const _ => True

def ptrAbove (p : Query.Cursor ι) (sp : UInt64) : PdaSeedItem ι → Prop
  | .none => True
  | .key k => sp.toNat ≤ (k.ptr p).toNat ∧ (k.ptr p).toNat + 32 ≤ 2 ^ 64
  | .u64Ix off => sp.toNat ≤ (p.ix.ptr + off).toNat ∧ (p.ix.ptr + off).toNat + 8 ≤ 2 ^ 64
  | .u64Field i off =>
    sp.toNat ≤ (AccountView.dataPtr (p.slot i) + off).toNat ∧
    (AccountView.dataPtr (p.slot i) + off).toNat + 8 ≤ 2 ^ 64
  | .u64Const _ => True

@[inline] def pair (p : Query.Cursor ι) (emptyPtr constSlot : Ptr) : PdaSeedItem ι → Ptr × UInt64
  | .none => (emptyPtr, 0)
  | .key k => (k.ptr p, 32)
  | .u64Ix off => (p.ix.ptr + off, 8)
  | .u64Field i off => (AccountView.dataPtr (p.slot i) + off, 8)
  | .u64Const _ => (constSlot, 8)

@[inline] def constVal : PdaSeedItem ι → UInt64
  | .u64Const v => v
  | _ => 0

end PdaSeedItem

namespace PdaBump
variable {ι : Type}

def byte (x : Query.Inputs ι) : PdaBump ι → UInt8
  | .const b => b
  | .ix off => byteArrayRead x.ix off.toNat
  | .field i off => byteArrayRead (x.acct i).data off.toNat

def fits (x : Query.Inputs ι) : PdaBump ι → Prop
  | .const _ => True
  | .ix off => off.toNat + 1 ≤ x.ix.size
  | .field i off => Query.Fits x i off 1

def ptrAbove (p : Query.Cursor ι) (sp : UInt64) : PdaBump ι → Prop
  | .const _ => True
  | .ix off => sp.toNat ≤ (p.ix.ptr + off).toNat ∧ (p.ix.ptr + off).toNat + 1 ≤ 2 ^ 64
  | .field i off =>
    sp.toNat ≤ (AccountView.dataPtr (p.slot i) + off).toNat ∧
    (AccountView.dataPtr (p.slot i) + off).toNat + 1 ≤ 2 ^ 64

@[inline] def ptr (p : Query.Cursor ι) (constPtr : Ptr) : PdaBump ι → Ptr
  | .const _ => constPtr
  | .ix off => p.ix.ptr + off
  | .field i off => AccountView.dataPtr (p.slot i) + off

@[inline] def constVal : PdaBump ι → UInt8
  | .const b => b
  | _ => 0

end PdaBump

namespace PdaSeedSpecExt
variable {ι : Type}

def seedList (spec : PdaSeedSpecExt ι) (x : Query.Inputs ι) : List ByteArray :=
  [ByteArray.mk (u32ToLeBytes spec.tag).toArray] ++
  spec.seed1.seedList x ++ spec.seed2.seedList x ++ spec.seed3.seedList x ++
  [ByteArray.mk #[spec.bump.byte x]]

def flatBytes (spec : PdaSeedSpecExt ι) (x : Query.Inputs ι) : List UInt8 :=
  u32ToLeBytes spec.tag ++
  spec.seed1.bytes x ++ spec.seed2.bytes x ++ spec.seed3.bytes x ++
  [spec.bump.byte x]

private theorem flattenSeedBytes_append (a b : List ByteArray) :
    flattenSeedBytes (a ++ b) = flattenSeedBytes a ++ flattenSeedBytes b := by
  induction a with
  | nil => rfl
  | cons hd tl ih =>
    unfold flattenSeedBytes at ih ⊢
    simp [ih, List.append_assoc]

theorem flattenSeedBytes_seedList (spec : PdaSeedSpecExt ι) (x : Query.Inputs ι) :
    flattenSeedBytes (spec.seedList x) = spec.flatBytes x := by
  unfold seedList flatBytes
  rw [flattenSeedBytes_append, flattenSeedBytes_append, flattenSeedBytes_append,
    flattenSeedBytes_append, PdaSeedItem.flattenSeedBytes_seedList,
    PdaSeedItem.flattenSeedBytes_seedList, PdaSeedItem.flattenSeedBytes_seedList]
  simp [flattenSeedBytes, List.append_assoc]

def fits (spec : PdaSeedSpecExt ι) (x : Query.Inputs ι) : Prop :=
  spec.prog.fits x ∧ spec.seed1.fits x ∧ spec.seed2.fits x ∧ spec.seed3.fits x ∧ spec.bump.fits x

def ptrsAbove (spec : PdaSeedSpecExt ι) (p : Query.Cursor ι) (sp : UInt64) : Prop :=
  (sp.toNat ≤ (spec.prog.ptr p).toNat ∧ (spec.prog.ptr p).toNat + 32 ≤ 2 ^ 64) ∧
  spec.seed1.ptrAbove p sp ∧ spec.seed2.ptrAbove p sp ∧ spec.seed3.ptrAbove p sp ∧
  spec.bump.ptrAbove p sp

end PdaSeedSpecExt

/-- Lift any legacy `PdaSeedSpec` into `PdaSeedSpecExt` without losing semantics. -/
def liftPdaSeedSpec {ι : Type} (spec : PdaSeedSpec ι) : PdaSeedSpecExt ι where
  tag   := spec.tag
  seed1 := match spec.seed1 with | none => .none | some k => .key k
  seed2 := match spec.seed2 with | none => .none | some k => .key k
  seed3 := .none
  bump  := .const spec.bump
  prog  := spec.prog

theorem liftPdaSeedSpec_flatBytes {ι : Type} (spec : PdaSeedSpec ι) (x : Query.Inputs ι) :
    (liftPdaSeedSpec spec).flatBytes x = spec.flatBytes x := by
  unfold liftPdaSeedSpec PdaSeedSpecExt.flatBytes PdaSeedSpec.flatBytes PdaBump.byte
  cases spec.seed1 with
  | none =>
    cases spec.seed2 with
    | none => simp [PdaSeedItem.bytes]
    | some _ => simp [PdaSeedItem.bytes]
  | some _ =>
    cases spec.seed2 with
    | none => simp [PdaSeedItem.bytes]
    | some _ => simp [PdaSeedItem.bytes]

/-! ### 2. Zero-Heap Stack Lowering (`requirePdaMatchesExt`, `144B` stack) -/

/-- Stack-only (`0B` heap, `144B` stack) `SolanaM` lowering via `sol_create_program_address`
    supporting 4B tag + 3 seeds (keys or 8B LE `u64`s) + 1B bump (const/ix/field). -/
@[inline] def requirePdaMatchesExt {ι : Type} (spec : PdaSeedSpecExt ι) (expected : Query.Key ι)
    (p : Query.Cursor ι) (err : UInt64 := Err.invalidSeeds) : SolanaM Unit := do
  let buf ← stackAlloc 144
  storeU64 buf 0 (buf + 112)
  storeU64 buf 8 4
  let (s1Ptr, s1Len) := spec.seed1.pair p (buf + 112) (buf + 120)
  storeU64 buf 16 s1Ptr
  storeU64 buf 24 s1Len
  let (s2Ptr, s2Len) := spec.seed2.pair p (buf + 112) (buf + 128)
  storeU64 buf 32 s2Ptr
  storeU64 buf 40 s2Len
  let (s3Ptr, s3Len) := spec.seed3.pair p (buf + 112) (buf + 136)
  storeU64 buf 48 s3Ptr
  storeU64 buf 56 s3Len
  storeU64 buf 64 (spec.bump.ptr p (buf + 116))
  storeU64 buf 72 1
  storeU32 buf 112 spec.tag
  storeU8 buf 116 spec.bump.constVal
  storeU64 buf 120 spec.seed1.constVal
  storeU64 buf 128 spec.seed2.constVal
  storeU64 buf 136 spec.seed3.constVal
  let rc ← LeanSVM.createProgramAddress buf 5 (spec.prog.ptr p) (buf + 80)
  SolanaM.require (rc == 0) err
  let eq ← pubkeyEq (buf + 80) (expected.ptr p)
  SolanaM.require eq err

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

/-- Single-source execution reduction for `requirePdaMatchesExt`: exact `.ok`/`.err` semantics
    supporting 32B pubkey seeds, 8B LE `u64` seeds (`ix`/`field`/`const`), and dynamic bumps. -/
theorem requirePdaMatchesExt_exec {ι : Type} {l : Nat} (spec : PdaSeedSpecExt ι) (expected : Query.Key ι)
    (err : UInt64) {x : Query.Inputs ι} {p : Query.Cursor ι} {s : SvmState}
    (hDec : Query.Decodes l x p s) (hFits : spec.fits x ∧ expected.fits x)
    (hRoom : STACK_MEM_LO.toNat + 144 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAlign : s.stackSp.toNat % 8 = 0)
    (hPtrs : spec.ptrsAbove p s.stackSp ∧
      s.stackSp.toNat ≤ (expected.ptr p).toNat ∧ (expected.ptr p).toNat + 32 ≤ 2 ^ 64) :
    let matched := pdaMatchesBytes (spec.seedList x) (spec.prog.get x) (expected.get x)
    ∃ s' : SvmState,
      requirePdaMatchesExt spec expected p err s = (if matched then .ok () s' else .err err s') ∧
      MemStackOr s s' (fun _ => False) ∧ SameMeta s s' ∧ s'.stackSp = s.stackSp - 144 ∧
      ∀ a : Ptr, s.stackSp.toNat ≤ a.toNat → s'.mem a = s.mem a := by
  dsimp only
  have h144 : (144 : UInt64).toNat = 144 := rfl
  have hSpLo : (144 : UInt64).toNat ≤ s.stackSp.toNat :=
    h144 ▸ Nat.le_trans (Nat.le_add_left 144 STACK_MEM_LO.toNat) hRoom.1
  have hSpLt : s.stackSp.toNat < 2 ^ 64 := s.stackSp.toNat_lt
  obtain ⟨buf, hBufEq⟩ : ∃ b : UInt64, b = s.stackSp - 144 := ⟨_, rfl⟩
  have hBufNat : buf.toNat = s.stackSp.toNat - 144 := by
    rw [hBufEq, UInt64.toNat_sub_of_le s.stackSp 144 (UInt64.le_iff_toNat_le.mpr hSpLo), h144]
  have h80 : (buf + 80).toNat = buf.toNat + 80 := u64_add_ofNat_toNat_noWrap (k := 80) (by omega)
  have h112 : (buf + 112).toNat = buf.toNat + 112 := u64_add_ofNat_toNat_noWrap (k := 112) (by omega)
  have h116 : (buf + 116).toNat = buf.toNat + 116 := u64_add_ofNat_toNat_noWrap (k := 116) (by omega)
  have h120 : (buf + 120).toNat = buf.toNat + 120 := u64_add_ofNat_toNat_noWrap (k := 120) (by omega)
  have h128 : (buf + 128).toNat = buf.toNat + 128 := u64_add_ofNat_toNat_noWrap (k := 128) (by omega)
  have h136 : (buf + 136).toNat = buf.toNat + 136 := u64_add_ofNat_toNat_noWrap (k := 136) (by omega)
  have hStackLoPos : 0 < STACK_MEM_LO.toNat := by decide
  have hZero : (0 : UInt64).toNat = 0 := rfl
  have hBufNe0 : buf ≠ 0 := ne_of_toNat_ne (by omega)
  have h80Ne0 : buf + 80 ≠ 0 := ne_of_toNat_ne (by omega)
  have h112Ne0 : buf + 112 ≠ 0 := ne_of_toNat_ne (by omega)
  have h116Ne0 : buf + 116 ≠ 0 := ne_of_toNat_ne (by omega)
  have h120Ne0 : buf + 120 ≠ 0 := ne_of_toNat_ne (by omega)
  have h128Ne0 : buf + 128 ≠ 0 := ne_of_toNat_ne (by omega)
  have h136Ne0 : buf + 136 ≠ 0 := ne_of_toNat_ne (by omega)
  have hProgPos := hPtrs.1.1.1
  have hProgNe0 : spec.prog.ptr p ≠ 0 := ne_of_toNat_ne (by omega)
  let s1Pair := spec.seed1.pair p (buf + 112) (buf + 120)
  let s2Pair := spec.seed2.pair p (buf + 112) (buf + 128)
  let s3Pair := spec.seed3.pair p (buf + 112) (buf + 136)
  let bPtr := spec.bump.ptr p (buf + 116)
  let descs : List UInt64 :=
    [buf + 112, 4, s1Pair.1, s1Pair.2, s2Pair.1, s2Pair.2, s3Pair.1, s3Pair.2, bPtr, 1]
  let cvals : List UInt64 := [spec.seed1.constVal, spec.seed2.constVal, spec.seed3.constVal]
  obtain ⟨sA, hsA⟩ : ∃ t : SvmState, t = { s with stackSp := buf } := ⟨_, rfl⟩
  obtain ⟨sTab, hsTab⟩ : ∃ t : SvmState, t = writeU64Table buf 0 descs sA := ⟨_, rfl⟩
  obtain ⟨sTag, hsTag⟩ : ∃ t : SvmState, t = sTab.writeU32 (buf + 112) spec.tag := ⟨_, rfl⟩
  obtain ⟨sBmp, hsBmp⟩ : ∃ t : SvmState, t = sTag.writeU8 (buf + 116) spec.bump.constVal := ⟨_, rfl⟩
  obtain ⟨sPre, hsPre⟩ : ∃ t : SvmState, t = writeU64Table buf 120 cvals sBmp := ⟨_, rfl⟩
  have hPreMeta : sPre.stackSp = buf ∧ SameMeta s sPre := by
    have hmA : sA.stackSp = buf ∧ SameMeta s sA := by
      rw [hsA]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hmTab := hsTab ▸ writeU64Table_meta buf 0 descs sA
    have hmTag := hsTag ▸ writeU32_meta sTab (buf + 112) spec.tag
    have hmBmp := hsBmp ▸ writeU8_meta sTag (buf + 116) spec.bump.constVal
    have hmPre := hsPre ▸ writeU64Table_meta buf 120 cvals sBmp
    exact ⟨hmPre.1.trans (hmBmp.1.trans (hmTag.1.trans (hmTab.1.trans hmA.1))),
      hmA.2.trans (hmTab.2.trans (hmTag.2.trans (hmBmp.2.trans hmPre.2)))⟩
  have hNWTab : buf.toNat + 0 + 8 * descs.length ≤ 2 ^ 64 := by
    simp only [descs, List.length_cons, List.length_nil]
    omega
  have hNWCval : buf.toNat + 120 + 8 * cvals.length ≤ 2 ^ 64 := by
    simp only [cvals, List.length_cons, List.length_nil]
    omega
  have hNW112 : (buf + 112).toNat + 4 ≤ 2 ^ 64 := by omega
  have hNW80 : (buf + 80).toNat + 32 ≤ 2 ^ 64 := by omega
  have hPreAbove : ∀ a : Ptr, s.stackSp.toNat ≤ a.toNat → sPre.mem a = s.mem a := fun a ha => by
    have hOutC : a.toNat < buf.toNat + 120 ∨ buf.toNat + 120 + 8 * cvals.length ≤ a.toNat := by
      simp only [cvals, List.length_cons, List.length_nil]
      exact Or.inr (by omega)
    have hOutT : a.toNat < buf.toNat + 0 ∨ buf.toNat + 0 + 8 * descs.length ≤ a.toNat := by
      simp only [descs, List.length_cons, List.length_nil]
      exact Or.inr (by omega)
    have hm0 : sPre.mem a = sBmp.mem a := hsPre ▸ writeU64Table_out buf 120 cvals sBmp a hNWCval hOutC
    have hm1 : sBmp.mem a = sTag.mem a := by
      simp [hsBmp, SvmState.writeU8, ne_of_toNat_ne (a := a) (b := buf + 116) (by omega)]
    have hm2 : sTag.mem a = sTab.mem a :=
      hsTag ▸ writeU32_out sTab (buf + 112) a spec.tag hNW112 (Or.inr (by omega))
    have hm3 : sTab.mem a = s.mem a := by
      rw [hsTab, writeU64Table_out buf 0 descs sA a hNWTab hOutT, hsA]
    exact hm0.trans (hm1.trans (hm2.trans hm3))
  have hPreDesc : ∀ (i : Nat) (hi : i < 10),
      memReadU64 sPre.mem (buf + UInt64.ofNat (8 * i)) = descs[i] := fun i hi => by
    rw [memReadU64_eq_readU64]
    have hbk := u64_add_ofNat_toNat_noWrap (a := buf) (k := 8 * i) (by omega)
    have hEq : sPre.readU64 (buf + UInt64.ofNat (8 * i)) = sTab.readU64 (buf + UInt64.ofNat (8 * i)) :=
      readU64_congr (by omega) fun a ha1 ha2 => by
        have hm0 : sPre.mem a = sBmp.mem a :=
          hsPre ▸ writeU64Table_out buf 120 cvals sBmp a hNWCval (Or.inl (by omega))
        have hm1 : sBmp.mem a = sTag.mem a := by
          simp [hsBmp, SvmState.writeU8, ne_of_toNat_ne (a := a) (b := buf + 116) (by omega)]
        exact hm0.trans (hm1.trans (hsTag ▸ writeU32_out sTab (buf + 112) a spec.tag hNW112 (Or.inl (by omega))))
    rw [hEq, hsTab]
    simpa [Nat.zero_add] using writeU64Table_get buf 0 descs sA i hi hNWTab
  have hPreCval : ∀ (i : Nat) (hi : i < 3),
      sPre.readU64 (buf + UInt64.ofNat (120 + 8 * i)) = cvals[i] := fun i hi => by
    rw [hsPre]
    exact writeU64Table_get buf 120 cvals sBmp i hi hNWCval
  have hTagBytes : memReadBytes sPre.mem (buf + 112) 4 = u32ToLeBytes spec.tag := by
    rw [← memReadBytes_4_writeU32_same sTab (buf + 112) spec.tag hNW112]
    refine memReadBytes_congr 4 fun i hi => ?_
    have hbi := u64_add_ofNat_toNat_noWrap (a := buf + 112) (k := i) (by omega)
    have hm0 : sPre.mem (buf + 112 + UInt64.ofNat i) = sBmp.mem (buf + 112 + UInt64.ofNat i) :=
      hsPre ▸ writeU64Table_out buf 120 cvals sBmp _ hNWCval (Or.inl (by omega))
    rw [hm0]
    simp [hsBmp, SvmState.writeU8, ne_of_toNat_ne (a := buf + 112 + UInt64.ofNat i) (b := buf + 116) (by omega), hsTag]
  have hBumpConst : sPre.mem (buf + 116) = spec.bump.constVal := by
    have hm0 : sPre.mem (buf + 116) = sBmp.mem (buf + 116) :=
      hsPre ▸ writeU64Table_out buf 120 cvals sBmp (buf + 116) hNWCval (Or.inl (by omega))
    rw [hm0]
    simp [hsBmp, SvmState.writeU8]
  have hBumpOk : ((1 : UInt64) > MAX_PDA_SEED_LEN || ((1 : UInt64) != 0 && bPtr == 0)) = false ∧
      memReadBytes sPre.mem bPtr 1 = [spec.bump.byte x] := by
    cases hB : spec.bump with
    | const b =>
      have hB1 : bPtr = buf + 116 := by simp [bPtr, hB, PdaBump.ptr]
      refine ⟨by simp [hB1, MAX_PDA_SEED_LEN, h116Ne0], ?_⟩
      simp [hB1, memReadBytes, hBumpConst, hB, PdaBump.constVal, PdaBump.byte]
    | ix off =>
      have hB1 : bPtr = p.ix.ptr + off := by simp [bPtr, hB, PdaBump.ptr]
      have hFitB : off.toNat + 1 ≤ x.ix.size := by
        simpa [PdaSeedSpecExt.fits, hB, PdaBump.fits] using hFits.1.2.2.2.2
      have hPtrB : s.stackSp.toNat ≤ (p.ix.ptr + off).toNat ∧ (p.ix.ptr + off).toNat + 1 ≤ 2 ^ 64 := by
        simpa [PdaSeedSpecExt.ptrsAbove, hB, PdaBump.ptrAbove] using hPtrs.1.2.2.2.2
      have hNe0 : p.ix.ptr + off ≠ 0 := ne_of_toNat_ne (by omega)
      have hLoad := hDec.argByteAt off hFitB
      simp only [loadU8, rawLoadU8, SvmState.readU8, SvmStep.ok.injEq] at hLoad
      refine ⟨by simp [hB1, MAX_PDA_SEED_LEN, hNe0], ?_⟩
      simp only [hB1, memReadBytes, hPreAbove (p.ix.ptr + off) hPtrB.1, hLoad.1, PdaBump.byte]
    | field i off =>
      have hB1 : bPtr = AccountView.dataPtr (p.slot i) + off := by simp [bPtr, hB, PdaBump.ptr]
      have hFitB : Query.Fits x i off 1 := by
        simpa [PdaSeedSpecExt.fits, hB, PdaBump.fits] using hFits.1.2.2.2.2
      have hPtrB : s.stackSp.toNat ≤ (AccountView.dataPtr (p.slot i) + off).toNat ∧
          (AccountView.dataPtr (p.slot i) + off).toNat + 1 ≤ 2 ^ 64 := by
        simpa [PdaSeedSpecExt.ptrsAbove, hB, PdaBump.ptrAbove] using hPtrs.1.2.2.2.2
      have hNe0 : AccountView.dataPtr (p.slot i) + off ≠ 0 := ne_of_toNat_ne (by omega)
      have hLoad := hDec.byte i off hFitB
      simp only [loadU8, rawLoadU8, SvmState.readU8, SvmStep.ok.injEq] at hLoad
      refine ⟨by simp [hB1, MAX_PDA_SEED_LEN, hNe0], ?_⟩
      simp only [hB1, memReadBytes, hPreAbove (AccountView.dataPtr (p.slot i) + off) hPtrB.1, hLoad.1, PdaBump.byte]
  have hItemSeed : ∀ (item : PdaSeedItem ι) (cSlot : Ptr),
      item.fits x → item.ptrAbove p s.stackSp →
      cSlot ≠ 0 → sPre.readU64 cSlot = item.constVal →
      let pair := item.pair p (buf + 112) cSlot
      (pair.2 > MAX_PDA_SEED_LEN || (pair.2 != 0 && pair.1 == 0)) = false ∧
      memReadBytes sPre.mem pair.1 pair.2.toNat = item.bytes x := fun item cSlot hF hP hCNe0 hCVal => by
    cases item with
    | none => exact ⟨by simp [PdaSeedItem.pair, MAX_PDA_SEED_LEN], rfl⟩
    | key k =>
      have hkLo := hP.1
      have hkNe0 : k.ptr p ≠ 0 := ne_of_toNat_ne (by omega)
      refine ⟨by simp [PdaSeedItem.pair, MAX_PDA_SEED_LEN, hkNe0], ?_⟩
      change memReadBytes sPre.mem (k.ptr p) 32 = pubkeyToBytes (k.get x)
      rw [memReadBytes_32_eq_pubkeyToBytes,
        readPubkey_congr hP.2 fun a ha1 _ => hPreAbove a (Nat.le_trans hP.1 ha1), hDec.key k hF]
    | u64Ix off =>
      have hLo := hP.1
      have hNe0 : p.ix.ptr + off ≠ 0 := ne_of_toNat_ne (by omega)
      have hLoad := hDec.argAt off hF
      simp only [loadU64, rawLoadU64, SvmStep.ok.injEq] at hLoad
      refine ⟨by simp [PdaSeedItem.pair, MAX_PDA_SEED_LEN, hNe0], ?_⟩
      change memReadBytes sPre.mem (p.ix.ptr + off) 8 = u64ToLeBytes (byteArrayReadU64 x.ix off.toNat)
      rw [memReadBytes_8_eq_u64ToLeBytes, memReadU64_eq_readU64,
        readU64_congr hP.2 fun a ha1 _ => hPreAbove a (Nat.le_trans hP.1 ha1), hLoad.1]
    | u64Field i off =>
      have hLo := hP.1
      have hNe0 : AccountView.dataPtr (p.slot i) + off ≠ 0 := ne_of_toNat_ne (by omega)
      have hLoad := hDec.word i off hF
      simp only [loadU64, rawLoadU64, SvmStep.ok.injEq] at hLoad
      refine ⟨by simp [PdaSeedItem.pair, MAX_PDA_SEED_LEN, hNe0], ?_⟩
      change memReadBytes sPre.mem (AccountView.dataPtr (p.slot i) + off) 8 =
        u64ToLeBytes (byteArrayReadU64 (x.acct i).data off.toNat)
      rw [memReadBytes_8_eq_u64ToLeBytes, memReadU64_eq_readU64,
        readU64_congr hP.2 fun a ha1 _ => hPreAbove a (Nat.le_trans hP.1 ha1), hLoad.1]
    | u64Const v =>
      refine ⟨by simp [PdaSeedItem.pair, MAX_PDA_SEED_LEN, hCNe0], ?_⟩
      change memReadBytes sPre.mem cSlot 8 = u64ToLeBytes v
      rw [memReadBytes_8_eq_u64ToLeBytes, memReadU64_eq_readU64, hCVal]
      rfl
  obtain ⟨hS1Ok, hS1Bytes⟩ := hItemSeed spec.seed1 (buf + 120) hFits.1.2.1 hPtrs.1.2.1 h120Ne0
    (hPreCval 0 (by decide))
  obtain ⟨hS2Ok, hS2Bytes⟩ := hItemSeed spec.seed2 (buf + 128) hFits.1.2.2.1 hPtrs.1.2.2.1 h128Ne0
    (hPreCval 1 (by decide))
  obtain ⟨hS3Ok, hS3Bytes⟩ := hItemSeed spec.seed3 (buf + 136) hFits.1.2.2.2.1 hPtrs.1.2.2.2.1 h136Ne0
    (hPreCval 2 (by decide))
  have hDecodeSeeds : decodeSignerSeedGroup sPre.mem buf 5 = some (spec.flatBytes x) := by
    have hD0 : memReadU64 sPre.mem buf = buf + 112 := by
      have h0 := hPreDesc 0 (by decide)
      rwa [show (8 * 0 : Nat) = 0 from rfl, show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at h0
    simp only [decodeSignerSeedGroup, u64_add_assoc,
      show (16 : UInt64) + 8 = 24 from rfl, show (16 : UInt64) + 16 = 32 from rfl,
      show (32 : UInt64) + 8 = 40 from rfl, show (32 : UInt64) + 16 = 48 from rfl,
      show (48 : UInt64) + 8 = 56 from rfl, show (48 : UInt64) + 16 = 64 from rfl,
      show (64 : UInt64) + 8 = 72 from rfl, hD0,
      show memReadU64 sPre.mem (buf + 8) = 4 from hPreDesc 1 (by decide),
      show memReadU64 sPre.mem (buf + 16) = s1Pair.1 from hPreDesc 2 (by decide),
      show memReadU64 sPre.mem (buf + 24) = s1Pair.2 from hPreDesc 3 (by decide),
      show memReadU64 sPre.mem (buf + 32) = s2Pair.1 from hPreDesc 4 (by decide),
      show memReadU64 sPre.mem (buf + 40) = s2Pair.2 from hPreDesc 5 (by decide),
      show memReadU64 sPre.mem (buf + 48) = s3Pair.1 from hPreDesc 6 (by decide),
      show memReadU64 sPre.mem (buf + 56) = s3Pair.2 from hPreDesc 7 (by decide),
      show memReadU64 sPre.mem (buf + 64) = bPtr from hPreDesc 8 (by decide),
      show memReadU64 sPre.mem (buf + 72) = 1 from hPreDesc 9 (by decide),
      s1Pair, s2Pair, s3Pair, hS1Ok, hS2Ok, hS3Ok, hBumpOk.1,
      hTagBytes, hS1Bytes, hS2Bytes, hS3Bytes, hBumpOk.2,
      show ((4 : UInt64) > MAX_PDA_SEED_LEN || ((4 : UInt64) != 0 && buf + 112 == 0)) = false from by
        simp [MAX_PDA_SEED_LEN, h112Ne0],
      Bool.false_eq_true, ↓reduceIte,
      show (4 : UInt64).toNat = 4 from rfl, show (1 : UInt64).toNat = 1 from rfl,
      List.append_nil, List.append_assoc, PdaSeedSpecExt.flatBytes]
  have hProgBytes : sPre.readBytes (spec.prog.ptr p) 32 = pubkeyToBytes (spec.prog.get x) := by
    rw [SvmState.readBytes_eq_memReadBytes, memReadBytes_32_eq_pubkeyToBytes,
      readPubkey_congr hPtrs.1.1.2 fun a ha1 _ => hPreAbove a (Nat.le_trans hPtrs.1.1.1 ha1),
      hDec.key spec.prog hFits.1.1]
  have hAlloc : stackAlloc 144 s = .ok buf sA := by
    rw [hsA, hBufEq]
    rfl
  have hRunPre : requirePdaMatchesExt spec expected p err s =
      (LeanSVM.createProgramAddress buf 5 (spec.prog.ptr p) (buf + 80) >>= fun rc =>
        SolanaM.require (rc == 0) err >>= fun _ =>
          pubkeyEq (buf + 80) (expected.ptr p) >>= fun eq => SolanaM.require eq err) sPre := by
    unfold requirePdaMatchesExt
    simp only [Bind.bind, SolanaM.bind, hAlloc, storeU64, storeU32, storeU8,
      rawStoreU64, rawStoreU32, rawStoreU8]
    change (LeanSVM.createProgramAddress buf 5 (spec.prog.ptr p) (buf + 80) >>= fun rc =>
      SolanaM.require (rc == 0) err >>= fun _ =>
        pubkeyEq (buf + 80) (expected.ptr p) >>= fun eq => SolanaM.require eq err)
      (writeU64Table buf 120 cvals
        (((writeU64Table buf 0 descs sA).writeU32 (buf + 112) spec.tag).writeU8 (buf + 116) spec.bump.constVal)) = _
    rw [← hsTab, ← hsTag, ← hsBmp, ← hsPre]
    rfl
  let digest := Sha256.hash (spec.flatBytes x ++ pubkeyToBytes (spec.prog.get x) ++ pdaMarkerBytes)
  have hCpaSpec := (sysCreateProgramAddress_spec buf 5 (spec.prog.ptr p) (buf + 80) sPre).2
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
    have hCpaRun : LeanSVM.createProgramAddress buf 5 (spec.prog.ptr p) (buf + 80) sPre = .ok 1 sPre :=
      hCpaSpec.1 hOff
    refine ⟨sPre, ?_, hFrameOf hPreAbove, hPreMeta.2, hPreMeta.1.trans hBufEq, hPreAbove⟩
    rw [hMatchEq, hOff, Bool.and_false, hRunPre]
    simp only [Bind.bind, SolanaM.bind, hCpaRun, SolanaM.require, SolanaM.fail,
      show ((1 : UInt64) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  | true =>
    obtain ⟨sCpa, hCpaRun, hCpaDig, hCpaFrame⟩ := hCpaSpec.2 hOff h80Ne0 hNW80
    have hCpaMeta := sysCreateProgramAddress_ok_meta hCpaRun
    have hCpaAbove : ∀ a : Ptr, s.stackSp.toNat ≤ a.toNat → sCpa.mem a = s.mem a := fun a ha =>
      (hCpaFrame a (Or.inr (by omega))).trans (hPreAbove a ha)
    have hExpKey : readPubkey sCpa (expected.ptr p) = expected.get x := by
      rw [readPubkey_congr hPtrs.2.2 fun a ha1 _ => hCpaAbove a (Nat.le_trans hPtrs.2.1 ha1),
        hDec.key expected hFits.2]
    have hDigBytes : pubkeyToBytes (readPubkey sCpa (buf + 80)) = digest := by
      rw [← memReadBytes_32_eq_pubkeyToBytes, ← SvmState.readBytes_eq_memReadBytes, hCpaDig]
    have hEqBool : decide (readPubkey sCpa (buf + 80) = expected.get x) =
        (digest == pubkeyToBytes (expected.get x)) := by
      cases hB : (digest == pubkeyToBytes (expected.get x)) with
      | true => rw [decide_eq_true (pubkeyToBytes_injective (hDigBytes.trans (beq_iff_eq.mp hB)))]
      | false =>
        refine decide_eq_false fun hEq => ?_
        have hBytesEq : digest = pubkeyToBytes (expected.get x) := hDigBytes.symm.trans (congrArg pubkeyToBytes hEq)
        rw [hBytesEq, beq_self_eq_true] at hB
        cases hB
    have hPe : pubkeyEq (buf + 80) (expected.ptr p) sCpa = .ok (digest == pubkeyToBytes (expected.get x)) sCpa := by
      rw [← hEqBool]
      exact (pubkeyEq_ok_iff ..).mpr ⟨by rw [hExpKey], rfl⟩
    refine ⟨sCpa, ?_, hFrameOf hCpaAbove, hPreMeta.2.trans hCpaMeta.2,
      hCpaMeta.1.trans (hPreMeta.1.trans hBufEq), hCpaAbove⟩
    rw [hMatchEq, hOff, Bool.and_true, hRunPre]
    have hCpaRunM : LeanSVM.createProgramAddress buf 5 (spec.prog.ptr p) (buf + 80) sPre = .ok 0 sCpa := hCpaRun
    simp only [Bind.bind, SolanaM.bind, hCpaRunM, SolanaM.require, SolanaM.pure,
      beq_self_eq_true, ↓reduceIte, hPe]
    cases (digest == pubkeyToBytes (expected.get x)) with
    | false => rfl
    | true => rfl

/-! ### 3. `VerifiedPdaCheckExt` & `TxSlotBundle` Pointer Bridge -/

structure VerifiedPdaCheckExt (ι : Type) where
  spec     : PdaSeedSpecExt ι
  expected : Query.Key ι
  err      : UInt64 := Err.invalidSeeds

/-- Lift any legacy `VerifiedPdaCheck` into `VerifiedPdaCheckExt`. -/
def liftPdaCheck {ι : Type} (chk : VerifiedPdaCheck ι) : VerifiedPdaCheckExt ι where
  spec     := liftPdaSeedSpec chk.spec
  expected := chk.expected
  err      := chk.err

namespace VerifiedPdaCheckExt
variable {ι : Type}

def matchesPda (chk : VerifiedPdaCheckExt ι) (x : Query.Inputs ι) : Bool :=
  pdaMatchesBytes (chk.spec.seedList x) (chk.spec.prog.get x) (chk.expected.get x)

def eval (chk : VerifiedPdaCheckExt ι) (x : Query.Inputs ι) : Except UInt64 Unit :=
  if chk.matchesPda x then .ok () else .error chk.err

def bounded (chk : VerifiedPdaCheckExt ι) (x : Query.Inputs ι) : Prop :=
  chk.spec.fits x ∧ chk.expected.fits x

def ptrsAbove (chk : VerifiedPdaCheckExt ι) (p : Query.Cursor ι) (sp : UInt64) : Prop :=
  chk.spec.ptrsAbove p sp ∧ sp.toNat ≤ (chk.expected.ptr p).toNat ∧ (chk.expected.ptr p).toNat + 32 ≤ 2 ^ 64

@[inline] def run (chk : VerifiedPdaCheckExt ι) (p : Query.Cursor ι) : SolanaM Unit :=
  requirePdaMatchesExt chk.spec chk.expected p chk.err

theorem lift_matchesPda (chk : VerifiedPdaCheck ι) (x : Query.Inputs ι) :
    (liftPdaCheck chk).matchesPda x = chk.matchesPda x := by
  unfold liftPdaCheck matchesPda VerifiedPdaCheck.matchesPda pdaMatchesBytes
  rw [PdaSeedSpecExt.flattenSeedBytes_seedList, liftPdaSeedSpec_flatBytes,
    PdaSeedSpec.flattenSeedBytes_seedList]
  rfl

theorem ok_iff {l : Nat} (chk : VerifiedPdaCheckExt ι) {x : Query.Inputs ι} {p : Query.Cursor ι} {s : SvmState}
    (hDec : Query.Decodes l x p s) (hBnd : chk.bounded x)
    (hRoom : STACK_MEM_LO.toNat + 144 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAlign : s.stackSp.toNat % 8 = 0) (hPtrs : chk.ptrsAbove p s.stackSp) :
    (∃ s', chk.run p s = .ok () s') ↔ chk.matchesPda x = true := by
  obtain ⟨s', hRun, _, _, _, _⟩ :=
    requirePdaMatchesExt_exec chk.spec chk.expected chk.err hDec hBnd hRoom hAlign hPtrs
  change (∃ t, requirePdaMatchesExt chk.spec chk.expected p chk.err s = .ok () t) ↔ _
  rw [hRun]
  cases hM : chk.matchesPda x with
  | false =>
    have hM' : pdaMatchesBytes (chk.spec.seedList x) (chk.spec.prog.get x) (chk.expected.get x) = false := hM
    simp [hM']
  | true =>
    have hM' : pdaMatchesBytes (chk.spec.seedList x) (chk.spec.prog.get x) (chk.expected.get x) = true := hM
    simp [hM']

theorem err_iff {l : Nat} (chk : VerifiedPdaCheckExt ι) {x : Query.Inputs ι} {p : Query.Cursor ι} {s : SvmState}
    (hDec : Query.Decodes l x p s) (hBnd : chk.bounded x)
    (hRoom : STACK_MEM_LO.toNat + 144 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAlign : s.stackSp.toNat % 8 = 0) (hPtrs : chk.ptrsAbove p s.stackSp) :
    (∃ s', chk.run p s = .err chk.err s') ↔ chk.matchesPda x = false := by
  obtain ⟨s', hRun, _, _, _, _⟩ :=
    requirePdaMatchesExt_exec chk.spec chk.expected chk.err hDec hBnd hRoom hAlign hPtrs
  change (∃ t, requirePdaMatchesExt chk.spec chk.expected p chk.err s = .err chk.err t) ↔ _
  rw [hRun]
  cases hM : chk.matchesPda x with
  | false =>
    have hM' : pdaMatchesBytes (chk.spec.seedList x) (chk.spec.prog.get x) (chk.expected.get x) = false := hM
    simp [hM']
  | true =>
    have hM' : pdaMatchesBytes (chk.spec.seedList x) (chk.spec.prog.get x) (chk.expected.get x) = true := hM
    simp [hM']

theorem ok_frame {l : Nat} (chk : VerifiedPdaCheckExt ι) {x : Query.Inputs ι} {p : Query.Cursor ι}
    {s s' : SvmState} (hDec : Query.Decodes l x p s) (hBnd : chk.bounded x)
    (hRoom : STACK_MEM_LO.toNat + 144 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAlign : s.stackSp.toNat % 8 = 0) (hPtrs : chk.ptrsAbove p s.stackSp)
    (hOk : chk.run p s = .ok () s') :
    chk.matchesPda x = true ∧ MemStackOr s s' (fun _ => False) ∧
    SameMeta s s' ∧ s'.stackSp = s.stackSp - 144 := by
  obtain ⟨t, hRun, hFrame, hMeta, hSp, _⟩ :=
    requirePdaMatchesExt_exec chk.spec chk.expected chk.err hDec hBnd hRoom hAlign hPtrs
  change requirePdaMatchesExt chk.spec chk.expected p chk.err s = .ok () s' at hOk
  rw [hRun] at hOk
  cases hM : chk.matchesPda x with
  | false =>
    have hM' : pdaMatchesBytes (chk.spec.seedList x) (chk.spec.prog.get x) (chk.expected.get x) = false := hM
    rw [hM'] at hOk
    cases hOk
  | true =>
    have hM' : pdaMatchesBytes (chk.spec.seedList x) (chk.spec.prog.get x) (chk.expected.get x) = true := hM
    rw [hM'] at hOk
    obtain ⟨_, rfl⟩ := SvmStep.ok.inj hOk
    exact ⟨rfl, hFrame, hMeta, hSp⟩

end VerifiedPdaCheckExt

end LeanSVM.Verify.DslPdaExt

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslPdaExt."
