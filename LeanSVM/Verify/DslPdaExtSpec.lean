import LeanSVM.Verify.DslPdaQuery
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.DslPdaExtSpec

Extended PDA seed specifications and overflow-safe runtime bounds guards (`aeyakovenko/lean-svm#137`):
- `PdaSeedItem`: empty, 32B `Query.Key`, or 8B LE `u64` from instruction data (`u64Ix`),
  account data (`u64Field`), or literal constant (`u64Const`).
- `PdaBump`: 1B bump from literal constant (`const`), instruction byte (`ix`), or account byte (`field`).
- `PdaSeedSpecExt`: 4B LE tag + up to 3 seeds + 1B bump + program ID (`Query.Key`).
- `requireSpanFits`, `requireKeyFits`, `PdaSeedItem.requireFits`, `PdaBump.requireFits`,
  `requirePdaMatchesExt`, and `requirePdaMatchesExt_oob_rejects` (0-stack, 0-syscall rejection on OOB).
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
  | .u64Ix off => off.toNat + 8 ≤ (UInt64.ofNat x.ix.size).toNat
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
  | .ix off => off.toNat + 1 ≤ (UInt64.ofNat x.ix.size).toNat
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

/-! ### 2. Overflow-Safe Runtime Bounds Checks & `requirePdaMatchesExt` -/

/-- Overflow-safe runtime bounds check `off + width <= len` (`off <= len && len - off >= width`). -/
@[inline] def requireSpanFits (len off width err : UInt64) : SolanaM Unit :=
  SolanaM.require (off <= len && len - off >= width) err

/-- Runtime bounds check for a `Query.Key` (only `.field` reads account data). -/
@[inline] def requireKeyFits {ι : Type} (k : Query.Key ι) (p : Query.Cursor ι) (err : UInt64) : SolanaM Unit :=
  match k with
  | .field i off => do
    let sz ← AccountView.dataLen (p.slot i)
    requireSpanFits sz off 32 err
  | _ => pure ()

/-- Runtime bounds check for a `PdaSeedItem` before any ix/field pointer dereference. -/
@[inline] def PdaSeedItem.requireFits {ι : Type} (item : PdaSeedItem ι) (p : Query.Cursor ι)
    (err : UInt64) : SolanaM Unit :=
  match item with
  | .none | .u64Const _ => pure ()
  | .key k => requireKeyFits k p err
  | .u64Ix off => requireSpanFits p.ix.len off 8 err
  | .u64Field i off => do
    let sz ← AccountView.dataLen (p.slot i)
    requireSpanFits sz off 8 err

/-- Runtime bounds check for a `PdaBump` before any ix/field pointer dereference. -/
@[inline] def PdaBump.requireFits {ι : Type} (bump : PdaBump ι) (p : Query.Cursor ι)
    (err : UInt64) : SolanaM Unit :=
  match bump with
  | .const _ => pure ()
  | .ix off => requireSpanFits p.ix.len off 1 err
  | .field i off => do
    let sz ← AccountView.dataLen (p.slot i)
    requireSpanFits sz off 1 err

/-- Stack-only (`0B` heap, `144B` stack) `SolanaM` lowering via `sol_create_program_address`
    with overflow-safe runtime bounds checks before reading any ix/field seed or bump. -/
@[inline] def requirePdaMatchesExt {ι : Type} (spec : PdaSeedSpecExt ι) (expected : Query.Key ι)
    (p : Query.Cursor ι) (err : UInt64 := Err.invalidSeeds) : SolanaM Unit := do
  requireKeyFits spec.prog p err
  spec.seed1.requireFits p err
  spec.seed2.requireFits p err
  spec.seed3.requireFits p err
  spec.bump.requireFits p err
  requireKeyFits expected p err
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

private theorem spanFits_iff (len off width : UInt64) :
    (off <= len && len - off >= width) = true ↔ off.toNat + width.toNat ≤ len.toNat := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le]
  constructor
  · rintro ⟨hLe, hSub⟩
    rw [UInt64.toNat_sub_of_le len off (UInt64.le_iff_toNat_le.mpr hLe)] at hSub
    omega
  · intro h
    have hLe : off.toNat ≤ len.toNat := by omega
    refine ⟨hLe, ?_⟩
    rw [UInt64.toNat_sub_of_le len off (UInt64.le_iff_toNat_le.mpr hLe)]
    omega

private theorem requireSpanFits_eq (len off width err : UInt64) (s : SvmState) :
    (off.toNat + width.toNat ≤ len.toNat → requireSpanFits len off width err s = .ok () s) ∧
    (¬ off.toNat + width.toNat ≤ len.toNat → requireSpanFits len off width err s = .err err s) := by
  unfold requireSpanFits SolanaM.require
  cases h : (off <= len && len - off >= width) with
  | true =>
    have hLe := (spanFits_iff len off width).mp h
    exact ⟨fun _ => rfl, fun hN => absurd hLe hN⟩
  | false =>
    have hNot : ¬ off.toNat + width.toNat ≤ len.toNat := fun hLe => by
      have := (spanFits_iff len off width).mpr hLe
      rw [h] at this
      cases this
    exact ⟨fun hLe => absurd hLe hNot, fun _ => rfl⟩

theorem requireKeyFits_eq {ι : Type} {l : Nat} {x : Query.Inputs ι} {p : Query.Cursor ι}
    {s : SvmState} (hDec : Query.Decodes l x p s) (k : Query.Key ι) (err : UInt64) :
    (k.fits x → requireKeyFits k p err s = .ok () s) ∧
    (¬ k.fits x → requireKeyFits k p err s = .err err s) := by
  cases k with
  | program | account _ | owner _ => exact ⟨fun _ => rfl, fun h => absurd trivial h⟩
  | field i off =>
    simp only [requireKeyFits, Bind.bind, SolanaM.bind, hDec.size i, Query.Key.fits, Query.Fits, AccountRegion.fits]
    exact requireSpanFits_eq (UInt64.ofNat (x.acct i).data.size) off 32 err s

theorem requireItemFits_eq {ι : Type} {l : Nat} {x : Query.Inputs ι} {p : Query.Cursor ι}
    {s : SvmState} (hDec : Query.Decodes l x p s) (item : PdaSeedItem ι) (err : UInt64) :
    (item.fits x → item.requireFits p err s = .ok () s) ∧
    (¬ item.fits x → item.requireFits p err s = .err err s) := by
  cases item with
  | none | u64Const _ => exact ⟨fun _ => rfl, fun h => absurd trivial h⟩
  | key k => exact requireKeyFits_eq hDec k err
  | u64Ix off =>
    simp only [PdaSeedItem.requireFits, hDec.ixLen, PdaSeedItem.fits]
    exact requireSpanFits_eq (UInt64.ofNat x.ix.size) off 8 err s
  | u64Field i off =>
    simp only [PdaSeedItem.requireFits, Bind.bind, SolanaM.bind, hDec.size i,
      PdaSeedItem.fits, Query.Fits, AccountRegion.fits]
    exact requireSpanFits_eq (UInt64.ofNat (x.acct i).data.size) off 8 err s

theorem requireBumpFits_eq {ι : Type} {l : Nat} {x : Query.Inputs ι} {p : Query.Cursor ι}
    {s : SvmState} (hDec : Query.Decodes l x p s) (bump : PdaBump ι) (err : UInt64) :
    (bump.fits x → bump.requireFits p err s = .ok () s) ∧
    (¬ bump.fits x → bump.requireFits p err s = .err err s) := by
  cases bump with
  | const _ => exact ⟨fun _ => rfl, fun h => absurd trivial h⟩
  | ix off =>
    simp only [PdaBump.requireFits, hDec.ixLen, PdaBump.fits]
    exact requireSpanFits_eq (UInt64.ofNat x.ix.size) off 1 err s
  | field i off =>
    simp only [PdaBump.requireFits, Bind.bind, SolanaM.bind, hDec.size i,
      PdaBump.fits, Query.Fits, AccountRegion.fits]
    exact requireSpanFits_eq (UInt64.ofNat (x.acct i).data.size) off 1 err s

/-- Out-of-bounds rejection: if any ix/field seed, bump, or key fails its bounds check,
    `requirePdaMatchesExt` rejects immediately with `err` at the unchanged state `s` (0 stack, 0 syscalls). -/
theorem requirePdaMatchesExt_oob_rejects {ι : Type} {l : Nat} (spec : PdaSeedSpecExt ι)
    (expected : Query.Key ι) (err : UInt64) {x : Query.Inputs ι} {p : Query.Cursor ι} {s : SvmState}
    (hDec : Query.Decodes l x p s) (hOob : ¬ (spec.fits x ∧ expected.fits x)) :
    requirePdaMatchesExt spec expected p err s = .err err s := by
  unfold requirePdaMatchesExt
  simp only [Bind.bind, SolanaM.bind]
  by_cases hP : spec.prog.fits x
  · simp only [(requireKeyFits_eq hDec spec.prog err).1 hP]
    by_cases h1 : spec.seed1.fits x
    · simp only [(requireItemFits_eq hDec spec.seed1 err).1 h1]
      by_cases h2 : spec.seed2.fits x
      · simp only [(requireItemFits_eq hDec spec.seed2 err).1 h2]
        by_cases h3 : spec.seed3.fits x
        · simp only [(requireItemFits_eq hDec spec.seed3 err).1 h3]
          by_cases hB : spec.bump.fits x
          · simp only [(requireBumpFits_eq hDec spec.bump err).1 hB]
            have hNE : ¬ expected.fits x := fun hE => hOob ⟨⟨hP, h1, h2, h3, hB⟩, hE⟩
            simp only [(requireKeyFits_eq hDec expected err).2 hNE]
          · simp only [(requireBumpFits_eq hDec spec.bump err).2 hB]
        · simp only [(requireItemFits_eq hDec spec.seed3 err).2 h3]
      · simp only [(requireItemFits_eq hDec spec.seed2 err).2 h2]
    · simp only [(requireItemFits_eq hDec spec.seed1 err).2 h1]
  · simp only [(requireKeyFits_eq hDec spec.prog err).2 hP]

end LeanSVM.Verify.DslPdaExt

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslPdaExt."
