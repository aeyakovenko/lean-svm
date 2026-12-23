import LeanSVM.Verify.DslPdaSeeds
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.DslPdaExtSpec

INTERNAL: the lowering of the address checks (`lean-svm#137`). Programs use `PdaCheck` (`DslPdaCanonical`) and
`PdaCheck.storedBump`. Definitions here can read seeds without a bounds check, or accept an address for any bump, so
the audit checker rejects this module in a program.
- `PdaBump`, `PdaSeedSpecExt`: seeds with a given bump, a constant or an account byte.
- `requireSpanFits`, `requireKeyFits`, `PdaSeedItem.requireFits`, `PdaBump.requireFits`: overflow-safe bounds checks.
- `requirePdaMatchesExt`: the bounds checks, then the address check with the given bump.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslPdaExt

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward TxCommitFrame
open LeanSVM.Verify.DslPdaQuery

/-! ### 1. Given Bumps & `PdaSeedSpecExt` -/

/-- Where a check with a GIVEN bump takes the bump from. The same seeds have a valid address for about half
    of all bumps, so such a check does not make the account unique for its seeds. To check a record that must
    be unique, use `PdaCheck` (`DslPdaCanonical`), which finds the canonical address and has no bump to choose.
    That is the default. A given bump is the exception, for hot paths that cannot pay for the search.

    There is no bump from the instruction: the caller could choose among the valid addresses, and with a vote record
    `[tag, proposal, voter]` one voter could own several records and vote several times. For the same reason, a
    stored bump must have been found by the search when it was stored. -/
inductive PdaBump (ι : Type) where
  /-- A bump fixed in the program. The account is unique for its seeds, because no caller can change it. -/
  | const (b : UInt8)
  /-- A bump stored in an account, for hot paths. Safe for unique records only if the bump was found canonically
      when the record was created (`PdaCheck` returns it), the record is bound to that address, and no handler
      changes the stored bump later. -/
  | field (i : ι) (off : UInt64)

/-- Seeds together with a given bump. See `PdaBump` for when a given bump is safe. -/
structure PdaSeedSpecExt (ι : Type) extends PdaSeeds ι where
  bump  : PdaBump ι

namespace PdaBump
variable {ι : Type}

def byte (x : Query.Inputs ι) : PdaBump ι → UInt8
  | .const b => b
  | .field i off => byteArrayRead (x.acct i).data off.toNat

def fits (x : Query.Inputs ι) : PdaBump ι → Prop
  | .const _ => True
  | .field i off => Query.Fits x i off 1

def ptrAbove (p : Query.Cursor ι) (sp : UInt64) : PdaBump ι → Prop
  | .const _ => True
  | .field i off =>
    sp.toNat ≤ (AccountView.dataPtr (p.slot i) + off).toNat ∧
    (AccountView.dataPtr (p.slot i) + off).toNat + 1 ≤ 2 ^ 64

@[inline] def ptr (p : Query.Cursor ι) (constPtr : Ptr) : PdaBump ι → Ptr
  | .const _ => constPtr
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

/-- Runtime bounds check for a `PdaBump` before it is read from an account. -/
@[inline] def PdaBump.requireFits {ι : Type} (bump : PdaBump ι) (p : Query.Cursor ι)
    (err : UInt64) : SolanaM Unit :=
  match bump with
  | .const _ => pure ()
  | .field i off => do
    let sz ← AccountView.dataLen (p.slot i)
    requireSpanFits sz off 1 err

/-- Bounds checks for the program id and all seeds. -/
@[inline] def PdaSeeds.requireFits {ι : Type} (seeds : PdaSeeds ι) (p : Query.Cursor ι)
    (err : UInt64) : SolanaM Unit := do
  requireKeyFits seeds.prog p err
  seeds.seed1.requireFits p err
  seeds.seed2.requireFits p err
  seeds.seed3.requireFits p err

/-- INTERNAL. Write the seed table WITHOUT checking that the seeds lie inside their accounts and the instruction: the
    caller must run `PdaSeeds.requireFits` first. Allocates 144 bytes on the stack and returns the buffer. Five
    `(pointer, length)` entries (tag, 3 seeds, bump) sit at `+0`, room for an address at `+80`, the tag at `+112`,
    `bumpVal` at `+116`, and the constant seeds at `+120`. `bumpPtr` gives the bump entry its pointer. A `.none` seed
    is an empty entry. -/
@[inline] def PdaSeeds.writeTable {ι : Type} (seeds : PdaSeeds ι) (p : Query.Cursor ι)
    (bumpPtr : Ptr → Ptr) (bumpVal : UInt8) : SolanaM Ptr := do
  let buf ← stackAlloc 144
  storeU64 buf 0 (buf + 112)
  storeU64 buf 8 4
  let (s1Ptr, s1Len) := seeds.seed1.pair p (buf + 112) (buf + 120)
  storeU64 buf 16 s1Ptr
  storeU64 buf 24 s1Len
  let (s2Ptr, s2Len) := seeds.seed2.pair p (buf + 112) (buf + 128)
  storeU64 buf 32 s2Ptr
  storeU64 buf 40 s2Len
  let (s3Ptr, s3Len) := seeds.seed3.pair p (buf + 112) (buf + 136)
  storeU64 buf 48 s3Ptr
  storeU64 buf 56 s3Len
  storeU64 buf 64 (bumpPtr buf)
  storeU64 buf 72 1
  storeU32 buf 112 seeds.tag
  storeU8 buf 116 bumpVal
  storeU64 buf 120 seeds.seed1.constVal
  storeU64 buf 128 seeds.seed2.constVal
  storeU64 buf 136 seeds.seed3.constVal
  return buf

/-- Stack-only (`0B` heap, `144B` stack) `SolanaM` lowering via `sol_create_program_address`
    with overflow-safe runtime bounds checks before reading any ix/field seed or bump. -/
@[inline] def requirePdaMatchesExt {ι : Type} (spec : PdaSeedSpecExt ι) (expected : Query.Key ι)
    (p : Query.Cursor ι) (err : UInt64 := Err.invalidSeeds) : SolanaM Unit := do
  spec.toPdaSeeds.requireFits p err
  spec.bump.requireFits p err
  requireKeyFits expected p err
  let buf ← spec.toPdaSeeds.writeTable p (fun buf => spec.bump.ptr p (buf + 116)) spec.bump.constVal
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
  | field i off =>
    simp only [PdaBump.requireFits, Bind.bind, SolanaM.bind, hDec.size i,
      PdaBump.fits, Query.Fits, AccountRegion.fits]
    exact requireSpanFits_eq (UInt64.ofNat (x.acct i).data.size) off 1 err s

theorem PdaSeeds.requireFits_eq {ι : Type} {l : Nat} {x : Query.Inputs ι} {p : Query.Cursor ι}
    {s : SvmState} (hDec : Query.Decodes l x p s) (seeds : PdaSeeds ι) (err : UInt64) :
    (seeds.fits x → seeds.requireFits p err s = .ok () s) ∧
    (¬ seeds.fits x → seeds.requireFits p err s = .err err s) := by
  unfold PdaSeeds.requireFits
  simp only [Bind.bind, SolanaM.bind]
  by_cases hP : seeds.prog.fits x
  · simp only [(requireKeyFits_eq hDec seeds.prog err).1 hP]
    by_cases h1 : seeds.seed1.fits x
    · simp only [(requireItemFits_eq hDec seeds.seed1 err).1 h1]
      by_cases h2 : seeds.seed2.fits x
      · simp only [(requireItemFits_eq hDec seeds.seed2 err).1 h2]
        exact ⟨fun h => (requireItemFits_eq hDec seeds.seed3 err).1 h.2.2.2,
          fun h => (requireItemFits_eq hDec seeds.seed3 err).2 fun h3 => h ⟨hP, h1, h2, h3⟩⟩
      · simp only [(requireItemFits_eq hDec seeds.seed2 err).2 h2]
        exact ⟨fun h => absurd h.2.2.1 h2, fun _ => trivial⟩
    · simp only [(requireItemFits_eq hDec seeds.seed1 err).2 h1]
      exact ⟨fun h => absurd h.2.1 h1, fun _ => trivial⟩
  · simp only [(requireKeyFits_eq hDec seeds.prog err).2 hP]
    exact ⟨fun h => absurd h.1 hP, fun _ => trivial⟩

/-- Out-of-bounds rejection: if any ix/field seed, bump, or key fails its bounds check,
    `requirePdaMatchesExt` rejects immediately with `err` at the unchanged state `s` (0 stack, 0 syscalls). -/
theorem requirePdaMatchesExt_oob_rejects {ι : Type} {l : Nat} (spec : PdaSeedSpecExt ι)
    (expected : Query.Key ι) (err : UInt64) {x : Query.Inputs ι} {p : Query.Cursor ι} {s : SvmState}
    (hDec : Query.Decodes l x p s) (hOob : ¬ (spec.fits x ∧ expected.fits x)) :
    requirePdaMatchesExt spec expected p err s = .err err s := by
  unfold requirePdaMatchesExt
  simp only [Bind.bind, SolanaM.bind]
  by_cases hS : spec.toPdaSeeds.fits x
  · simp only [(spec.toPdaSeeds.requireFits_eq hDec err).1 hS]
    by_cases hB : spec.bump.fits x
    · simp only [(requireBumpFits_eq hDec spec.bump err).1 hB]
      have hNE : ¬ expected.fits x := fun hE => hOob ⟨⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2, hB⟩, hE⟩
      simp only [(requireKeyFits_eq hDec expected err).2 hNE]
    · simp only [(requireBumpFits_eq hDec spec.bump err).2 hB]
  · simp only [(spec.toPdaSeeds.requireFits_eq hDec err).2 hS]

end LeanSVM.Verify.DslPdaExt

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslPdaExt."
