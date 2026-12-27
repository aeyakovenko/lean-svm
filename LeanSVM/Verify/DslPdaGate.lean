import LeanSVM.Verify.DslQuiet
import LeanSVM.Verify.DslUnrollAttr
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.DslPdaGate

`PdaGate`: what a handler wrapper needs to know about an address check in front of it (`lean-svm#137`).
Every kind of check becomes a `PdaGate`, so each wrapper of `DslPdaExt` and its proof exist once. `PdaCheck`
(`DslPdaCanonical`) is the check to use: the account is at the one canonical address of the seeds.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslPdaExt

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward TxCommitFrame
open LeanSVM.Verify.DslPdaQuery

private theorem slotCursor_ixPtr_above {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (b : TxSlotBundle c ms sg ix pid ms.length)
    (off : UInt64) (w : Nat) (hFit : off.toNat + w ≤ ix.size) :
    STACK_MEM_HI.toNat ≤ (b.ixSlice.ptr + off).toNat ∧ (b.ixSlice.ptr + off).toNat + w ≤ 2 ^ 64 := by
  have hStackAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hBound := b.validInput.noWrap
  have hAfter : (afterAccsPtr ACC_MEM_LO b.specs).toNat = ACC_MEM_LO.toNat + 8 + totalAccsBytes b.specs :=
    b.validInput.accPtr_toNat (Nat.le_refl _)
  have hIxLen : (UInt64.ofNat ix.size).toNat = ix.size := b.ixSlice_len_toNat
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hIxPtr : b.ixSlice.ptr.toNat = (afterAccsPtr ACC_MEM_LO b.specs).toNat + 8 := by
    change (afterAccsPtr ACC_MEM_LO b.specs + 8).toNat = _
    rw [u64_add_toNat_noWrap (by omega), h8]
  have hOff : (b.ixSlice.ptr + off).toNat = b.ixSlice.ptr.toNat + off.toNat :=
    u64_add_toNat_noWrap (by omega)
  omega

theorem slotCursor_fieldPtr_above {ι : Type} {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (b : TxSlotBundle c ms sg ix pid ms.length)
    (index : ι → Fin ms.length) (full : ∀ i, b.nonDup (index i) = true)
    (i : ι) (off : UInt64) (w : Nat) (hFit : Query.Fits (Query.inputs c ms sg ix pid index) i off w) :
    STACK_MEM_HI.toNat ≤ (AccountView.dataPtr (b.slotPtr (index i)) + off).toNat ∧
    (AccountView.dataPtr (b.slotPtr (index i)) + off).toNat + w ≤ 2 ^ 64 := by
  have hf := slotFacts b (index i).isLt (full i)
  have hA1 : STACK_MEM_HI.toNat ≤ (AccountView.dataPtr (b.slotPtr (index i))).toNat :=
    stackHi_le_of_accLo hf.dataSpan.1
  have hA2 : (AccountView.dataPtr (b.slotPtr (index i))).toNat +
      (UInt64.ofNat (b.acct (index i)).data.size).toNat < 2 ^ 64 := hf.dataSpan.2
  have hFit' : off.toNat + w ≤ (UInt64.ofNat (b.acct (index i)).data.size).toNat := hFit
  have hFp : (AccountView.dataPtr (b.slotPtr (index i)) + off).toNat =
      (AccountView.dataPtr (b.slotPtr (index i))).toNat + off.toNat :=
    u64_add_toNat_noWrap (by omega)
  omega

/-- Every key, instruction and account pointer of a fitting seed description lies above the stack. -/
theorem PdaSeeds.ptrsAbove_slotCursor {ι : Type} {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} (seeds : PdaSeeds ι)
    (b : TxSlotBundle c ms sg ix pid ms.length) (index : ι → Fin ms.length)
    (full : ∀ i, b.nonDup (index i) = true) {sp : UInt64} (hSpHi : sp.toNat ≤ STACK_MEM_HI.toNat)
    (hFits : seeds.fits (Query.inputs c ms sg ix pid index)) :
    seeds.ptrsAbove (Query.slotCursor b index) sp := by
  have liftItem : ∀ (it : PdaSeedItem ι), it.fits (Query.inputs c ms sg ix pid index) →
      it.ptrAbove (Query.slotCursor b index) sp := fun it hit => by
    cases it with
    | none => trivial
    | key k =>
      obtain ⟨h1, h2⟩ := slotCursor_keyPtr_above b index full k hit
      exact ⟨Nat.le_trans hSpHi h1, h2⟩
    | u64Ix off =>
      obtain ⟨h1, h2⟩ := slotCursor_ixPtr_above b off 8 (b.ixSlice_len_toNat ▸ hit)
      exact ⟨Nat.le_trans hSpHi h1, h2⟩
    | u64Field i off =>
      obtain ⟨h1, h2⟩ := slotCursor_fieldPtr_above b index full i off 8 hit
      exact ⟨Nat.le_trans hSpHi h1, h2⟩
    | u64Const _ => trivial
  obtain ⟨h1, h2⟩ := slotCursor_keyPtr_above b index full seeds.prog hFits.1
  exact ⟨⟨Nat.le_trans hSpHi h1, h2⟩, liftItem _ hFits.2.1, liftItem _ hFits.2.2.1, liftItem _ hFits.2.2.2⟩

/-- `key` is a valid address of the program `prog`: the one that the runtime derives from `seeds` and `bump`. -/
def IsProgramAddress (seeds : List UInt8) (bump : UInt8) (prog key : Pubkey) : Prop :=
  Sha256.hash (seeds ++ [bump] ++ pubkeyToBytes prog ++ pdaMarkerBytes) = pubkeyToBytes key ∧
    Ed25519.isOffCurveBytes (pubkeyToBytes key) = true

/-- An address check that can stand in front of a handler. `run` returns the bump of the checked address,
    `matchesPda` and `bump` say what it decides, and `exec` ties the two together. `sound` says that an address was
    checked at all: `key` is the program address of `seeds` and this bump. It does not say that this is the one address
    of the seeds: that is what `PdaCheck` is for. -/
structure PdaGate (ι : Type) where
  run        : Query.Cursor ι → SolanaM UInt8
  matchesPda : Query.Inputs ι → Bool
  bump       : Query.Inputs ι → UInt8
  /-- The key that the check is about. -/
  key        : Query.Key ι
  /-- The seeds of this address, without the bump. -/
  seeds      : PdaSeeds ι
  sound      : ∀ x, matchesPda x = true →
    IsProgramAddress (seeds.flatBytes x) (bump x) (seeds.prog.get x) (key.get x)
  err        : UInt64
  /-- Every seed and key that the check reads lies inside its account or the instruction. -/
  bounded    : Query.Inputs ι → Prop
  ptrsAbove  : Query.Cursor ι → UInt64 → Prop
  exec : ∀ {l : Nat} {x : Query.Inputs ι} {p : Query.Cursor ι} {s : SvmState},
    Query.Decodes l x p s → bounded x →
    (STACK_MEM_LO.toNat + 144 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat) →
    s.stackSp.toNat % 8 = 0 → ptrsAbove p s.stackSp →
    ∃ s' : SvmState, run p s = (if matchesPda x then .ok (bump x) s' else .err err s') ∧
      MemStackOr s s' (fun _ => False) ∧ SameMeta s s' ∧ s'.stackSp = s.stackSp - 144 ∧
      ∀ a : Ptr, s.stackSp.toNat ≤ a.toNat → s'.mem a = s.mem a
  oob_rejects : ∀ {l : Nat} {x : Query.Inputs ι} {p : Query.Cursor ι} {s : SvmState},
    Query.Decodes l x p s → ¬ bounded x → run p s = .err err s
  /-- The bounds of the check cover the seeds, for a signer that reads them again, and the key. -/
  fits : ∀ {x : Query.Inputs ι}, bounded x → seeds.fits x ∧ key.fits x
  quiet : ∀ p, Quiet (run p)
  /-- For the accounts of a transaction, with any accounts after the declared ones. -/
  ptrsAbove_slots : ∀ {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (b : TxSlotBundle c ms sg ix pid ms.length) (index : ι → Fin ms.length),
    (∀ i, b.nonDup (index i) = true) → ∀ {sp : UInt64}, sp.toNat ≤ STACK_MEM_HI.toNat →
    ∀ rest entries, bounded { Query.inputs c ms sg ix pid index with rest := entries } →
    ptrsAbove { Query.slotCursor b index with rest := rest } sp

theorem PdaGate.ptrsAbove_slotCursor {ι : Type} (chk : PdaGate ι) {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (b : TxSlotBundle c ms sg ix pid ms.length) (index : ι → Fin ms.length)
    (full : ∀ i, b.nonDup (index i) = true) {sp : UInt64} (hSpHi : sp.toNat ≤ STACK_MEM_HI.toNat)
    (hBnd : chk.bounded (Query.inputs c ms sg ix pid index)) : chk.ptrsAbove (Query.slotCursor b index) sp :=
  chk.ptrsAbove_slots b index full hSpHi _ _ hBnd

end LeanSVM.Verify.DslPdaExt

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslPdaExt."
