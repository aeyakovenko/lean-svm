import LeanSVM.Verify.DslPdaExtCore
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.DslPdaGate

`PdaGate`: what a handler wrapper needs to know about an address check in front of it (`lean-svm#137`).
Both kinds of check become a `PdaGate` by coercion, so each wrapper of `DslPdaExt` and its proof exist once:
- `PdaCheck` (`DslPdaCanonical`): the account is at the canonical address of the seeds.
- `VerifiedPdaCheckExt`: the account is at the address for a given bump. See `PdaBump` for when that is safe.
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

private theorem slotCursor_fieldPtr_above {ι : Type} {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (b : TxSlotBundle c ms sg ix pid ms.length)
    (index : ι → Fin ms.length) (full : ∀ i, b.nonDup (index i) = true)
    (i : ι) (off : UInt64) (w : Nat) (hFit : Query.Fits (Query.inputs c ms sg ix pid index) i off w) :
    STACK_MEM_HI.toNat ≤ (AccountView.dataPtr (b.slotPtr (index i)) + off).toNat ∧
    (AccountView.dataPtr (b.slotPtr (index i)) + off).toNat + w ≤ 2 ^ 64 := by
  have hf := slotFacts b (index i).isLt (full i)
  have hA1 : STACK_MEM_HI.toNat ≤ (AccountView.dataPtr (b.slotPtr (index i))).toNat := hf.dataSpan.1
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

theorem VerifiedPdaCheckExt.ptrsAbove_slotCursor {ι : Type} {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} (chk : VerifiedPdaCheckExt ι)
    (b : TxSlotBundle c ms sg ix pid ms.length) (index : ι → Fin ms.length)
    (full : ∀ i, b.nonDup (index i) = true) {sp : UInt64} (hSpHi : sp.toNat ≤ STACK_MEM_HI.toNat)
    (hBnd : chk.bounded (Query.inputs c ms sg ix pid index)) :
    chk.ptrsAbove (Query.slotCursor b index) sp := by
  have hS := chk.spec.toPdaSeeds.ptrsAbove_slotCursor b index full hSpHi
    ⟨hBnd.1.1, hBnd.1.2.1, hBnd.1.2.2.1, hBnd.1.2.2.2.1⟩
  have hB : chk.spec.bump.ptrAbove (Query.slotCursor b index) sp := by
    have hFit := hBnd.1.2.2.2.2
    cases hBm : chk.spec.bump with
    | const _ => trivial
    | ix off =>
      rw [hBm] at hFit
      obtain ⟨h1, h2⟩ := slotCursor_ixPtr_above b off 1 (b.ixSlice_len_toNat ▸ hFit)
      exact ⟨Nat.le_trans hSpHi h1, h2⟩
    | field i off =>
      rw [hBm] at hFit
      obtain ⟨h1, h2⟩ := slotCursor_fieldPtr_above b index full i off 1 hFit
      exact ⟨Nat.le_trans hSpHi h1, h2⟩
  obtain ⟨h1, h2⟩ := slotCursor_keyPtr_above b index full chk.expected hBnd.2
  exact ⟨⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2, hB⟩, Nat.le_trans hSpHi h1, h2⟩

/-- An address check that can stand in front of a handler. `run` returns the bump of the checked address,
    `matchesPda` and `bump` say what it decides, and `exec` ties the two together. -/
structure PdaGate (ι : Type) where
  run        : Query.Cursor ι → SolanaM UInt8
  matchesPda : Query.Inputs ι → Bool
  bump       : Query.Inputs ι → UInt8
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
  ptrsAbove_slotCursor : ∀ {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (b : TxSlotBundle c ms sg ix pid ms.length) (index : ι → Fin ms.length),
    (∀ i, b.nonDup (index i) = true) → ∀ {sp : UInt64}, sp.toNat ≤ STACK_MEM_HI.toNat →
    bounded (Query.inputs c ms sg ix pid index) → ptrsAbove (Query.slotCursor b index) sp

/-- Read a given bump back for the handler. -/
@[inline] def PdaBump.read {ι : Type} (bump : PdaBump ι) (p : Query.Cursor ι) : SolanaM UInt8 :=
  match bump with
  | .const b => pure b
  | .ix off => loadU8 p.ix.ptr off
  | .field i off => loadU8 (AccountView.dataPtr (p.slot i)) off

private theorem loadU8_of_mem {s t : SvmState} {p off : Ptr} {v : UInt8} (hMem : t.mem (p + off) = s.mem (p + off))
    (h : loadU8 p off s = .ok v s) : loadU8 p off t = .ok v t := by
  simp only [loadU8, rawLoadU8, SvmState.readU8, SvmStep.ok.injEq] at h ⊢
  exact ⟨hMem.trans h.1, trivial⟩

private theorem PdaBump.read_eq {ι : Type} {l : Nat} (bump : PdaBump ι) {x : Query.Inputs ι} {p : Query.Cursor ι}
    {s t : SvmState} (hDec : Query.Decodes l x p s) (hFit : bump.fits x) (hPtr : bump.ptrAbove p s.stackSp)
    (hAbove : ∀ a : Ptr, s.stackSp.toNat ≤ a.toNat → t.mem a = s.mem a) :
    bump.read p t = .ok (bump.byte x) t := by
  cases bump with
  | const _ => rfl
  | ix off =>
    refine loadU8_of_mem (hAbove _ hPtr.1) (hDec.argByteAt off (Nat.le_trans hFit ?_))
    rw [UInt64.toNat_ofNat']
    exact Nat.mod_le _ _
  | field i off => exact loadU8_of_mem (hAbove _ hPtr.1) (hDec.byte i off hFit)

/-- The check with a given bump as a gate. -/
@[reducible, inline] def VerifiedPdaCheckExt.gate {ι : Type} (chk : VerifiedPdaCheckExt ι) : PdaGate ι where
  run p := do
    chk.run p
    chk.spec.bump.read p
  matchesPda := chk.matchesPda
  bump x := chk.spec.bump.byte x
  err := chk.err
  bounded := chk.bounded
  ptrsAbove := chk.ptrsAbove
  exec := fun {l x p s} hDec hBnd hRoom hAlign hPtrs => by
    obtain ⟨s', hRun, hFrame, hMeta, hSp, hAbove⟩ :=
      requirePdaMatchesExt_exec chk.spec chk.expected chk.err hDec hBnd hRoom hAlign hPtrs
    refine ⟨s', ?_, hFrame, hMeta, hSp, hAbove⟩
    have hRun' : chk.run p s = if chk.matchesPda x then .ok () s' else .err chk.err s' := hRun
    simp only [Bind.bind, SolanaM.bind, hRun']
    cases chk.matchesPda x with
    | false => rfl
    | true => exact chk.spec.bump.read_eq hDec hBnd.1.2.2.2.2 hPtrs.1.2.2.2.2 hAbove
  oob_rejects := fun hDec hOob => by
    simp only [Bind.bind, SolanaM.bind, chk.oob_rejects hDec hOob]
  ptrsAbove_slotCursor := chk.ptrsAbove_slotCursor

instance {ι : Type} : Coe (VerifiedPdaCheckExt ι) (PdaGate ι) := ⟨VerifiedPdaCheckExt.gate⟩

end LeanSVM.Verify.DslPdaExt

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslPdaExt."
