import LeanSVM.Verify.DslPdaQueryCore

/-!
# LeanSVM.Verify.DslPdaQuery

`Query`-level PDA check combinator (`lean-svm#128` `#19`):
- `VerifiedPdaCheck` with exact `ok_iff`, `err_iff`, and `ok_frame` (`MemStackOr` + metadata preservation).
- `slotCursor_keyPtr_above` & `VerifiedPdaCheck.ptrsAbove_slotCursor`: automatic pointer discharge on `TxSlotBundle`.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslPdaQuery

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward TxCommitFrame
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler

/-! ### 1. `VerifiedPdaCheck` Combinator & Exact `iff` Soundness -/

structure VerifiedPdaCheck (ι : Type) where
  spec     : PdaSeedSpec ι
  expected : Query.Key ι
  err      : UInt64 := Err.invalidSeeds

namespace VerifiedPdaCheck
variable {ι : Type}

def matchesPda (chk : VerifiedPdaCheck ι) (x : Query.Inputs ι) : Bool :=
  pdaMatchesBytes (chk.spec.seedList x) (chk.spec.prog.get x) (chk.expected.get x)

def eval (chk : VerifiedPdaCheck ι) (x : Query.Inputs ι) : Except UInt64 Unit :=
  if chk.matchesPda x then .ok () else .error chk.err

def bounded (chk : VerifiedPdaCheck ι) (x : Query.Inputs ι) : Prop :=
  chk.spec.fits x ∧ chk.expected.fits x

def ptrsAbove (chk : VerifiedPdaCheck ι) (p : Query.Cursor ι) (sp : UInt64) : Prop :=
  chk.spec.ptrsAbove p sp ∧ sp.toNat ≤ (chk.expected.ptr p).toNat ∧ (chk.expected.ptr p).toNat + 32 ≤ 2 ^ 64

@[inline] def run (chk : VerifiedPdaCheck ι) (p : Query.Cursor ι) : SolanaM Unit :=
  requirePdaMatches chk.spec chk.expected p chk.err

theorem ok_iff {l : Nat} (chk : VerifiedPdaCheck ι) {x : Query.Inputs ι} {p : Query.Cursor ι} {s : SvmState}
    (hDec : Query.Decodes l x p s) (hBnd : chk.bounded x)
    (hRoom : STACK_MEM_LO.toNat + 112 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAlign : s.stackSp.toNat % 8 = 0) (hPtrs : chk.ptrsAbove p s.stackSp) :
    (∃ s', chk.run p s = .ok () s') ↔ chk.matchesPda x = true := by
  obtain ⟨s', hRun, _, _, _, _⟩ :=
    requirePdaMatches_exec chk.spec chk.expected chk.err hDec hBnd hRoom hAlign hPtrs
  change (∃ t, requirePdaMatches chk.spec chk.expected p chk.err s = .ok () t) ↔ _
  rw [hRun]
  cases hM : chk.matchesPda x with
  | false =>
    have hM' : pdaMatchesBytes (chk.spec.seedList x) (chk.spec.prog.get x) (chk.expected.get x) = false := hM
    simp [hM']
  | true =>
    have hM' : pdaMatchesBytes (chk.spec.seedList x) (chk.spec.prog.get x) (chk.expected.get x) = true := hM
    simp [hM']

theorem err_iff {l : Nat} (chk : VerifiedPdaCheck ι) {x : Query.Inputs ι} {p : Query.Cursor ι} {s : SvmState}
    (hDec : Query.Decodes l x p s) (hBnd : chk.bounded x)
    (hRoom : STACK_MEM_LO.toNat + 112 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAlign : s.stackSp.toNat % 8 = 0) (hPtrs : chk.ptrsAbove p s.stackSp) :
    (∃ s', chk.run p s = .err chk.err s') ↔ chk.matchesPda x = false := by
  obtain ⟨s', hRun, _, _, _, _⟩ :=
    requirePdaMatches_exec chk.spec chk.expected chk.err hDec hBnd hRoom hAlign hPtrs
  change (∃ t, requirePdaMatches chk.spec chk.expected p chk.err s = .err chk.err t) ↔ _
  rw [hRun]
  cases hM : chk.matchesPda x with
  | false =>
    have hM' : pdaMatchesBytes (chk.spec.seedList x) (chk.spec.prog.get x) (chk.expected.get x) = false := hM
    simp [hM']
  | true =>
    have hM' : pdaMatchesBytes (chk.spec.seedList x) (chk.spec.prog.get x) (chk.expected.get x) = true := hM
    simp [hM']

theorem ok_frame {l : Nat} (chk : VerifiedPdaCheck ι) {x : Query.Inputs ι} {p : Query.Cursor ι} {s s' : SvmState}
    (hDec : Query.Decodes l x p s) (hBnd : chk.bounded x)
    (hRoom : STACK_MEM_LO.toNat + 112 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAlign : s.stackSp.toNat % 8 = 0) (hPtrs : chk.ptrsAbove p s.stackSp)
    (hOk : chk.run p s = .ok () s') :
    chk.matchesPda x = true ∧ MemStackOr s s' (fun _ => False) ∧
    SameMeta s s' ∧ s'.stackSp = s.stackSp - 112 := by
  obtain ⟨t, hRun, hFrame, hMeta, hSp, _⟩ :=
    requirePdaMatches_exec chk.spec chk.expected chk.err hDec hBnd hRoom hAlign hPtrs
  change requirePdaMatches chk.spec chk.expected p chk.err s = .ok () s' at hOk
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

end VerifiedPdaCheck

/-! ### 2. `TxSlotBundle` Cursor Bridge -/

theorem slotCursor_keyPtr_above {ι : Type} {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (b : TxSlotBundle c ms sg ix pid ms.length)
    (index : ι → Fin ms.length) (full : ∀ i, b.nonDup (index i) = true)
    (k : Query.Key ι) (hFit : k.fits (Query.inputs c ms sg ix pid index)) :
    STACK_MEM_HI.toNat ≤ (k.ptr (Query.slotCursor b index)).toNat ∧
    (k.ptr (Query.slotCursor b index)).toNat + 32 ≤ 2 ^ 64 := by
  have hStackAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h40 : (40 : UInt64).toNat = 40 := rfl
  cases k with
  | program =>
    have hBound := b.validInput.noWrap
    have hAfter : (afterAccsPtr ACC_MEM_LO b.specs).toNat = ACC_MEM_LO.toNat + 8 + totalAccsBytes b.specs :=
      b.validInput.accPtr_toNat (Nat.le_refl _)
    have hIxLen : (UInt64.ofNat ix.size).toNat = ix.size := b.ixSlice_len_toNat
    have hIxPtr : b.ixSlice.ptr.toNat = (afterAccsPtr ACC_MEM_LO b.specs).toNat + 8 := by
      change (afterAccsPtr ACC_MEM_LO b.specs + 8).toNat = _
      rw [u64_add_toNat_noWrap (by omega), h8]
    have hProg : b.progIdPtr.toNat = b.ixSlice.ptr.toNat + ix.size := by
      change (b.ixSlice.ptr + UInt64.ofNat ix.size).toNat = _
      rw [u64_add_toNat_noWrap (by omega), hIxLen]
    change STACK_MEM_HI.toNat ≤ b.progIdPtr.toNat ∧ b.progIdPtr.toNat + 32 ≤ 2 ^ 64
    omega
  | account i =>
    have hf := slotFacts b (index i).isLt (full i)
    have hFits := hf.fits
    have hAbove := hf.above
    have hKp : (AccountView.keyPtr (b.slotPtr (index i))).toNat = (b.slotPtr (index i)).toNat + 8 := by
      change (b.slotPtr (index i) + 8).toNat = _
      rw [u64_add_toNat_noWrap (by omega), h8]
    change STACK_MEM_HI.toNat ≤ (AccountView.keyPtr (b.slotPtr (index i))).toNat ∧
      (AccountView.keyPtr (b.slotPtr (index i))).toNat + 32 ≤ 2 ^ 64
    omega
  | owner i =>
    have hf := slotFacts b (index i).isLt (full i)
    have hFits := hf.fits
    have hAbove := hf.above
    have hOp : (AccountView.ownerPtr (b.slotPtr (index i))).toNat = (b.slotPtr (index i)).toNat + 40 := by
      change (b.slotPtr (index i) + 40).toNat = _
      rw [u64_add_toNat_noWrap (by omega), h40]
    change STACK_MEM_HI.toNat ≤ (AccountView.ownerPtr (b.slotPtr (index i))).toNat ∧
      (AccountView.ownerPtr (b.slotPtr (index i))).toNat + 32 ≤ 2 ^ 64
    omega
  | field i off =>
    have hf := slotFacts b (index i).isLt (full i)
    have hA1 : STACK_MEM_HI.toNat ≤ (AccountView.dataPtr (b.slotPtr (index i))).toNat :=
      stackHi_le_of_accLo hf.dataSpan.1
    have hA2 : (AccountView.dataPtr (b.slotPtr (index i))).toNat +
        (UInt64.ofNat (b.acct (index i)).data.size).toNat < 2 ^ 64 := hf.dataSpan.2
    have hFit' : off.toNat + 32 ≤ (UInt64.ofNat (b.acct (index i)).data.size).toNat := hFit
    have hFp : (AccountView.dataPtr (b.slotPtr (index i)) + off).toNat =
        (AccountView.dataPtr (b.slotPtr (index i))).toNat + off.toNat :=
      u64_add_toNat_noWrap (by omega)
    change STACK_MEM_HI.toNat ≤ (AccountView.dataPtr (b.slotPtr (index i)) + off).toNat ∧
      (AccountView.dataPtr (b.slotPtr (index i)) + off).toNat + 32 ≤ 2 ^ 64
    omega

theorem VerifiedPdaCheck.ptrsAbove_slotCursor {ι : Type} {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} (chk : VerifiedPdaCheck ι)
    (b : TxSlotBundle c ms sg ix pid ms.length) (index : ι → Fin ms.length)
    (full : ∀ i, b.nonDup (index i) = true) {sp : UInt64} (hSpHi : sp.toNat ≤ STACK_MEM_HI.toNat)
    (hBnd : chk.bounded (Query.inputs c ms sg ix pid index)) :
    chk.ptrsAbove (Query.slotCursor b index) sp := by
  dsimp only [VerifiedPdaCheck.bounded, PdaSeedSpec.fits] at hBnd
  have lift : ∀ (k : Query.Key ι), k.fits (Query.inputs c ms sg ix pid index) →
      sp.toNat ≤ (k.ptr (Query.slotCursor b index)).toNat ∧
      (k.ptr (Query.slotCursor b index)).toNat + 32 ≤ 2 ^ 64 := fun k hk => by
    obtain ⟨h1, h2⟩ := slotCursor_keyPtr_above b index full k hk
    exact ⟨Nat.le_trans hSpHi h1, h2⟩
  refine ⟨⟨lift chk.spec.prog hBnd.1.1, ?_, ?_⟩, lift chk.expected hBnd.2⟩
  · cases h1 : chk.spec.seed1 with
    | none => trivial
    | some k => exact lift k (by simpa [h1] using hBnd.1.2.1)
  · cases h2 : chk.spec.seed2 with
    | none => trivial
    | some k => exact lift k (by simpa [h2] using hBnd.1.2.2)

end LeanSVM.Verify.DslPdaQuery

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslPdaQuery."
