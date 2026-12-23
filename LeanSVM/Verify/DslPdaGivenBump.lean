import LeanSVM.Verify.DslPdaExtCore
import LeanSVM.Verify.DslPdaCanonical
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.DslPdaGivenBump

INTERNAL: the check with a given bump as a `PdaGate` (`lean-svm#137`). It accepts a valid address for that bump, not
the one address of the seeds, so the audit checker rejects this module in a program: use `PdaCheck`.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslPdaExt

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward TxCommitFrame
open LeanSVM.Verify.DslPdaQuery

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
    | field i off =>
      rw [hBm] at hFit
      obtain ⟨h1, h2⟩ := slotCursor_fieldPtr_above b index full i off 1 hFit
      exact ⟨Nat.le_trans hSpHi h1, h2⟩
  obtain ⟨h1, h2⟩ := slotCursor_keyPtr_above b index full chk.expected hBnd.2
  exact ⟨⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2, hB⟩, Nat.le_trans hSpHi h1, h2⟩

/-- INTERNAL. Read a given bump back for the handler, WITHOUT a bounds check: the caller must run
    `PdaBump.requireFits` first, as `VerifiedPdaCheckExt.gate` does. -/
@[inline] def PdaBump.read {ι : Type} (bump : PdaBump ι) (p : Query.Cursor ι) : SolanaM UInt8 :=
  match bump with
  | .const b => pure b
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
  | field i off => exact loadU8_of_mem (hAbove _ hPtr.1) (hDec.byte i off hFit)

private theorem VerifiedPdaCheckExt.sound {ι : Type} (chk : VerifiedPdaCheckExt ι) (x : Query.Inputs ι)
    (h : chk.matchesPda x = true) :
    ∃ seeds prog, IsProgramAddress seeds (chk.spec.bump.byte x) prog (chk.expected.get x) := by
  unfold VerifiedPdaCheckExt.matchesPda at h
  rw [pdaMatchesBytes_eq_true_iff, PdaSeedSpecExt.flattenSeedBytes_seedList] at h
  exact ⟨chk.spec.toPdaSeeds.flatBytes x, chk.spec.prog.get x, h⟩

/-- The check with a given bump as a gate. -/
@[reducible, inline] def VerifiedPdaCheckExt.gate {ι : Type} (chk : VerifiedPdaCheckExt ι) : PdaGate ι where
  run p := do
    chk.run p
    chk.spec.bump.read p
  matchesPda := chk.matchesPda
  bump x := chk.spec.bump.byte x
  key := chk.expected
  sound := chk.sound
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

/-- INTERNAL, use `PdaCheck.storedBump`. The same seeds and account with a given bump. -/
@[reducible, inline] def PdaCheck.withBump {ι : Type} (chk : PdaCheck ι) (bump : PdaBump ι) :
    VerifiedPdaCheckExt ι where
  spec     := { chk.toPdaSeeds with bump := bump }
  expected := .account chk.account
  err      := chk.err

end LeanSVM.Verify.DslPdaExt

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslPdaExt."
