import LeanSVM.Verify.DslCloseSilent
import LeanSVM.Verify.DslPostStage
import LeanSVM.Verify.DslLifecycle

/-!
# LeanSVM.Verify.DslCloseStep

Closing an account as one step of a handler (`lean-svm#141`, `lean-svm#199`). `closeAccountStep` is in
`DslCloseSilent`, which a program may import, and this file says what it does: it leaves nothing at the address
(`Contract.closedState`). `closeAccountIf` does so only under a condition. A hand-written handler that closes an
account uses `closeAccountStep` in place of its own lamport writes.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslCloseExt

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslCloseSilent LeanSVM.Verify.DslPostStage LeanSVM.Verify.DslLifecycle
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward TxCommitFrame

@[inline] def closeAccountIf (cond : Bool) (target dest : AccountView)
    (elseFields : LeanSVM.Writes) : SolanaM Unit :=
  if cond then closeAccountStep target dest
  else elseFields.emit (AccountView.dataPtr target) (pure ())

def closeIfPostState (cond : Bool) (target dest : AccountView)
    (elseFs : Contract.Words) (lam dstLam : UInt64) (s : SvmState) : SvmState :=
  if cond then Contract.closedState target dest (dstLam + lam) s
  else Contract.writeWords (AccountView.dataPtr target) s elseFs

theorem closedState_metaEq (target dest : AccountView) (total : UInt64) (s : SvmState) :
    StageMetaEq s (Contract.closedState target dest total s) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem closedState_logs (target dest : AccountView) (total : UInt64) (s : SvmState) :
    (Contract.closedState target dest total s).logs = s.logs := rfl

theorem closeAccountStep_ok {target dest : AccountView}
    {s : SvmState} {lam dstLam : UInt64}
    (hLamT : AccountView.lamports target s = .ok lam s)
    (hLamD : AccountView.lamports dest s = .ok dstLam s)
    (hNoOv : dstLam.toNat + lam.toNat < 2 ^ 64) :
    closeAccountStep target dest s =
      .ok () (Contract.closedState target dest (dstLam + lam) s) := by
  unfold closeAccountStep
  simp only [Bind.bind, SolanaM.bind, hLamT, hLamD, checkedAdd64, SolanaM.require,
    decide_eq_true_eq, u64_add_ge_self_iff, hNoOv, ↓reduceIte, Pure.pure, SolanaM.pure]
  exact Query.Close.release_run _ _ _ s

theorem closeAccountStep_overflow {target dest : AccountView}
    {s : SvmState} {lam dstLam : UInt64}
    (hLamT : AccountView.lamports target s = .ok lam s)
    (hLamD : AccountView.lamports dest s = .ok dstLam s)
    (hOv : ¬ dstLam.toNat + lam.toNat < 2 ^ 64) :
    closeAccountStep target dest s = .err Err.arithmeticOverflow s := by
  unfold closeAccountStep
  simp only [Bind.bind, SolanaM.bind, hLamT, hLamD, checkedAdd64, SolanaM.require,
    decide_eq_true_eq, u64_add_ge_self_iff, hOv, ↓reduceIte]
  rfl

theorem closeAccountStep_ok_iff {target dest : AccountView}
    {s post : SvmState} {lam dstLam : UInt64}
    (hLamT : AccountView.lamports target s = .ok lam s)
    (hLamD : AccountView.lamports dest s = .ok dstLam s) :
    closeAccountStep target dest s = .ok () post ↔
      dstLam.toNat + lam.toNat < 2 ^ 64 ∧
      post = Contract.closedState target dest (dstLam + lam) s := by
  by_cases hNoOv : dstLam.toNat + lam.toNat < 2 ^ 64
  · rw [closeAccountStep_ok hLamT hLamD hNoOv]
    exact ⟨fun h => (by cases h
                        exact ⟨hNoOv, rfl⟩), fun ⟨_, h⟩ => (by rw [h])⟩
  · rw [closeAccountStep_overflow hLamT hLamD hNoOv]
    exact ⟨fun h => (by cases h), fun ⟨h, _⟩ => absurd h hNoOv⟩

theorem closeAccountIf_ok_iff {cond : Bool} {target dest : AccountView}
    {elseFields : LeanSVM.Writes} {s post : SvmState} {lam dstLam : UInt64}
    (hLamT : cond = true → AccountView.lamports target s = .ok lam s)
    (hLamD : cond = true → AccountView.lamports dest s = .ok dstLam s) :
    closeAccountIf cond target dest elseFields s = .ok () post ↔
      (cond = true → dstLam.toNat + lam.toNat < 2 ^ 64) ∧
      post = closeIfPostState cond target dest elseFields.words lam dstLam s := by
  cases cond with
  | true =>
    simp only [closeAccountIf, closeIfPostState, ↓reduceIte, forall_const]
    exact closeAccountStep_ok_iff (hLamT rfl) (hLamD rfl)
  | false =>
    simp only [closeAccountIf, closeIfPostState, Bool.false_eq_true, ↓reduceIte,
      false_implies, true_and]
    rw [congrFun (elseFields.valid _ _) s, wordStores_eq]
    exact ⟨fun h => (by cases h
                        rfl), fun h => (by rw [h]
                                           rfl)⟩

/-- What a conditional close writes: the close itself, or the data of `target`. -/
theorem closeIfPostState_memStackOr {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {b : TxSlotBundle c ms sg ix pid ms.length}
    {i j : Fin ms.length} {cond : Bool} {elseFs : Contract.Words}
    {lam dstLam : UInt64} (s : SvmState)
    (hi : b.nonDup i = true) (hj : b.nonDup j = true)
    (hFitE : cond = false → Contract.Fits (b.acct i).data.size elseFs) :
    MemStackOr s (closeIfPostState cond (b.slotPtr i) (b.slotPtr j) elseFs lam dstLam s)
      (fun x => Query.Close.dirty b i j x ∨ dirtyData b [i] x) := by
  cases cond with
  | true =>
    have boundI : (b.slotPtr i).toNat + 88 + (b.acct i).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 :=
      (b.slot_info hi).2.1
    have boundJ : (b.slotPtr j).toNat + 88 + (b.acct j).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 :=
      (b.slot_info hj).2.1
    exact (Query.Close.release_exec (b.slotPtr i) (b.slotPtr j) (dstLam + lam) s (by omega)
      (by omega)).mem.weaken fun _ hx => .inl hx
  | false => exact (writeWords_memStackOr s hi (hFitE rfl)).weaken fun _ hx => .inr hx

end LeanSVM.Verify.DslCloseExt

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslCloseExt."
