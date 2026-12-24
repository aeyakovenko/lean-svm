import LeanSVM.Verify.DslUnrollAttr
import LeanSVM.Verify.VerifiedCpiHandler
import LeanSVM.Verify.Token2022Specs
import LeanSVM.Verify.Token2022Cpi
import LeanSVM.Verify.CpiChainStepAuto

/-! The check that an account passed as a program has the address that the handler names. -/
set_option autoImplicit false
namespace LeanSVM.Verify.DslCpiEffect
open LeanSVM LeanSVM.Token2022 LeanSVM.Token2022.ExtensionType LeanSVM.Verify LeanSVM.Verify.Query
  LeanSVM.Verify.HandlerContract LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
  LeanSVM.Verify.Token2022Specs LeanSVM.Verify.SvmPeel LeanSVM.Verify.ConstructiveChainAuto
  LeanSVM.Verify.TxForward TxCommitFrame LeanSVM.Verify.CpiInvokeAuto CpiCommitAuto CpiSlotEffect CpiCallerTransport
open LeanSVM.AccountView (dataPtr)

@[inline, dsl_unroll] def requirePubkeyEq (acc : AccountView) (expected : Pubkey)
    (err : UInt64 := Err.incorrectProgramId) : SolanaM Unit := do
  let key := AccountView.keyPtr acc
  let w0 ← loadU64 key 0
  let w1 ← loadU64 key 8
  let w2 ← loadU64 key 16
  let w3 ← loadU64 key 24
  SolanaM.require (w0 == expected.w0 && w1 == expected.w1 && w2 == expected.w2 && w3 == expected.w3) err
theorem requirePubkeyEq_ok_iff {acc : AccountView} {expected : Pubkey} {err : UInt64} {s s' : SvmState} :
    requirePubkeyEq acc expected err s = .ok () s' ↔ s' = s ∧ accKey s acc = expected := by
  unfold requirePubkeyEq accKey readPubkey
  cases expected with
  | mk _ _ _ _ =>
    simp only [Bind.bind, SolanaM.bind, loadU64, rawLoadU64, u64_add_0, SolanaM.require,
      Bool.and_eq_true, beq_iff_eq, Pubkey.mk.injEq]
    constructor
    · intro h
      split at h
      · next hEq =>
        cases h
        exact ⟨rfl, hEq.1.1.1, hEq.1.1.2, hEq.1.2, hEq.2⟩
      · cases h
    · rintro ⟨rfl, h0, h1, h2, h3⟩
      simp [h0, h1, h2, h3, SolanaM.pure]
end LeanSVM.Verify.DslCpiEffect
