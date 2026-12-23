import LeanSVM.Verify.DslAuto
import LeanSVM.Verify.TransactionStepCpi
import LeanSVM.Verify.TransactionVaultTest

/-!
`did` for a handler with one call, on the `deposit` of `TransactionVaultTest`: an account that is neither one of its
two records nor passed writable to the token transfer is as before. The authority, which the transfer is passed as a
read-only signer, is such an account.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.TransactionStepCpiTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.TransactionVaultTest

theorem deposit_leaves {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {calls : List CpiCall} (bounds : AgaveTxBounds c ms sg ix)
    (ran : RanCalling (deposit.entry getClockSlot Err.invalidAccountData) c ms sg ix pid c' calls) :
    ∃ x : Inputs (Fin 7), Saw x c ms sg ix pid ∧ x.signer 4 = true ∧ ∀ k a, c.accts k = some a →
      k ∉ [x.key 0, x.key 1] → k ∉ [x.key 2, x.key 3] → c'.accts k = some a := by
  have room : STACK_MEM_LO.toNat + 16 + 256 ≤ (STACK_MEM_HI - 40).toNat := by decide
  obtain ⟨x, _, _, _, saw, sat, _, _, _, _, _, wrote⟩ :=
    deposit.did (spec := transfer) (rest := fun _ _ _ => Pure.pure ()) (fun _ _ _ _ => rfl)
      (fun _ _ _ => KeepsAccounts.pure ()) (by dsl_bounded deposit) (by dsl_safe deposit) rfl
      (fun _ _ _ => Nat.le_of_ble_eq_true rfl) rfl (fun _ _ _ => Nat.le_of_ble_eq_true rfl) (fun _ _ _ => room)
      bounds ran
  refine ⟨x, saw, (sat (4, { signer := true }) (by simp [deposit])).signer rfl, fun k a get out free => ?_⟩
  exact wrote.kept k a get out free

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.TransactionStepCpiTest."

end LeanSVM.Verify.TransactionStepCpiTest
