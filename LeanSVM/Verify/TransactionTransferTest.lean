import LeanSVM.Verify.DslAuto
import LeanSVM.Verify.TransactionTransfer
import LeanSVM.Verify.TransactionVaultTest

/-!
`SplTransferCall.transferred` through `did`: a payment into the vault with a declared `TransferChecked`. A successful
instruction moved exactly the amount, and left every account but the two records and the two token accounts.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.TransactionTransferTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.TransactionVaultTest

/-- Accounts: the two records, the source, the vault, the payer (signer), the mint and the token program. -/
def call : SplTransferCall (Fin 7) UInt64 Unit :=
  { tokProg := 6, src := 2, mint := 5, dst := 3, auth := .signer 4, amount := fun a _ => a,
    decimals := fun _ => 6, programs := .classic }

def pay : VerifiedCpiHandler2 (Fin 7) 9 UInt64 Unit :=
  { deposit with after := fun a _ b p => call.run a b p >>= fun _ => log64 a 0 0 0 0 }

theorem pay_moves_the_amount {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {calls : List CpiCall} (bounds : AgaveTxBounds c ms sg ix)
    (ran : RanCalling (pay.entry getClockSlot Err.invalidAccountData) c ms sg ix pid c' calls) :
    ∃ x : Inputs (Fin 7), ∃ amount : UInt64, Saw x c ms sg ix pid ∧ x.key 4 ∈ sg ∧ pay.read.eval x = .ok amount ∧
      Transferred c c' (x.key 5) (x.key 2) (x.key 3) (x.key 4) amount ∧ ∀ k a, c.accts k = some a →
      k ∉ [x.key 0, x.key 1] → k ∉ [x.key 2, x.key 3] → c'.accts k = some a := by
  obtain ⟨x, amount, _, saw, _, read, _, allowed, moved⟩ :=
    pay.transferred call (rest := fun a _ _ => log64 a 0 0 0 0) (fun _ _ _ _ => rfl)
      (fun _ _ _ => KeepsAccounts.log64 _ _ _ _ _) (by dsl_bounded pay) (by dsl_safe pay) bounds ran
  obtain ⟨signed, transferred, wrote⟩ := moved (eq_of_beq allowed)
  exact ⟨x, amount, saw, signed, read, transferred, fun k a get out free => wrote.kept k a get out free⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.TransactionTransferTest."

end LeanSVM.Verify.TransactionTransferTest
