import LeanSVM.Verify.DslAuto
import LeanSVM.Verify.TransactionTransfer
import LeanSVM.Verify.TransactionVaultTest

/-!
Declared `TransferChecked` calls into a vault and out of it, one signed by the payer and one by the vault's address
(`VerifiedCpiHandler2.transferred`): a successful instruction moved exactly the amount.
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

/-! ### Out of the vault, signed by the vault's address -/

/-- Accounts: the two records, the receiver, the vault, its authority, the mint, the token program and the owner. A
    real program stores the canonical bump of the authority (`lean-svm#137`). This one takes 255 for the test. -/
def payOutCall : SplTransferCall (Fin 8) UInt64 Unit :=
  { tokProg := 6, src := 3, mint := 5, dst := 2, auth := .pda 4 0x746c7576 0 (fun _ => 255), amount := fun a _ => a,
    decimals := fun _ => 6 }

private def record : AccountSpec (Fin 8) := { writable := true, owner := .program, minSize := 8 }

def takeOut : VerifiedCpiHandler2 (Fin 8) 9 UInt64 Unit where
  first    := 0
  second   := 1
  specs    := [(0, record), (1, record), (2, {}), (3, {}), (7, { signer := true })]
  distinct := [(0, 1)]
  read     := Query.arg 1
  compute  := fun _ _ => Pure.pure ()
  fields₁  := fun _ _ _ => Writes.nil
  fields₂  := fun _ _ _ => Writes.nil
  after    := fun a _ b p => payOutCall.run a b p >>= fun _ => Pure.pure ()

/-- A successful withdraw moves exactly the amount from the vault to the receiver, when the program in the token slot
    is SPL Token. The other program that the call accepts is Token-2022, and then nothing is said. -/
theorem takeOut_moves_the_amount {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {calls : List CpiCall} (bounds : AgaveTxBounds c ms sg ix)
    (ran : RanCalling (takeOut.entry getClockSlot Err.invalidAccountData) c ms sg ix pid c' calls) :
    ∃ x : Inputs (Fin 8), ∃ amount : UInt64, Saw x c ms sg ix pid ∧ x.key 7 ∈ sg ∧ takeOut.read.eval x = .ok amount ∧
      (x.key 6 = splTokenProgId → Transferred c c' (x.key 5) (x.key 3) (x.key 2) (x.key 4) amount) := by
  obtain ⟨x, amount, _, saw, sat, read, _, _, moved⟩ :=
    takeOut.transferred payOutCall (rest := fun _ _ _ => Pure.pure ()) (fun _ _ _ _ => rfl)
      (fun _ _ _ => KeepsAccounts.pure ()) (by dsl_bounded takeOut) (by dsl_safe takeOut) bounds ran
  refine ⟨x, amount, saw, saw.signed (sat (7, { signer := true }) (by simp [takeOut])) rfl, read, fun classic => ?_⟩
  exact (moved classic).2.1

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.TransactionTransferTest."

end LeanSVM.Verify.TransactionTransferTest
