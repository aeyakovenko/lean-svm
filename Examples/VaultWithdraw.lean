import LeanSVM.Svm.AccountsMacro
import LeanSVM.Verify.PromiseSyntax
import LeanSVM.Verify.SignedClosesForm
import LeanSVM.Verify.TransactionHandlerSigned
import LeanSVM.Verify.TypedRecord
import LeanSVM.Compiler.CertifyDriver
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.TransactionHandlerCall

/-!
# Withdraw from a vault: a signed call with passed accounts, then close

The vault keeps a `Position` for each withdrawal that is due. `Withdraw` asks the core program to pay it out, in the
name of the vault's authority, an address of this program. Core needs the markets to check the payment, and how many
there are differs from call to call: the instruction names up to 8 after its own, and the program hands them on to Core
read-only without looking at them. Then the position is closed, and its rent goes to its owner.

The proofs of the two promises are not written yet: they need `met` and `meets` for passed accounts.
-/
set_option autoImplicit false

namespace Examples.VaultWithdraw
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslPdaExt
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.CallRecord LeanSVM.Verify.Handler

accounts Withdraw := position, owner, authority, payee, core

svm_struct Position marker "POSN" where
  | owed : u64
  | owner : pubkey

svm_record_theorems Position

/-- The program that holds the money. -/
def coreProgram : Pubkey := ⟨99, 0, 0, 0⟩

/-- The vault's authority: the one address of this program with the seed "auth". -/
def authority : PdaCheck (Fin Withdraw.count) where
  tag     := 0x68747561
  account := Withdraw.authority

/-- Core's instruction 1: pay `owed` to `payee`, signed by the authority. The markets go with it.
768 bytes of reserve would hold the call, but the compiler does not certify that. -/
def payOut : BoundCpiSpecExt (Fin Withdraw.count) UInt64 Unit :=
  { BoundCpiSpecExt.unsigned (.const coreProgram) Withdraw.core 1376 16
      (fun owed _ _ => IxBytes.u8 1 (IxBytes.u64 owed IxBytes.nil))
      (fun _ _ _ => BoundEntries.cons Withdraw.authority false true
        (BoundEntries.cons Withdraw.payee true false BoundEntries.nil))
    with passed := some 8 }

/-- The owner signs for a position of theirs. What is owed is read before it is set to zero. -/
@[inline] def withdraw (_now : UInt64) : VerifiedHandlerN 1 (Fin Withdraw.count) 0 UInt64 Unit where
  targets := fun _ => Withdraw.position
  specs := [(Withdraw.position, Position.account { writable := true }),
    (Withdraw.owner, { signer := true, writable := true })]
  errAlias := Err.invalidAccountData
  read := do
    check (← same (Position.q.owner Withdraw.position) (.account Withdraw.owner)) Err.illegalOwner
    Position.q.owed Withdraw.position
  compute := fun _ _ => Pure.pure ()
  fields := fun _ _ _ _ => Position.set [.owed 0]
  event := fun owed _ _ => ⟨1, owed, 0, 0, 0⟩

/-- Write, call Core, close the position into the owner. -/
def entry (input : Ptr) : SolanaM Unit :=
  unroll_entry (Handler.signedClosesEntry authority.gate withdraw 0 Withdraw.owner payOut (input := input))

#eval show Lean.Elab.Command.CommandElabM Unit from do
  match LeanSVM.Compiler.compileEntrypointCertifiedStrict (← Lean.getEnv) ``entry with
  | .ok res =>
    if !res.lowerValid || res.heapBytes != 0 then throwError "{res.lowerValid} {res.heapBytes}"
    IO.println s!"[STRICT-CERT OK] vault withdraw: insns={res.insnCount} stack={res.stackBytes}"
  | .error err => throwError "does not certify: {err}"

/-! ## The promises -/

svm_call Call accounts Withdraw entry entry opcode 1 records position : Position

/-- The accounts after the five. -/
abbrev Call.markets (d : Call) := d.passed id

/-- What the instruction asks. -/
def Allowed (d : Call) : Prop :=
  d.Distinct ∧ d.metas.length ≤ Withdraw.count + 8 ∧
  d.owner.signed ∧ d.owner.writable ∧ d.position.writable ∧
  IsRecord d.position.old d.pid Position.size Position.marker ∧ d.position.before.owner = d.owner.key ∧
  AtCanonical (u32ToLeBytes authority.tag) d.pid d.authority.key

/-- The accounts Core is given: the authority signs, the payee is writable, the markets are read-only. -/
def payAccounts (d : Call) : List (Pubkey × Bool × Bool) :=
  [(d.authority.key, false, true), (d.payee.key, true, false)] ++ d.markets.map fun m => (m.key, false, false)

/-- **A withdrawal that succeeds was allowed, asked Core once for what was owed, and closed the position.** Its rent
went to the owner, and of all addresses only the position, the owner and the payee can hold something else.

Nothing is promised about what Core does with the money, only what it was asked. `owed` is set to zero before the
call. -/
def WithdrawsOnlyIfAllowed : Prop := ∀ d : Call, d.ok →
  Allowed d ∧
  (∃ made, d.calls = [made] ∧
    made.Is coreProgram (payAccounts d) (1 :: u64ToLeBytes d.position.before.owed)) ∧
  d.position.Closed ∧
  d.owner.committed.lamports.toNat = d.owner.old.lamports.toNat + d.position.old.lamports.toNat ∧
  d.OnlyChanges [d.position.key, d.owner.key, d.payee.key]

/-- **An allowed withdrawal succeeds**, if Core accepts the payment once the position says nothing is owed. -/
def AllowedWithdrawsSucceed : Prop := ∀ d : Call, Allowed d →
  d.owner.old.lamports.toNat + d.position.old.lamports.toNat < 2 ^ 64 →
  (∀ c₁, Wrote d.c c₁ d.pid [(d.position.key, (Position.set [.owed 0]).words)] →
    Accepts d.cpi coreProgram (1 :: u64ToLeBytes d.position.before.owed) (payAccounts d) c₁) →
  d.ok

end Examples.VaultWithdraw
