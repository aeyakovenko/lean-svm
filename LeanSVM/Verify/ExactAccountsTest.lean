import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.HandlerForm
import LeanSVM.Verify.ExactAccounts
import LeanSVM.Verify.Hygiene
import LeanSVM.Svm.AccountsMacro
import LeanSVM.Compiler.Driver
import LeanSVM.Compiler.CertifyDriver

/-!
`dsl_entry exactly`: the number of accounts comes from the declaration, the program passes strict certification, and
an instruction that succeeds passed exactly that many. `svm-runner/tests/exact_accounts.rs` runs it in LiteSVM.
-/

set_option autoImplicit false

namespace LeanSVM.Verify.ExactAccountsTest
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.CheckedDispatch LeanSVM.Verify.DslGenericEntry LeanSVM.Verify.ConstructiveChainAuto

accounts Count := payer, record

def count (_ : UInt64) : Handler 1 (Fin Count.count) 1 UInt64 UInt64 where
  targets := fun _ => Count.record
  specs := [(Count.payer, { signer := true }),
    (Count.record, { writable := true, owner := .program, minSize := 8 })]
  read := Query.word Count.record 0
  compute := fun v _ => Scalar.add v 1
  fields := fun _ _ _ result => Writes.put 0 result Writes.nil
  event := fun _ _ result => ⟨1, result, 0, 0, 0⟩

def openEntry (input : Ptr) : SolanaM Unit := dsl_entry count getClockSlot Err.invalidAccountData input

def exactEntry (input : Ptr) : SolanaM Unit := dsl_entry exactly count getClockSlot Err.invalidAccountData input

theorem exactEntry_eq : exactEntry = exactly 2 (Handler.entry count getClockSlot Err.invalidAccountData) :=
  funext fun input => congrFun (congrArg (exactly 2) (funext fun _ => DslEvent.verifiedBody_eq ..)) input

/-- Opcode 0 takes exactly two accounts, opcode 1 two or more. -/
def table (input : Ptr) : SolanaM Unit :=
  unroll_entry (dispatchRows [(0, exactEntry), (1, openEntry)] Err.invalidInstructionData input)

theorem two_accounts {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {post : SvmState} (bounds : AgaveTxBounds c ms sg ix)
    (run : exactEntry ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () post) :
    ms.length = 2 ∧ Handler.entry count getClockSlot Err.invalidAccountData ACC_MEM_LO (serializeTx c ms sg ix pid) =
      .ok () post := by
  rw [exactEntry_eq] at run
  exact exactly_ok bounds rfl run

theorem three_refused {c : Chain} {a b d : TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (bounds : AgaveTxBounds c [a, b, d] sg ix) :
    exactEntry ACC_MEM_LO (serializeTx c [a, b, d] sg ix pid) =
      .err Err.invalidArgument (serializeTx c [a, b, d] sg ix pid) := by
  rw [exactEntry_eq]
  exact exactly_run bounds rfl

#eval show Lean.Elab.Command.CommandElabM Unit from do
  for nm in [``exactEntry, ``table] do
    if let .error err := LeanSVM.Compiler.compileEntrypointCertifiedStrict (← Lean.getEnv) nm then
      throwError "{nm} must certify: {repr err}"

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.CheckedDispatch."
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.ExactAccountsTest."

end LeanSVM.Verify.ExactAccountsTest
