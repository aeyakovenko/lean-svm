import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.HandlerForm
import LeanSVM.Verify.CertifiedProgramAuto
import LeanSVM.Svm.WitnessKit
import LeanSVM.Compiler.CertifyDriver
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.DslCheckedResultTest

From a certified binary to the chain (`lean-svm#132`): `depositEntry` compiles and certifies, `deposit_certified` speaks
of the binary that comes out, and on concrete accounts a deposit commits and a deposit of 0 is refused.
-/

set_option autoImplicit false

namespace LeanSVM.Verify.DslCheckedResultTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslArith LeanSVM.Verify.DslGenericEntry
open LeanSVM.Svm.WitnessKit
open LeanSVM.Verify.CertifiedProgramAuto LeanSVM.Compiler LeanSVM.Compiler.ProgramMachine
open LeanSVM.Compiler.EntrypointSemantics
def VAULT_MAGIC : UInt64 := 0x434845434B454431
def ERR_ZERO    : UInt64 := 0x4101

def mkVaultSpec (n : Nat) : AccountSpec (Fin n) where
  writable := true
  owner := .program
  minSize := 24
  magic := some (0, VAULT_MAGIC)

def mkAuthSpec (n : Nat) : AccountSpec (Fin n) where
  signer := true

def deposit (_ : UInt64) : Handler 1 (Fin 2) 8 (UInt64 × UInt64) UInt64 where
  targets := fun _ => 0
  specs := [(0, mkVaultSpec 2), (1, mkAuthSpec 2)]
  distinct := [(0, 1)]
  read := do
    let bal ← Query.word 0 8
    let amt ← Query.arg 0
    return (bal, amt)
  compute := fun v _slot => do
    requirePos v.2 ERR_ZERO
    checkedAdd v.1 v.2
  fields := fun _ _ slot newBal => Writes.put 8 newBal (Writes.put 16 slot Writes.nil)
  event := fun v slot newBal => ⟨1, v.1, v.2, newBal, slot⟩

def depositEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry deposit getClockSlot Err.invalidAccountData input

/-- A deposit that succeeds in the model, run by the certified binary `art`: the machine halts with 0, and its memory
    commits to the same chain. `obs` is what the loader and the runtime owe to the binary. -/
theorem deposit_certified {env entry opts sz hex} (art : StrictElfArtifact env entry opts sz hex)
    {lowerPriv : LowerObservation.Input → Ptr → Prop} {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {x : LowerObservation.Input} {post : SvmState} (ptr : x.ptr = ACC_MEM_LO)
    (obs : CursorScratchRuntimeObligations art depositEntry lowerPriv x
      (serializeTxWithCpiSp c ms sg ix pid defaultCpiHandler STACK_MEM_HI))
    (ok : depositEntry ACC_MEM_LO (serializeTxWithCpiSp c ms sg ix pid defaultCpiHandler STACK_MEM_HI) = .ok () post)
    (fit : CommitSlotsInAccMem c ms sg post) :
    ∃ z, MachineHalts art.result.insns art.result.optProg.rodata x z ∧ z.retCode = 0 ∧
      commitTx c ms sg (machineSvmState z) = commitTx c ms sg post := by
  obtain ⟨_, z, -, -, -, -, halts, zero, same, -⟩ := lift_chain_txn_to_certified_elf art ptr obs ok fit
  refine ⟨z, halts, zero, same.trans ?_⟩
  unfold executeChainTxnWithCpiSp
  rw [ok]

/-! ### Two transactions on concrete accounts -/

def pid : Pubkey := ⟨1, 0, 0, 0⟩
def vault : Pubkey := ⟨2, 0, 0, 0⟩
def authority : Pubkey := ⟨7, 0, 0, 0⟩

private def chain : Chain :=
  mkChain [(vault, ⟨vault, pid, 5000, patchFieldList 24 [(0, u64ToLeBytes VAULT_MAGIC), (8, u64ToLeBytes 100)], false⟩),
    (authority, ⟨authority, systemProgId, 1000, ByteArray.empty, false⟩)] 99

/-- The balance and the slot in the vault after a deposit of `amount`, or the error code. -/
private def deposited (amount : UInt64) : Except UInt64 (UInt64 × UInt64) :=
  let metas : List TxAccMeta := [⟨vault, true⟩, ⟨authority, false⟩]
  match depositEntry ACC_MEM_LO (serializeTx chain metas [authority] ⟨(u64ToLeBytes amount).toArray⟩ pid) with
  | .ok _ post =>
    let data := ((commitTx chain metas [authority] post).acctOrEmpty vault).data
    .ok (byteArrayReadU64 data 8, byteArrayReadU64 data 16)
  | .err e _ => .error e

deriving instance DecidableEq for Except

theorem deposit_commits : deposited 50 = .ok (150, 99) := by decide +kernel

theorem zero_refused : deposited 0 = .error ERR_ZERO := by decide +kernel

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let env ← Lean.getEnv
  for nm in [``depositEntry] do
    match LeanSVM.Compiler.compileEntrypointCertifiedStrict env nm with
    | .ok res =>
      if !res.lowerValid then
        throwError "compileEntrypointCertifiedStrict lowerValid=false for {nm}"
      if res.heapBytes != 0 then
        throwError "compileEntrypointCertifiedStrict allocated {res.heapBytes}B heap for {nm}"
      Lean.logInfo m!"[CERTIFIED STRICT] {nm}: insns={res.insnCount} stack={res.stackBytes}B heap={res.heapBytes}B"
    | .error err =>
      throwError "compileEntrypointCertifiedStrict failed for {nm}: {err}"

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslCheckedResultTest."

end LeanSVM.Verify.DslCheckedResultTest
