import LeanSVM.Verify.Arguments
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.TransactionHandlerKept
import LeanSVM.Verify.DslAuto
import LeanSVM.Compiler.Driver
import LeanSVM.Compiler.CertifyDriver
import LeanSVM.Verify.Hygiene

/-!
`dsl_entry` on handlers with one, three and four written accounts, without and with the clock:
- each compiled entry point is equal to `Handler.entry ..`, so the theorems about `Handler` speak of it,
- `compileEntrypoint` and `compileEntrypointCertifiedStrict` succeed with `heapBytes = 0` and `lowerValid = true`.
-/
namespace LeanSVM.Verify.DslGenericEntryTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward
open LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslArith LeanSVM.Verify.DslEvent LeanSVM.Verify.DslLoop
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.DslBranch LeanSVM.Verify.DslCpiEffect
open LeanSVM.Verify.DslGenericEntry

def VAULT_MAGIC : UInt64 := 0x47454E4552494331
def POOL_MAGIC  : UInt64 := 0x47454E4552494332
def ERR_ZERO    : UInt64 := 0x3001
def ERR_LOW_BAL : UInt64 := 0x3002

def mkVaultSpec (n : Nat) : AccountSpec (Fin n) where
  writable := true
  owner := .program
  minSize := 24
  magic := some (0, VAULT_MAGIC)

def mkPoolSpec (n : Nat) : AccountSpec (Fin n) where
  writable := true
  owner := .program
  minSize := 24
  magic := some (0, POOL_MAGIC)

def mkAuthSpec (n : Nat) : AccountSpec (Fin n) where
  signer := true

/-! ### 1. One written account, without and with the clock -/

arguments DepositArgs where
  amount : u64 @ 0

def deposit1 (_ : UInt64) : Handler 1 (Fin 2) 8 (UInt64 × UInt64) UInt64 where
  targets := fun _ => 0
  specs := [(0, mkVaultSpec 2), (1, mkAuthSpec 2)]
  distinct := [(0, 1)]
  read := do
    let bal ← Query.word 0 8
    let amt ← DepositArgs.arg.amount
    return (bal, amt)
  compute := fun v _slot => do
    requirePos v.2 ERR_ZERO
    checkedAdd v.1 v.2
  fields := fun _ _ slot newBal => Writes.put 8 newBal (Writes.put 16 slot Writes.nil)
  event := fun v slot newBal => ⟨1, v.1, v.2, newBal, slot⟩

def deposit1NoClockEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry deposit1 noClock Err.invalidAccountData input

def deposit1ClockEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry deposit1 getClockSlot Err.invalidAccountData input

theorem deposit1NoClockEntry_eq :
    deposit1NoClockEntry = Handler.entry deposit1 noClock Err.invalidAccountData :=
  funext fun _ => verifiedBody_eq _ _

theorem deposit1ClockEntry_eq :
    deposit1ClockEntry = Handler.entry deposit1 getClockSlot Err.invalidAccountData :=
  funext fun _ => verifiedBody_eq _ _

theorem parsePrefixFlat_test_eq (n : Nat) (input : Ptr) :
    parsePrefixFlat n input Err.invalidAccountData =
      parsePrefixStrict n input Err.invalidAccountData :=
  parsePrefixFlat_eq_parsePrefixStrict n input Err.invalidAccountData

/-! ### 2. Three and four written accounts -/

def mkDexSpec (n : Nat) : AccountSpec (Fin n) where
  writable := true
  owner := .program
  minSize := 24
  magic := some (0, VAULT_MAGIC + 2)

def settle3 (_ : UInt64) : Handler 3 (Fin 4) 8 (UInt64 × UInt64 × UInt64 × UInt64) (UInt64 × UInt64 × UInt64) where
  targets := vec3 0 1 2
  specs := [(0, mkVaultSpec 4), (1, mkPoolSpec 4), (2, mkDexSpec 4), (3, mkAuthSpec 4)]
  distinct := [(0, 1), (0, 2), (1, 2)]
  read := do
    let a0 ← Query.word 0 8
    let a1 ← Query.word 1 8
    let a2 ← Query.word 2 8
    let amt ← DepositArgs.arg.amount
    return (a0, a1, a2, amt)
  compute := fun r _slot => do
    let (a0, a1, a2, amt) := r
    requirePos amt ERR_ZERO
    let n0 ← checkedSub a0 amt ERR_LOW_BAL
    let n1 ← checkedAdd a1 amt
    let n2 ← checkedAdd a2 1
    return (n0, n1, n2)
  fields := vec3
    (fun _ slot o => Writes.put 8 o.1 (Writes.put 16 slot Writes.nil))
    (fun _ slot o => Writes.put 8 o.2.1 (Writes.put 16 slot Writes.nil))
    (fun _ slot o => Writes.put 8 o.2.2 (Writes.put 16 slot Writes.nil))
  event := fun _ slot o => ⟨4, o.1, o.2.1, o.2.2, slot⟩

arguments FeeArgs where
  notional : u64 @ 0
  fee : u64

def settle4 (_ : UInt64) : Handler 4 (Fin 5) 16
    (UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64)
    (UInt64 × UInt64 × UInt64 × UInt64) where
  targets := vec4 0 1 2 3
  specs := [(0, mkVaultSpec 5), (1, mkVaultSpec 5), (2, mkPoolSpec 5), (3, mkDexSpec 5), (4, mkAuthSpec 5)]
  distinct := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
  read := do
    let cA ← Query.word 0 8
    let cB ← Query.word 1 8
    let oi ← Query.word 2 8
    let fees ← Query.word 3 8
    let notional ← FeeArgs.arg.notional
    let fee ← FeeArgs.arg.fee
    return (cA, cB, oi, fees, notional, fee)
  compute := fun r _slot => do
    let (cA, cB, oi, fees, notional, fee) := r
    let afterN ← checkedSub cA notional ERR_LOW_BAL
    let cA' ← checkedSub afterN fee ERR_LOW_BAL
    let cB' ← checkedAdd cB notional
    let oi' ← checkedAdd oi notional
    let fees' ← checkedAdd fees fee
    return (cA', cB', oi', fees')
  fields := vec4
    (fun _ slot o => Writes.put 8 o.1 (Writes.put 16 slot Writes.nil))
    (fun _ slot o => Writes.put 8 o.2.1 (Writes.put 16 slot Writes.nil))
    (fun _ slot o => Writes.put 8 o.2.2.1 (Writes.put 16 slot Writes.nil))
    (fun _ slot o => Writes.put 8 o.2.2.2 (Writes.put 16 slot Writes.nil))
  event := fun _ slot o => ⟨5, o.1, o.2.1, o.2.2.1, slot⟩

def settle3Entry (input : Ptr) : SolanaM Unit :=
  dsl_entry settle3 getClockSlot Err.invalidAccountData input

def settle4Entry (input : Ptr) : SolanaM Unit :=
  dsl_entry settle4 getClockSlot Err.invalidAccountData input

theorem settle3Entry_eq :
    settle3Entry = Handler.entry settle3 getClockSlot Err.invalidAccountData :=
  funext fun _ => verifiedBody_eq _ _

theorem settle4Entry_eq :
    settle4Entry = Handler.entry settle4 getClockSlot Err.invalidAccountData :=
  funext fun _ => verifiedBody_eq _ _

/-! ### 3. What a successful run did -/

/-- Four written accounts: accounts of other programs are as before. -/
example (pid : Pubkey) : KeepsForeign settle4Entry pid := by
  rw [settle4Entry_eq]
  exact .handler settle4 (fun now => by dsl_safe settle4 now) (fun now => by dsl_bounded settle4 now)
    (fun _ _ _ _ => rfl) _

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let env ← Lean.getEnv
  let targets : List Lean.Name := [
    ``deposit1NoClockEntry,
    ``deposit1ClockEntry,
    ``settle3Entry,
    ``settle4Entry
  ]
  for nm in targets do
    match LeanSVM.Compiler.compileEntrypoint env nm with
    | .ok res =>
      if res.heapBytes != 0 then
        throwError "compileEntrypoint allocated {res.heapBytes} heap bytes for {nm}"
    | .error err =>
      throwError "compileEntrypoint failed for {nm}: {err}"
    match LeanSVM.Compiler.compileEntrypointCertifiedStrict env nm with
    | .ok res =>
      if !res.lowerValid then
        throwError "compileEntrypointCertifiedStrict lowerValid=false for {nm}"
      if res.heapBytes != 0 then
        throwError "compileEntrypointCertifiedStrict allocated {res.heapBytes} heap bytes for {nm}"
      Lean.logInfo m!"[CERTIFIED STRICT] {nm}: insns={res.insnCount} stack={res.stackBytes}B heap={res.heapBytes}B"
    | .error err =>
      throwError "compileEntrypointCertifiedStrict failed for {nm}: {err}"

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslGenericEntry."
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslGenericEntryTest."

end LeanSVM.Verify.DslGenericEntryTest
