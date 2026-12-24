import LeanSVM.Svm.AccountsMacro
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.HandlerClosesForm
import LeanSVM.Compiler.Driver
import LeanSVM.Compiler.CertifyDriver
import LeanSVM.Verify.Hygiene

/-!
Regression, elaboration-error, byte-identity, and hygiene test suite for
`LeanSVM.Svm.AccountsMacro` (`lean-svm#179`):
1. `accounts CloseEscrow := escrow, owner, dest` expands to `CloseEscrow.count : Nat := 3`
   and `@[reducible]` `Fin 3` constants `escrow`, `owner`, `dest`.
2. Negative `#guard_msgs` tests for duplicate account names, empty account list, and
   non-atomic account names.
3. Byte-for-byte identical compiled ELF bytes (`compileEntrypoint` AND
   `compileEntrypointCertifiedStrict`, `heapBytes = 0`, `lowerValid = true`) between a
   `dsl_entry` handler written with named constants (`CloseEscrow.*`) and the identical
   handler written with raw `Fin 3` numerals (`0`, `1`, `2`).
4. `Hygiene.auditNamespace` verifies strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace LeanSVM.Verify.DslAccountsMacroTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.DslArith LeanSVM.Verify.DslEvent
open LeanSVM.Verify.DslGenericEntry

/-! ### 1. Negative Elaboration Tests (`#guard_msgs`) -/

/--
error: accounts: duplicate account name 'a'
-/
#guard_msgs in
accounts Dup := a, b, a

/--
error: accounts: expected at least one account name
-/
#guard_msgs in
accounts Empty :=

/--
error: accounts: account name 'a.b' must be a simple identifier
-/
#guard_msgs in
accounts BadQualified := a.b

/--
error: accounts: account name 'count' is reserved
-/
#guard_msgs in
accounts BadCount := escrow, count

/-! ### 1b. Non-Reserved Keyword Regression (`accounts` as Identifier / Binder) -/

def usesAccountsAsBinder (accounts : Nat) : Nat :=
  let accounts := accounts + 1
  accounts

example : usesAccountsAsBinder 41 = 42 := rfl

/-! ### 2. `accounts CloseEscrow := escrow, owner, dest` Expansion Checks -/

accounts CloseEscrow := escrow, owner, dest

example : CloseEscrow.count = 3 := rfl
example : CloseEscrow.escrow = (0 : Fin 3) := rfl
example : CloseEscrow.owner = (1 : Fin 3) := rfl
example : CloseEscrow.dest = (2 : Fin 3) := rfl

/-! ### 3. Byte-for-Byte Identical Compiled ELF Bytes (Named vs Numeric `Fin 3`) -/

def ESCROW_MAGIC : UInt64 := 0x455343524F573031
def ERR_NONZERO  : UInt64 := 0x4102

def mkEscrowSpec (n : Nat) : AccountSpec (Fin n) where
  writable := true
  owner := .program
  minSize := 24
  magic := some (0, ESCROW_MAGIC)

def mkWrSpec (n : Nat) : AccountSpec (Fin n) where
  writable := true

def mkAuthSpec (n : Nat) : AccountSpec (Fin n) where
  signer := true

@[inline] def emptyEscrowNamed (_ : UInt64) : Handler 1 (Fin CloseEscrow.count) 1 Unit Unit where
  targets := fun _ => CloseEscrow.escrow
  specs := [
    (CloseEscrow.escrow, mkEscrowSpec CloseEscrow.count),
    (CloseEscrow.owner, mkAuthSpec CloseEscrow.count),
    (CloseEscrow.dest, mkWrSpec CloseEscrow.count)]
  errAlias := Err.invalidAccountData
  read := do check ((← Query.word CloseEscrow.escrow 8) == 0) ERR_NONZERO
  compute := fun _ _ => Pure.pure ()
  fields := fun _ _ _ _ => Writes.nil
  event := fun _ slot _ => ⟨7, slot, 0, 0, 0⟩

@[inline] def emptyEscrowNumeric (_ : UInt64) : Handler 1 (Fin 3) 1 Unit Unit where
  targets := fun _ => 0
  specs := [
    (0, mkEscrowSpec 3),
    (1, mkAuthSpec 3),
    (2, mkWrSpec 3)]
  errAlias := Err.invalidAccountData
  read := do check ((← Query.word 0 8) == 0) ERR_NONZERO
  compute := fun _ _ => Pure.pure ()
  fields := fun _ _ _ _ => Writes.nil
  event := fun _ slot _ => ⟨7, slot, 0, 0, 0⟩

def closeEscrowNamedEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry (fun now => (emptyEscrowNamed now).closes 0 CloseEscrow.dest) getClockSlot Err.invalidAccountData input

def closeEscrowNumericEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry (fun now => (emptyEscrowNumeric now).closes 0 2) getClockSlot Err.invalidAccountData input

/-- Named and numeric handlers are definitionally equal. -/
theorem emptyEscrow_defeq : emptyEscrowNamed = emptyEscrowNumeric := rfl

/-! ### 5. Byte-for-Byte ELF Identity & Strict Certification Gate -/

run_meta do
  let env ← Lean.getEnv
  -- 5a. Standard optimizing compiler: byte-for-byte identical ELF bytes
  match LeanSVM.Compiler.compileEntrypoint env ``closeEscrowNamedEntry,
        LeanSVM.Compiler.compileEntrypoint env ``closeEscrowNumericEntry with
  | .ok rNamed, .ok rNum =>
    if rNamed.heapBytes != 0 then
      throwError "compileEntrypoint allocated {rNamed.heapBytes}B heap for closeEscrowNamedEntry"
    if rNamed.elfBytes != rNum.elfBytes then
      throwError "ELF byte mismatch between closeEscrowNamedEntry and closeEscrowNumericEntry"
  | .error e, _ => throwError "compileEntrypoint failed for closeEscrowNamedEntry: {e}"
  | _, .error e => throwError "compileEntrypoint failed for closeEscrowNumericEntry: {e}"
  -- 5b. Strict certified compiler: byte-for-byte identical ELF bytes + lowerValid = true
  match LeanSVM.Compiler.compileEntrypointCertifiedStrict env ``closeEscrowNamedEntry,
        LeanSVM.Compiler.compileEntrypointCertifiedStrict env ``closeEscrowNumericEntry with
  | .ok rNamed, .ok rNum =>
    if !rNamed.lowerValid || !rNum.lowerValid then
      throwError "compileEntrypointCertifiedStrict lowerValid=false"
    if rNamed.heapBytes != 0 || rNum.heapBytes != 0 then
      throwError "compileEntrypointCertifiedStrict allocated heap bytes"
    if rNamed.elfBytes != rNum.elfBytes then
      throwError "Certified ELF byte mismatch between closeEscrowNamedEntry and closeEscrowNumericEntry"
  | .error e, _ => throwError "compileEntrypointCertifiedStrict failed for closeEscrowNamedEntry: {e}"
  | _, .error e => throwError "compileEntrypointCertifiedStrict failed for closeEscrowNumericEntry: {e}"

/-! ### 6. Axiom & Statement Hygiene Audit -/

run_meta LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslAccountsMacroTest."

end LeanSVM.Verify.DslAccountsMacroTest
