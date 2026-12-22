import LeanSVM.Svm.AccountsMacro
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.DslSplForward
import LeanSVM.Compiler.Driver
import LeanSVM.Compiler.CertifyDriver
import LeanSVM.Verify.Hygiene

/-!
Regression, elaboration-error, byte-identity, `iff`, and hygiene test suite for
`LeanSVM.Svm.AccountsMacro` (`lean-svm#179`):
1. `accounts CloseEscrow := escrow, owner, dest` expands to `CloseEscrow.count : Nat := 3`
   and `@[reducible]` `Fin 3` constants `escrow`, `owner`, `dest`.
2. Negative `#guard_msgs` tests for duplicate account names, empty account list, and
   non-atomic account names.
3. Byte-for-byte identical compiled ELF bytes (`compileEntrypoint` AND
   `compileEntrypointCertifiedStrict`, `heapBytes = 0`, `lowerValid = true`) between a
   `dsl_entry` handler written with named constants (`CloseEscrow.*`) and the identical
   handler written with raw `Fin 3` numerals (`0`, `1`, `2`).
4. A `dsl_entry` CPI handler (`depositNamedEntry`) written with `accounts DepositV1 := ...`
   proves the full bidirectional `verifiedCpiHandler2_spl_iff` theorem directly with zero
   extra unfolding steps for the named account constants.
5. `Hygiene.auditNamespace` verifies strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace LeanSVM.Verify.DslAccountsMacroTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.DslArith LeanSVM.Verify.DslEvent
open LeanSVM.Verify.DslGenericEntry LeanSVM.Verify.DslSplForward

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
def VAULT_MAGIC  : UInt64 := 0x5641554C54303031
def POOL_MAGIC   : UInt64 := 0x504F4F4C30303031
def ERR_ZERO     : UInt64 := 0x4101
def ERR_NONZERO  : UInt64 := 0x4102

def mkEscrowSpec (n : Nat) : AccountSpec (Fin n) where
  writable := true
  owner := .program
  minSize := 24
  magic := some (0, ESCROW_MAGIC)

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

def mkWrSpec (n : Nat) : AccountSpec (Fin n) where
  writable := true

def mkAuthSpec (n : Nat) : AccountSpec (Fin n) where
  signer := true

def closeEscrowNamed : VerifiedCloseHandler (Fin CloseEscrow.count) 0 UInt64 Unit where
  target := CloseEscrow.escrow
  dest := CloseEscrow.dest
  specs := [
    (CloseEscrow.escrow, mkEscrowSpec CloseEscrow.count),
    (CloseEscrow.owner, mkAuthSpec CloseEscrow.count),
    (CloseEscrow.dest, mkWrSpec CloseEscrow.count)]
  distinct := [(CloseEscrow.escrow, CloseEscrow.dest)]
  read := Query.word CloseEscrow.escrow 8
  compute := fun bal _slot => requireEq bal 0 ERR_NONZERO
  fields := fun _ slot _ => Writes.put 0 0 (Writes.put 16 slot Writes.nil)
  event := fun _ slot _ lam => ⟨7, lam, slot, 0, 0⟩

def closeEscrowNumeric : VerifiedCloseHandler (Fin 3) 0 UInt64 Unit where
  target := 0
  dest := 2
  specs := [
    (0, mkEscrowSpec 3),
    (1, mkAuthSpec 3),
    (2, mkWrSpec 3)]
  distinct := [(0, 2)]
  read := Query.word 0 8
  compute := fun bal _slot => requireEq bal 0 ERR_NONZERO
  fields := fun _ slot _ => Writes.put 0 0 (Writes.put 16 slot Writes.nil)
  event := fun _ slot _ lam => ⟨7, lam, slot, 0, 0⟩

def closeEscrowNamedEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry closeEscrowNamed getClockSlot Err.invalidAccountData input

def closeEscrowNumericEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry closeEscrowNumeric getClockSlot Err.invalidAccountData input

theorem closeEscrowNamedEntry_eq :
    closeEscrowNamedEntry = closeEscrowNamed.entry getClockSlot Err.invalidAccountData :=
  funext fun _ => verifiedBody_eq _ _

theorem closeEscrowNumericEntry_eq :
    closeEscrowNumericEntry = closeEscrowNumeric.entry getClockSlot Err.invalidAccountData :=
  funext fun _ => verifiedBody_eq _ _

/-- Named and numeric handlers are definitionally equal. -/
theorem closeEscrow_defeq : closeEscrowNamed = closeEscrowNumeric := rfl

/-! ### 4. `dsl_entry` Handler with Named Constants Proves Usual `iff` Directly -/

accounts DepositV1 := vault, pool, tokProg, src, mint, dst, auth

def depositCallNamed :
    SplTransferCall (Fin DepositV1.count) (UInt64 × UInt64 × UInt64) (UInt64 × UInt64) where
  tokProg := DepositV1.tokProg
  src := DepositV1.src
  mint := DepositV1.mint
  dst := DepositV1.dst
  auth := .signer DepositV1.auth
  amount := fun r _ => r.2.2
  decimals := fun _ => 6

def depositNamedHandler :
    VerifiedCpiHandler2 (Fin DepositV1.count) 8 (UInt64 × UInt64 × UInt64) (UInt64 × UInt64) where
  first := DepositV1.vault
  second := DepositV1.pool
  specs := [
    (DepositV1.vault, mkVaultSpec DepositV1.count),
    (DepositV1.pool, mkPoolSpec DepositV1.count),
    (DepositV1.src, mkWrSpec DepositV1.count),
    (DepositV1.dst, mkWrSpec DepositV1.count),
    (DepositV1.auth, mkAuthSpec DepositV1.count)]
  distinct := [(DepositV1.vault, DepositV1.pool), (DepositV1.src, DepositV1.dst)]
  read := do
    let vBal ← Query.word DepositV1.vault 8
    let pBal ← Query.word DepositV1.pool 8
    let amt ← Query.arg 0
    return (vBal, pBal, amt)
  compute := fun r _slot => do
    requirePos r.2.2 ERR_ZERO
    let vNew ← checkedAdd r.1 r.2.2
    let pNew ← checkedAdd r.2.1 r.2.2
    return (vNew, pNew)
  fields₁ := fun _ slot o => Writes.put 8 o.1 (Writes.put 16 slot Writes.nil)
  fields₂ := fun _ slot o => Writes.put 8 o.2 (Writes.put 16 slot Writes.nil)
  after := splAfter depositCallNamed

def depositNamedEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry depositNamedHandler getClockSlot Err.invalidAccountData input

theorem depositNamedEntry_eq :
    depositNamedEntry = depositNamedHandler.entry getClockSlot Err.invalidAccountData :=
  funext fun _ => verifiedBody_eq _ _

private theorem fits24 (v1 v2 : UInt64) :
    Contract.Fits 24 (Writes.put 8 v1 (Writes.put 16 v2 Writes.nil)).words := by
  intro f hf
  simp only [Writes.put, Writes.nil, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  all_goals dsimp only
  all_goals decide

theorem depositNamed_bounded : depositNamedHandler.toCpiUpdate2.Bounded :=
  depositNamedHandler.bounded
    (fun p hp => by
      simp only [depositNamedHandler, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      all_goals decide)
    (fun x _ hSat _ => by
      have h0 := hSat (DepositV1.vault, mkVaultSpec DepositV1.count) (by simp [depositNamedHandler])
      have h1 := hSat (DepositV1.pool, mkPoolSpec DepositV1.count) (by simp [depositNamedHandler])
      exact ⟨h0.fits (by decide) (by decide), fun _ _ =>
        ⟨h1.fits (by decide) (by decide), fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩⟩)

theorem depositNamed_safeDistinct : SafeDistinct depositNamedHandler.toCpiUpdate2 :=
  VerifiedCpiHandler2.safeDistinct depositNamedHandler
    (spec₁ := mkVaultSpec DepositV1.count) (spec₂ := mkPoolSpec DepositV1.count)
    (by simp [depositNamedHandler]) rfl rfl (by simp [depositNamedHandler]) rfl rfl
    (fun _ _ _ _ _ _ _ _ _ _ => ⟨fits24 _ _, fits24 _ _⟩)

/-- Full bidirectional `iff` theorem directly on the compiled `dsl_entry` entrypoint
    `depositNamedEntry`, with zero extra steps for the named `DepositV1.*` constants. -/
theorem depositNamedEntry_iff {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey}
    (S : StrictInput.Prefix DepositV1.count c ms sg ix pid)
    {st w : SvmState} (hMem : st.mem = S.slots.sPre.mem)
    (slot : UInt64) (hLen : DepositV1.count ≤ ms.length)
    (time : TxExecState (fun _ => False) getClockSlot st slot w)
    (hHand : w.cpiHandler = defaultCpiHandler ∨ w.cpiHandler = token2022CpiHandler)
    (hCaller : w.callerProgramId = pubkeyToBytes pid)
    (hPriv : w.callerSlotPrivileges = S.slots.sPre.callerSlotPrivileges)
    (hOrig : w.callerSlotOrigDataLens = S.slots.sPre.callerSlotOrigDataLens)
    (hTxOk : w.txDataAllocated ≤ MAX_TX_DATA_ALLOC) (hBaseNone : w.cpiBaselineMem = none)
    (hUnlinked : pubkeyToBytes splTokenProgId ∉ w.linkedCalleeProgs)
    (hSpLo : depositCallNamed.auth.minStack + 1 ≤ w.stackSp.toNat)
    (hSpHi : w.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hChain : ∀ v res fs₁ fs₂,
      depositNamedHandler.eval
        (Query.inputs c ms sg ix pid (prefixIndex DepositV1.count hLen)) slot =
        .ok (v, res, fs₁, fs₂) →
      SplChainPreV1 depositCallNamed
        (Query.inputs c ms sg ix pid (prefixIndex DepositV1.count hLen)) v pid) :
    let idx := prefixIndex DepositV1.count hLen
    let x := Query.inputs c ms sg ix pid idx
    let s : Scope := ⟨pid, ms, sg⟩
    let r := depositNamedEntry ACC_MEM_LO st
    let P := SplModelPred depositNamedHandler depositCallNamed x slot s (fun _ _ => False)
    (Contract.succeeded r = true ↔ P) ∧ (Contract.succeeded r = false ↔ ¬ P) ∧
    (¬ P → (commitStep c s r).accts = c.accts) ∧
    (P → (commitStep c s r).accts =
      (depositNamedHandler.splModel depositCallNamed x slot c.acctOrEmpty).commit s c) := by
  dsimp only
  rw [depositNamedEntry_eq]
  exact verifiedCpiHandler2_spl_iff depositNamedHandler depositCallNamed rfl
    depositNamed_safeDistinct depositNamed_bounded S hMem Err.invalidAccountData slot hLen
    time hHand hCaller hPriv hOrig hTxOk hBaseNone hUnlinked hSpLo hSpHi
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ _ h => False.elim h) (fun h => h) hChain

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
  -- 5c. Strict certified compilation of depositNamedEntry
  match LeanSVM.Compiler.compileEntrypointCertifiedStrict env ``depositNamedEntry with
  | .ok r =>
    if !r.lowerValid then
      throwError "compileEntrypointCertifiedStrict lowerValid=false for depositNamedEntry"
    if r.heapBytes != 0 then
      throwError "compileEntrypointCertifiedStrict allocated {r.heapBytes}B heap for depositNamedEntry"
  | .error e => throwError "compileEntrypointCertifiedStrict failed for depositNamedEntry: {e}"

/-! ### 6. Axiom & Statement Hygiene Audit -/

run_meta LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslAccountsMacroTest."

end LeanSVM.Verify.DslAccountsMacroTest
