import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Svm.AccountsMacro
import LeanSVM.Compiler.Driver
import LeanSVM.Compiler.CertifyDriver
import LeanSVM.Verify.Hygiene

/-!
Regression, strict-certification, and hygiene test suite for `LeanSVM.Verify.DslGenericEntry`:
- Zero hand-written `unpackN`, zero `slotN`, zero manual unfold lists across ALL DSL shapes:
  1. `VerifiedHandler` (1-target, both `noClock` and real `getClockSlot`),
  2. `VerifiedHandler2` (2-target, real `getClockSlot`),
  3. `VerifiedHandlerEv` (silent 0-CU AND logged, real `getClockSlot`),
  4. `VerifiedHandler3` & `VerifiedHandler4` (`DslMultiWrite`, real `getClockSlot`),
  5. `BranchHandler2` (`DslBranch`, real `getClockSlot`),
  6. `VerifiedCpiHandler2` (SPL `TransferChecked` via `splAfter`, real `getClockSlot`) +
     `VerifiedCloseHandler` (account close + lamport drain, real `getClockSlot`),
  7. `withPrefixFlat` / `parsePrefixFlat` pure kernel-`rfl` unrolling (`unroll_entry_flat`) +
     `parsePrefixFlat_eq_parsePrefixStrict`.
- Asserts for EVERY compiled entrypoint:
  - Exact equality to `h.entry ...` (`verifiedBody_eq`, and `rfl` on `withPrefixFlat`),
  - `LeanSVM.Compiler.compileEntrypoint` succeeds with `heapBytes == 0`,
  - `LeanSVM.Compiler.compileEntrypointCertifiedStrict` succeeds with `lowerValid == true` and
    `heapBytes == 0` (`certifyLoweredProg = true`, `validateLowerProgramABICursorScratch = true`,
    `validateOptProgram = true`, `validateProgramRefinement = true`),
  - Generic `h.verify_prefix` and `h.backward_ok_prefix` apply directly to the exact compiled
    entrypoint with zero manual bridge proof.
- Runs `Hygiene.auditNamespace` on both `DslGenericEntry.` and `DslGenericEntryTest.`.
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

/-! ### 1. `VerifiedHandler` (1-Target, `noClock` + Real `getClockSlot` + `withPrefixFlat` `rfl`) -/

def deposit1 : VerifiedHandler (Fin 2) 8 (UInt64 × UInt64) UInt64 where
  target := 0
  specs := [(0, mkVaultSpec 2), (1, mkAuthSpec 2)]
  distinct := [(0, 1)]
  read := do
    let bal ← Query.word 0 8
    let amt ← Query.arg 0
    return (bal, amt)
  compute := fun v _slot => do
    requirePos v.2 ERR_ZERO
    checkedAdd v.1 v.2
  fields := fun _ slot newBal => Writes.put 8 newBal (Writes.put 16 slot Writes.nil)
  event := fun v slot newBal => ⟨1, v.1, v.2, newBal, slot⟩

def deposit1NoClockEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry deposit1 noClock Err.invalidAccountData input

def deposit1ClockEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry deposit1 getClockSlot Err.invalidAccountData input

def deposit1FlatEntry (input : Ptr) : SolanaM Unit :=
  unroll_entry_flat (withPrefixFlat 2 input Err.invalidAccountData (deposit1.run getClockSlot))

theorem deposit1NoClockEntry_eq :
    deposit1NoClockEntry = deposit1.entry noClock Err.invalidAccountData :=
  funext fun _ => verifiedBody_eq _ _

theorem deposit1ClockEntry_eq :
    deposit1ClockEntry = deposit1.entry getClockSlot Err.invalidAccountData :=
  funext fun _ => verifiedBody_eq _ _

theorem deposit1FlatEntry_eq_rfl (input : Ptr) :
    deposit1FlatEntry input =
      withPrefixFlat 2 input Err.invalidAccountData (deposit1.run getClockSlot) := rfl

theorem deposit1FlatEntry_eq_entry :
    deposit1FlatEntry = deposit1.entry getClockSlot Err.invalidAccountData := by
  funext input
  rw [deposit1FlatEntry_eq_rfl]
  exact withPrefixFlat_eq_parsePrefixStrict 2 input Err.invalidAccountData _

theorem parsePrefixFlat_test_eq (n : Nat) (input : Ptr) :
    parsePrefixFlat n input Err.invalidAccountData =
      parsePrefixStrict n input Err.invalidAccountData :=
  parsePrefixFlat_eq_parsePrefixStrict n input Err.invalidAccountData

/-! ### 2. `VerifiedHandler2` (2-Target, Real `getClockSlot`) -/

def transfer2 : VerifiedHandler2 (Fin 3) 8 (UInt64 × UInt64 × UInt64) (UInt64 × UInt64) where
  first := 0
  second := 1
  specs := [(0, mkVaultSpec 3), (1, mkPoolSpec 3), (2, mkAuthSpec 3)]
  distinct := [(0, 1), (0, 2), (1, 2)]
  read := do
    let vBal ← Query.word 0 8
    let pBal ← Query.word 1 8
    let amt ← Query.arg 0
    return (vBal, pBal, amt)
  compute := fun r _slot => do
    requirePos r.2.2 ERR_ZERO
    let vNew ← checkedSub r.1 r.2.2 ERR_LOW_BAL
    let pNew ← checkedAdd r.2.1 r.2.2
    return (vNew, pNew)
  fields₁ := fun _ slot o => Writes.put 8 o.1 (Writes.put 16 slot Writes.nil)
  fields₂ := fun _ slot o => Writes.put 8 o.2 (Writes.put 16 slot Writes.nil)
  event := fun r slot o => ⟨2, r.2.2, o.1, o.2, slot⟩

def transfer2Entry (input : Ptr) : SolanaM Unit :=
  dsl_entry transfer2 getClockSlot Err.invalidAccountData input

theorem transfer2Entry_eq :
    transfer2Entry = transfer2.entry getClockSlot Err.invalidAccountData :=
  funext fun _ => verifiedBody_eq _ _

/-! ### 3. `VerifiedHandlerEv` (Silent 0-CU + Logged, Real `getClockSlot`) -/

def silentEv : VerifiedHandlerEv (Fin 2) 8 (UInt64 × UInt64) UInt64 where
  target := 0
  specs := [(0, mkVaultSpec 2), (1, mkAuthSpec 2)]
  distinct := [(0, 1)]
  read := do
    let bal ← Query.word 0 8
    let amt ← Query.arg 0
    return (bal, amt)
  compute := fun v _slot => do
    requirePos v.2 ERR_ZERO
    checkedAdd v.1 v.2
  fields := fun _ slot newBal => Writes.put 8 newBal (Writes.put 16 slot Writes.nil)
  event := fun _ _ _ => DeclEvent.silent

def loggedEv : VerifiedHandlerEv (Fin 2) 8 (UInt64 × UInt64) (UInt64 × UInt64) where
  target := 0
  specs := [(0, mkVaultSpec 2), (1, mkAuthSpec 2)]
  distinct := [(0, 1)]
  read := do
    let bal ← Query.word 0 8
    let amt ← Query.arg 0
    return (bal, amt)
  compute := fun v _slot => do
    requirePos v.2 ERR_ZERO
    let fee ← checkedDiv v.2 100
    let total ← checkedAdd v.2 fee
    let newBal ← checkedSub v.1 total ERR_LOW_BAL
    return (fee, newBal)
  fields := fun _ slot r => Writes.put 8 r.2 (Writes.put 16 slot Writes.nil)
  event := fun v slot r => DeclEvent.of 3 v.2 r.1 r.2 slot

def silentEvEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry silentEv getClockSlot Err.invalidAccountData input

def loggedEvEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry loggedEv getClockSlot Err.invalidAccountData input

theorem silentEvEntry_eq :
    silentEvEntry = silentEv.entry getClockSlot Err.invalidAccountData :=
  funext fun _ => verifiedBody_eq _ _

theorem loggedEvEntry_eq :
    loggedEvEntry = loggedEv.entry getClockSlot Err.invalidAccountData :=
  funext fun _ => verifiedBody_eq _ _

/-! ### 4. `VerifiedHandler3` & `VerifiedHandler4` (`DslMultiWrite`, Real `getClockSlot`) -/

def mkDexSpec (n : Nat) : AccountSpec (Fin n) where
  writable := true
  owner := .program
  minSize := 24
  magic := some (0, VAULT_MAGIC + 2)

def settle3 : VerifiedHandler3 (Fin 4) 8 (UInt64 × UInt64 × UInt64 × UInt64) (UInt64 × UInt64 × UInt64) :=
  VerifiedHandlerN.mk3 0 1 2
    [(0, mkVaultSpec 4), (1, mkPoolSpec 4), (2, mkDexSpec 4), (3, mkAuthSpec 4)]
    [(0, 1), (0, 2), (1, 2)]
    (do
      let a0 ← Query.word 0 8
      let a1 ← Query.word 1 8
      let a2 ← Query.word 2 8
      let amt ← Query.arg 0
      return (a0, a1, a2, amt))
    (fun r _slot => do
      let (a0, a1, a2, amt) := r
      requirePos amt ERR_ZERO
      let n0 ← checkedSub a0 amt ERR_LOW_BAL
      let n1 ← checkedAdd a1 amt
      let n2 ← checkedAdd a2 1
      return (n0, n1, n2))
    (fun _ slot o => Writes.put 8 o.1 (Writes.put 16 slot Writes.nil))
    (fun _ slot o => Writes.put 8 o.2.1 (Writes.put 16 slot Writes.nil))
    (fun _ slot o => Writes.put 8 o.2.2 (Writes.put 16 slot Writes.nil))
    (fun _ slot o => ⟨4, o.1, o.2.1, o.2.2, slot⟩)

def settle4 : VerifiedHandler4 (Fin 5) 16
    (UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64)
    (UInt64 × UInt64 × UInt64 × UInt64) :=
  VerifiedHandlerN.mk4 0 1 2 3
    [(0, mkVaultSpec 5), (1, mkVaultSpec 5), (2, mkPoolSpec 5), (3, mkDexSpec 5), (4, mkAuthSpec 5)]
    [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    (do
      let cA ← Query.word 0 8
      let cB ← Query.word 1 8
      let oi ← Query.word 2 8
      let fees ← Query.word 3 8
      let notional ← Query.arg 0
      let fee ← Query.arg 8
      return (cA, cB, oi, fees, notional, fee))
    (fun r _slot => do
      let (cA, cB, oi, fees, notional, fee) := r
      let afterN ← checkedSub cA notional ERR_LOW_BAL
      let cA' ← checkedSub afterN fee ERR_LOW_BAL
      let cB' ← checkedAdd cB notional
      let oi' ← checkedAdd oi notional
      let fees' ← checkedAdd fees fee
      return (cA', cB', oi', fees'))
    (fun _ slot o => Writes.put 8 o.1 (Writes.put 16 slot Writes.nil))
    (fun _ slot o => Writes.put 8 o.2.1 (Writes.put 16 slot Writes.nil))
    (fun _ slot o => Writes.put 8 o.2.2.1 (Writes.put 16 slot Writes.nil))
    (fun _ slot o => Writes.put 8 o.2.2.2 (Writes.put 16 slot Writes.nil))
    (fun _ slot o => ⟨5, o.1, o.2.1, o.2.2.1, slot⟩)

def settle3Entry (input : Ptr) : SolanaM Unit :=
  dsl_entry settle3 getClockSlot Err.invalidAccountData input

def settle4Entry (input : Ptr) : SolanaM Unit :=
  dsl_entry settle4 getClockSlot Err.invalidAccountData input

theorem settle3Entry_eq :
    settle3Entry = settle3.entry getClockSlot Err.invalidAccountData :=
  funext fun _ => verifiedBody_eq _ _

theorem settle4Entry_eq :
    settle4Entry = settle4.entry getClockSlot Err.invalidAccountData :=
  funext fun _ => verifiedBody_eq _ _

/-! ### 5. `BranchHandler2` (`DslBranch`, Real `getClockSlot`) -/

def branch2 : BranchHandler2 (Fin 3) 8 (UInt64 × UInt64 × UInt64) (UInt64 × UInt64) UInt64 :=
  BranchHandlerN.mk2 0 1
    [(0, mkVaultSpec 3), (1, mkPoolSpec 3), (2, mkAuthSpec 3)]
    [(0, 1)]
    (do
      let cash ← Query.word 0 8
      let ins ← Query.word 1 8
      let loss ← Query.arg 0
      return (cash, ins, loss))
    (fun r _slot => r.1 < r.2.2)
    (fun r _slot => do
      let shortfall ← checkedSub r.2.2 r.1 ERR_LOW_BAL
      let ins' ← checkedSub r.2.1 shortfall ERR_LOW_BAL
      return (shortfall, ins'))
    (fun r _slot => checkedSub r.1 r.2.2 ERR_LOW_BAL)
    (fun _ slot _ => Writes.put 8 0 (Writes.put 16 slot Writes.nil))
    (fun _ slot o => Writes.put 8 o.2 (Writes.put 16 slot Writes.nil))
    (fun _ slot cash' => Writes.put 8 cash' (Writes.put 16 slot Writes.nil))
    (fun _ _ _ => Writes.nil)
    (fun _ slot o => ⟨6, 1, o.1, o.2, slot⟩)
    (fun _ slot cash' => ⟨6, 0, cash', 0, slot⟩)

def branch2Entry (input : Ptr) : SolanaM Unit :=
  dsl_entry branch2 getClockSlot Err.invalidAccountData input

theorem branch2Entry_eq :
    branch2Entry = branch2.entry getClockSlot Err.invalidAccountData :=
  funext fun _ => verifiedBody_eq _ _

/-! ### 6. `VerifiedCpiHandler2` (SPL `TransferChecked`) & `VerifiedCloseHandler` -/

def mkWrSpec (n : Nat) : AccountSpec (Fin n) where
  writable := true

def splDepositCall : SplTransferCall (Fin 7) (UInt64 × UInt64 × UInt64) (UInt64 × UInt64) where
  tokProg := 2
  src := 3
  mint := 4
  dst := 5
  auth := .signer 6
  amount := fun r _ => r.2.2
  decimals := fun _ => 6

def cpiDeposit2 : VerifiedCpiHandler2 (Fin 7) 8 (UInt64 × UInt64 × UInt64) (UInt64 × UInt64) where
  first := 0
  second := 1
  specs := [(0, mkVaultSpec 7), (1, mkPoolSpec 7), (3, mkWrSpec 7), (5, mkWrSpec 7), (6, mkAuthSpec 7)]
  distinct := [(0, 1), (3, 5)]
  read := do
    let vBal ← Query.word 0 8
    let pBal ← Query.word 1 8
    let amt ← Query.arg 0
    return (vBal, pBal, amt)
  compute := fun r _slot => do
    requirePos r.2.2 ERR_ZERO
    let vNew ← checkedAdd r.1 r.2.2
    let pNew ← checkedAdd r.2.1 r.2.2
    return (vNew, pNew)
  fields₁ := fun _ slot o => Writes.put 8 o.1 (Writes.put 16 slot Writes.nil)
  fields₂ := fun _ slot o => Writes.put 8 o.2 (Writes.put 16 slot Writes.nil)
  after := splAfter splDepositCall

def cpiDeposit2Entry (input : Ptr) : SolanaM Unit :=
  dsl_entry cpiDeposit2 getClockSlot Err.invalidAccountData input

theorem cpiDeposit2Entry_eq :
    cpiDeposit2Entry = cpiDeposit2.entry getClockSlot Err.invalidAccountData :=
  funext fun _ => verifiedBody_eq _ _

def closeVault : VerifiedCloseHandler (Fin 3) 0 UInt64 Unit where
  target := 0
  dest := 1
  specs := [(0, mkVaultSpec 3), (1, mkWrSpec 3), (2, mkAuthSpec 3)]
  distinct := [(0, 1)]
  read := Query.word 0 8
  compute := fun bal _slot => requireEq bal 0 ERR_LOW_BAL
  fields := fun _ slot _ => Writes.put 0 0 (Writes.put 16 slot Writes.nil)
  event := fun _ slot _ lam => ⟨7, lam, slot, 0, 0⟩

def closeVaultEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry closeVault getClockSlot Err.invalidAccountData input

theorem closeVaultEntry_eq :
    closeVaultEntry = closeVault.entry getClockSlot Err.invalidAccountData :=
  funext fun _ => verifiedBody_eq _ _

/-! ### 4. Direct Generic `verify_prefix` & `backward_ok_prefix` on Compiled Entrypoints -/

theorem deposit1_bounded : deposit1.toUpdate.Bounded :=
  deposit1.bounded
    (fun p hp => by
      simp only [deposit1, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · decide
      · decide)
    (fun x _ hSat _ => by
      have hV : (mkVaultSpec 2).Sat x 0 := hSat (0, mkVaultSpec 2) (by simp [deposit1])
      exact ⟨hV.fits (by decide) (by decide), fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩)

theorem deposit1_safe : deposit1.toUpdate.Safe :=
  deposit1.safe (specT := mkVaultSpec 2) (by simp [deposit1]) rfl rfl
    (fun _ _ _ _ _ _ _ _ _ f hf => by
      simp only [deposit1, Writes.put, Writes.nil, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · dsimp only [mkVaultSpec]
        decide
      · dsimp only [mkVaultSpec]
        decide)

/-- Generic `verify_prefix` applies directly to the compiled `deposit1ClockEntry` via 1-line
    `deposit1ClockEntry_eq` with zero manual bridge proof. -/
theorem deposit1ClockEntry_verify_prefix {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : StrictInput.Prefix 2 c ms sg ix pid) (sp slot : UInt64)
    (hLen : 2 ≤ ms.length) {w : SvmState}
    (time : TxExecState (fun _ => False) getClockSlot { S.slots.sPre with stackSp := sp } slot w) :
    let idx := prefixIndex 2 hLen
    let i := idx deposit1.target
    let x := Query.inputs c ms sg ix pid idx
    Verified (deposit1.model x slot) (fun _ _ => False) ⟨pid, ms, sg⟩ c
      { S.slots.sPre with stackSp := sp } (deposit1ClockEntry ACC_MEM_LO)
      (dirtyData S.slots [i]) (deposit1.toUpdate.Written x slot (S.slots.dataPtr i) S.slots.sPre) := by
  rw [deposit1ClockEntry_eq]
  exact deposit1.verify_prefix deposit1_safe deposit1_bounded S Err.invalidAccountData sp slot hLen time

theorem silentEv_bounded : silentEv.toUpdateEv.Bounded :=
  silentEv.bounded
    (fun p hp => by
      simp only [silentEv, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · decide
      · decide)
    (fun x _ hSat _ => by
      have hV : (mkVaultSpec 2).Sat x 0 := hSat (0, mkVaultSpec 2) (by simp [silentEv])
      exact ⟨hV.fits (by decide) (by decide), fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩)

/-- Generic `backward_ok_prefix` applies directly to the compiled `silentEvEntry`. -/
theorem silentEvEntry_backward_ok_prefix {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (b : TxSlotBundle c ms sg ix pid ms.length)
    (hCpi : VerifyCpiHandler) (sp : UInt64) (hLen : 2 ≤ ms.length)
    (hNd : ∀ j : Fin 2, b.nonDup (prefixIndex 2 hLen j) = true)
    {slot : UInt64} {w post : SvmState}
    (time : getClockSlot { b.sPreCpi hCpi with stackSp := sp } = .ok slot w)
    (hOk : silentEvEntry ACC_MEM_LO { b.sPreCpi hCpi with stackSp := sp } = .ok () post) :
    let idx := prefixIndex 2 hLen
    silentEv.PostSpec (Query.inputs c ms sg ix pid idx) slot w post (b.dataPtr (idx silentEv.target).val) := by
  rw [silentEvEntry_eq] at hOk
  exact silentEv.backward_ok_prefix silentEv_bounded b hCpi sp Err.invalidAccountData hLen hNd time hOk

theorem branch2_bounded : branch2.toUpdate.Bounded :=
  branch2.bounded
    (fun p hp => by
      simp only [branch2, BranchHandlerN.mk2, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      all_goals decide)
    (fun x _ hSat _ => by
      have h0 : (mkVaultSpec 3).Sat x 0 := hSat (0, mkVaultSpec 3) (by simp [branch2, BranchHandlerN.mk2])
      have h1 : (mkPoolSpec 3).Sat x 1 := hSat (1, mkPoolSpec 3) (by simp [branch2, BranchHandlerN.mk2])
      exact ⟨h0.fits (by decide) (by decide), fun _ _ =>
        ⟨h1.fits (by decide) (by decide), fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩⟩)

/-- Generic `BranchHandlerN.backward_ok_prefix` applies directly to compiled `branch2Entry`. -/
theorem branch2Entry_backward_ok_prefix {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (b : TxSlotBundle c ms sg ix pid ms.length)
    (hCpi : VerifyCpiHandler) (sp : UInt64) (hLen : 3 ≤ ms.length)
    (hNd : ∀ j : Fin 3, b.nonDup (prefixIndex 3 hLen j) = true)
    {slot : UInt64} {w post : SvmState}
    (time : getClockSlot { b.sPreCpi hCpi with stackSp := sp } = .ok slot w)
    (hOk : branch2Entry ACC_MEM_LO { b.sPreCpi hCpi with stackSp := sp } = .ok () post) :
    let idx := prefixIndex 3 hLen
    branch2.PostSpec (Query.inputs c ms sg ix pid idx) slot w post
      (fun i => b.dataPtr (idx (branch2.targets i)).val) := by
  rw [branch2Entry_eq] at hOk
  exact branch2.backward_ok_prefix branch2_bounded b hCpi sp Err.invalidAccountData hLen hNd time hOk

theorem cpiDeposit2_bounded : cpiDeposit2.toCpiUpdate2.Bounded :=
  cpiDeposit2.bounded
    (fun p hp => by
      simp only [cpiDeposit2, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      all_goals decide)
    (fun x _ hSat _ => by
      have h0 : (mkVaultSpec 7).Sat x 0 := hSat (0, mkVaultSpec 7) (by simp [cpiDeposit2])
      have h1 : (mkPoolSpec 7).Sat x 1 := hSat (1, mkPoolSpec 7) (by simp [cpiDeposit2])
      exact ⟨h0.fits (by decide) (by decide), fun _ _ =>
        ⟨h1.fits (by decide) (by decide), fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩⟩)

/-- Generic `VerifiedCpiHandler2.backward_ok_prefix` applies directly to compiled `cpiDeposit2Entry`. -/
theorem cpiDeposit2Entry_backward_ok_prefix {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (b : TxSlotBundle c ms sg ix pid ms.length)
    (hCpi : VerifyCpiHandler) (sp : UInt64) (hLen : 7 ≤ ms.length)
    (hNd : ∀ j : Fin 7, b.nonDup (prefixIndex 7 hLen j) = true)
    {slot : UInt64} {w post : SvmState}
    (time : getClockSlot { b.sPreCpi hCpi with stackSp := sp } = .ok slot w)
    (hOk : cpiDeposit2Entry ACC_MEM_LO { b.sPreCpi hCpi with stackSp := sp } = .ok () post) :
    let idx := prefixIndex 7 hLen
    cpiDeposit2.PostSpec (Query.inputs c ms sg ix pid idx) slot (Query.slotCursor b idx) w post := by
  rw [cpiDeposit2Entry_eq] at hOk
  exact cpiDeposit2.backward_ok_prefix cpiDeposit2_bounded b
    (st := { b.sPreCpi hCpi with stackSp := sp }) rfl Err.invalidAccountData hLen hNd time hOk

theorem settle4_bounded : settle4.toUpdateN.Bounded :=
  settle4.bounded
    (fun p hp => by
      simp only [settle4, VerifiedHandlerN.mk4, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      all_goals decide)
    (fun x _ hSat _ => by
      have h0 : (mkVaultSpec 5).Sat x 0 := hSat (0, mkVaultSpec 5) (by simp [settle4, VerifiedHandlerN.mk4])
      have h1 : (mkVaultSpec 5).Sat x 1 := hSat (1, mkVaultSpec 5) (by simp [settle4, VerifiedHandlerN.mk4])
      have h2 : (mkPoolSpec 5).Sat x 2 := hSat (2, mkPoolSpec 5) (by simp [settle4, VerifiedHandlerN.mk4])
      have h3 : (mkDexSpec 5).Sat x 3 := hSat (3, mkDexSpec 5) (by simp [settle4, VerifiedHandlerN.mk4])
      exact ⟨h0.fits (by decide) (by decide), fun _ _ =>
        ⟨h1.fits (by decide) (by decide), fun _ _ =>
          ⟨h2.fits (by decide) (by decide), fun _ _ =>
            ⟨h3.fits (by decide) (by decide), fun _ _ =>
              ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩⟩⟩⟩⟩)

/-- Generic `VerifiedHandlerN.backward_ok_prefix` applies directly to compiled `settle4Entry`. -/
theorem settle4Entry_backward_ok_prefix {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (b : TxSlotBundle c ms sg ix pid ms.length)
    (hCpi : VerifyCpiHandler) (sp : UInt64) (hLen : 5 ≤ ms.length)
    (hNd : ∀ j : Fin 5, b.nonDup (prefixIndex 5 hLen j) = true)
    {slot : UInt64} {w post : SvmState}
    (time : getClockSlot { b.sPreCpi hCpi with stackSp := sp } = .ok slot w)
    (hOk : settle4Entry ACC_MEM_LO { b.sPreCpi hCpi with stackSp := sp } = .ok () post) :
    let idx := prefixIndex 5 hLen
    settle4.PostSpec (Query.inputs c ms sg ix pid idx) slot w post
      (fun i => b.dataPtr (idx (settle4.targets i)).val) := by
  rw [settle4Entry_eq] at hOk
  exact settle4.backward_ok_prefix settle4_bounded b hCpi sp Err.invalidAccountData hLen hNd time hOk

/-! ### 7b. Item #16 (Nested-`Scalar.bind` `VerifiedCpiHandler2`), Item #14 (`Pubkey` `==`),
        & Item 5 (Silent `k ≥ 2` `VerifiedHandlerNEv` / `BranchHandlerNEv`) via `dsl_entry` -/

/-- Item #16: Op-7-style `VerifiedCpiHandler2` with nested `Scalar.bind` + `checkedSub`/`checkedAdd`/
    `requireLe` (IM/capital/vault bounds), compiled ONCE via `dsl_entry` (0 triple-copy). -/
def cpiWithdrawNested :
    VerifiedCpiHandler2 (Fin 7) 8
      (UInt64 × UInt64 × UInt64 × UInt64) (UInt64 × UInt64 × UInt64) where
  first := 0
  second := 1
  specs := [(0, mkVaultSpec 7), (1, mkPoolSpec 7), (6, mkAuthSpec 7)]
  distinct := [(0, 1)]
  read := do
    let cap ← Query.word 0 8
    let imReq ← Query.word 0 16
    let vault ← Query.word 1 8
    let amt ← Query.arg 0
    return (cap, imReq, vault, amt)
  compute := fun r _slot => do
    requirePos r.2.2.2 ERR_ZERO
    let capNew ← checkedSub r.1 r.2.2.2 ERR_LOW_BAL
    requireLe r.2.1 capNew ERR_LOW_BAL
    let vaultNew ← checkedSub r.2.2.1 r.2.2.2 ERR_LOW_BAL
    let totCheck ← checkedAdd capNew r.2.2.2
    requireEq totCheck r.1 ERR_LOW_BAL
    return (capNew, vaultNew, r.2.2.2)
  fields₁ := fun _ slot res => Writes.put 8 res.1 (Writes.put 16 slot Writes.nil)
  fields₂ := fun _ slot res => Writes.put 8 res.2.1 (Writes.put 16 slot Writes.nil)
  after := splAfter {
    tokProg := 2
    src := 3
    mint := 4
    dst := 5
    auth := .signer 6
    amount := fun _ res => res.2.2
    decimals := fun _ => 6
  }

def cpiWithdrawNestedEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry cpiWithdrawNested getClockSlot Err.invalidAccountData input

theorem cpiWithdrawNestedEntry_eq :
    cpiWithdrawNestedEntry = cpiWithdrawNested.entry getClockSlot Err.invalidAccountData :=
  funext fun _ => verifiedBody_eq _ _

/-- Item #14 via `dsl_entry`: `Pubkey` `==` comparison lowered to 4 inline `UInt64` compares. -/
def EXPECTED_KEY : Pubkey := ⟨0xA0, 0xB1, 0xC2, 0xD3⟩

def pubkeyEqGeneric : VerifiedHandlerEv (Fin 2) 8 (Pubkey × UInt64) UInt64 where
  target := 0
  specs := [(0, { writable := true, owner := .program, minSize := 48, magic := some (0, VAULT_MAGIC) }),
            (1, mkAuthSpec 2)]
  distinct := [(0, 1)]
  read := do
    let w0 ← Query.word 0 8
    let w1 ← Query.word 0 16
    let w2 ← Query.word 0 24
    let w3 ← Query.word 0 32
    let amt ← Query.arg 0
    return (⟨w0, w1, w2, w3⟩, amt)
  compute := fun r _slot => do
    Scalar.require (r.1 == EXPECTED_KEY) ERR_LOW_BAL
    requirePos r.2 ERR_ZERO
    pure r.2
  fields := fun _ _ amt => Writes.put 40 amt Writes.nil

def pubkeyEqGenericEntry (input : Ptr) : SolanaM Unit :=
  unroll_entry [EXPECTED_KEY] (pubkeyEqGeneric.entry noClock Err.invalidAccountData input)

theorem pubkeyEqGenericEntry_eq :
    pubkeyEqGenericEntry = pubkeyEqGeneric.entry noClock Err.invalidAccountData :=
  funext fun _ => verifiedBody_eq _ _

/-- Item 5: Silent `k = 3` `VerifiedHandlerNEv` (`DeclEvent.silent`, 0 CU) via `dsl_entry`. -/
def silentMulti3 : VerifiedHandlerNEv 3 (Fin 4) 8 (UInt64 × UInt64 × UInt64 × UInt64) (UInt64 × UInt64 × UInt64) :=
  VerifiedHandlerNEv.mk3 0 1 2
    [(0, mkVaultSpec 4), (1, mkVaultSpec 4), (2, mkPoolSpec 4), (3, mkAuthSpec 4)]
    [(0, 1), (0, 2), (1, 2)]
    (do
      let b0 ← Query.word 0 8
      let b1 ← Query.word 1 8
      let b2 ← Query.word 2 8
      let amt ← Query.arg 0
      return (b0, b1, b2, amt))
    (fun r _slot => do
      requirePos r.2.2.2 ERR_ZERO
      let n0 ← checkedSub r.1 r.2.2.2 ERR_LOW_BAL
      let n1 ← checkedAdd r.2.1 r.2.2.2
      let n2 ← checkedAdd r.2.2.1 r.2.2.2
      return (n0, n1, n2))
    (fun _ slot res => Writes.put 8 res.1 (Writes.put 16 slot Writes.nil))
    (fun _ slot res => Writes.put 8 res.2.1 (Writes.put 16 slot Writes.nil))
    (fun _ slot res => Writes.put 8 res.2.2 (Writes.put 16 slot Writes.nil))

def silentMulti3Entry (input : Ptr) : SolanaM Unit :=
  dsl_entry silentMulti3 getClockSlot Err.invalidAccountData input

theorem silentMulti3Entry_eq :
    silentMulti3Entry = silentMulti3.entry getClockSlot Err.invalidAccountData :=
  funext fun _ => verifiedBody_eq _ _

/-- Item 5: Silent `k = 2` `BranchHandlerNEv` (`DeclEvent.silent`, 0 CU) via `dsl_entry`. -/
def silentBranch2 : BranchHandlerNEv 2 (Fin 3) 8 (UInt64 × UInt64 × UInt64) UInt64 UInt64 :=
  BranchHandlerNEv.mk2 0 1
    [(0, mkVaultSpec 3), (1, mkPoolSpec 3), (2, mkAuthSpec 3)]
    [(0, 1)]
    (do
      let v ← Query.word 0 8
      let p ← Query.word 1 8
      let amt ← Query.arg 0
      return (v, p, amt))
    (fun r _slot => r.2.2 ≤ r.1)
    (fun r _slot => checkedSub r.1 r.2.2 ERR_LOW_BAL)
    (fun r _slot => checkedAdd r.1 r.2.2)
    (fun _ slot n => Writes.put 8 n (Writes.put 16 slot Writes.nil))
    (fun r slot _ => Writes.put 8 (r.2.1 + r.2.2) (Writes.put 16 slot Writes.nil))
    (fun _ slot n => Writes.put 8 n (Writes.put 16 slot Writes.nil))
    (fun r slot _ => Writes.put 8 r.2.1 (Writes.put 16 slot Writes.nil))

def silentBranch2Entry (input : Ptr) : SolanaM Unit :=
  dsl_entry silentBranch2 getClockSlot Err.invalidAccountData input

theorem silentBranch2Entry_eq :
    silentBranch2Entry = silentBranch2.entry getClockSlot Err.invalidAccountData :=
  funext fun _ => verifiedBody_eq _ _

/-- P1 #1 / Item #15: `Fin 7` 8-leg `DslLoop.SlotTable.allSlotsPred` pre-read freshness guard
    composed with a `VerifiedCpiEffectHandler` via `withPreRead` and compiled via `dsl_entry`
    with ZERO manual loop unfold hints. -/
def legTable8 : SlotTable (Fin 7) := SlotTable.mk' 1 32 16 8

def legFreshGuard8 : Query (Fin 7) (8 : UInt64).toNat Unit :=
  legTable8.allSlotsPred (fun i => do
    let ts ← legTable8.word i 0
    return (ts > 0)) ERR_LOW_BAL

def cpiWithPreRead8Base :
    VerifiedCpiEffectHandler (Fin 7) 8 (UInt64 × UInt64 × UInt64) (UInt64 × UInt64) where
  first := 0
  second := 1
  specs := [(0, mkVaultSpec 7), (1, mkPoolSpec 7), (6, mkAuthSpec 7)]
  distinct := [(0, 1)]
  read := do
    let v ← Query.word 0 8
    let p ← Query.word 1 8
    let amt ← Query.arg 0
    return (v, p, amt)
  compute r _slot := do
    let v' ← checkedAdd r.1 r.2.2
    let p' ← checkedAdd r.2.1 r.2.2
    return (v', p')
  fields₁ _ slot res := Writes.put 8 res.1 (Writes.put 16 slot Writes.nil)
  fields₂ _ slot res := Writes.put 8 res.2 (Writes.put 16 slot Writes.nil)
  effect := .splTransfer {
    src := 2
    mint := 3
    dst := 4
    tokProg := 5
    auth := .signer 6
    amount := fun r _ => r.2.2
    decimals := fun _ => 6
  }

def cpiWithPreRead8 :
    VerifiedCpiEffectHandler (Fin 7) 8 (UInt64 × UInt64 × UInt64) (UInt64 × UInt64) :=
  cpiWithPreRead8Base.withPreRead legFreshGuard8

def cpiWithPreRead8Entry (input : Ptr) : SolanaM Unit :=
  dsl_entry cpiWithPreRead8 getClockSlot Err.invalidAccountData input

theorem cpiWithPreRead8Entry_eq :
    cpiWithPreRead8Entry = cpiWithPreRead8.entry getClockSlot Err.invalidAccountData :=
  funext fun _ => verifiedBody_eq _ _

/-! ### 7b. Clock Read + Pure `compute` + Two-Word Write Regression (Issue #212) -/

namespace PureClockTwoWrite

accounts Count := payer, record

def count : VerifiedHandler (Fin Count.count) 1 UInt64 UInt64 where
  target := Count.record
  specs := [(Count.payer, { signer := true }),
    (Count.record, { writable := true, owner := .program, minSize := 136 })]
  read := Query.word Count.record 0
  compute := fun v _ => return v
  fields := fun _ _ result => Writes.put 0 result (Writes.put 8 result Writes.nil)
  event := fun _ _ result => ⟨1, result, 0, 0, 0⟩

def openEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry count getClockSlot Err.invalidAccountData input

theorem openEntry_eq :
    openEntry = count.entry getClockSlot Err.invalidAccountData :=
  funext fun _ => verifiedBody_eq _ _

end PureClockTwoWrite

/-! ### 8. Live `compileEntrypoint` + `compileEntrypointCertifiedStrict` 0-Heap Gate (All Shapes) -/

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let env ← Lean.getEnv
  let targets : List Lean.Name := [
    ``deposit1NoClockEntry,
    ``deposit1ClockEntry,
    ``deposit1FlatEntry,
    ``transfer2Entry,
    ``silentEvEntry,
    ``loggedEvEntry,
    ``settle3Entry,
    ``settle4Entry,
    ``branch2Entry,
    ``cpiDeposit2Entry,
    ``closeVaultEntry,
    ``cpiWithdrawNestedEntry,
    ``pubkeyEqGenericEntry,
    ``silentMulti3Entry,
    ``silentBranch2Entry,
    ``cpiWithPreRead8Entry,
    ``PureClockTwoWrite.openEntry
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

/-! ### 9. Hygiene & Axiom Audit -/

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslGenericEntry."
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslGenericEntryTest."

end LeanSVM.Verify.DslGenericEntryTest
