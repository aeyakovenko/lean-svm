import LeanSVM.Verify.DslLoop
import LeanSVM.Verify.Arguments
import LeanSVM.Verify.DslFeeds
import LeanSVM.Verify.DslCpiBind
import LeanSVM.Verify.DslIxSysvar
import LeanSVM.Verify.HandlerForm
import LeanSVM.Verify.DslBranch
import LeanSVM.Verify.DslArith
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Compiler.CertifyDriver

/-!
# Examples.DslCertGate

Strict `--certify` sBPF v3 compile gates (`4/4` stages PASS, `0 B` heap) covering all 5
Issue `#128` features flagged as needing a real sBPF `--certify` gate:
- **Op 0 (`#11` `DslLoop`)**: `certGateLoop` — `SlotTable` 4-leg `allSlotsPred` freshness walk
  + `foldSlots` active margin sum + `writeSlot` via `unroll_loop`.
- **Op 1 (`#22` `Handler` with an SPL `TransferChecked`)**: `certGateSpl` — a handler that
  writes two records and calls `SplTransferCall.run` (user-signed SPL `TransferChecked`).
- **Op 2 (`#25` `DslFeeds` Pyth V2)**: `certGatePythV2` — `queryPythV2` + `requireValidPythV2`
  (discriminator, verification level, feed ID, positive price, confidence bps, slot & publishTime
  freshness / future-skew guards) writing the verified price to the target account.
- **Op 3 (`#26` `DslCpiBind` `invokeBoundSigned`)**: `certGateCpiBind` — pins a 32-byte target
  program ID and marshals a bound CPI invocation via `DslCpiBind.invokeBoundSigned`.
- **Op 4 (`#27` `DslIxSysvar`)**: `certGateIxSysvar` — pins `sysvarInstructionsId`, decodes the
  current instruction via `queryIxSysvarCurrentEntry` + `queryIxSysvarDataWord`, and stores the
  verified instruction word.
- **`dslCertGateEntrypoint`**: unified multi-opcode dispatcher routing `op = 0..4` to all 5 gates.
-/
set_option autoImplicit false

namespace Examples.DslCertGate

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.DslBranch LeanSVM.Verify.DslArith LeanSVM.Verify.DslLoop
open LeanSVM.Verify.DslFeeds LeanSVM.Verify.DslCpiBind LeanSVM.Verify.DslIxSysvar
open LeanSVM.Verify.DslEvent LeanSVM.Verify.DslGenericEntry

/-! ### Gate 0 (`#11` `DslLoop`): 4-Leg `SlotTable` Freshness + Margin Sum + Write -/

abbrev LoopRole := Fin 2

def gateLegs : SlotTable LoopRole := SlotTable.mk' 0 16 32 4

@[inline] def loopSlot2 (a0 a1 : AccountView) (i : LoopRole) : AccountView :=
  match i.val with | 0 => a0 | _ => a1

@[inline] def gateLegFresh (nowSlot maxAge : UInt64) (i : Fin gateLegs.count) : Query LoopRole 8 Bool :=
  Query.bind (gateLegs.byte i 0) (fun act =>
    Query.branch (act == 0) (Query.pure true)
      (Query.bind (gateLegs.word i 16) (fun syncSlot =>
        Query.pure (decide (syncSlot ≤ nowSlot ∧ nowSlot - syncSlot ≤ maxAge)))))

@[inline] def gateAllFresh (nowSlot maxAge : UInt64) : Query LoopRole 8 Unit :=
  gateLegs.allSlotsPred (gateLegFresh nowSlot maxAge) 0x7001

@[inline] def gateMarginStep (i : Fin gateLegs.count) (acc : UInt64) : Query LoopRole 8 UInt64 :=
  Query.bind (gateLegs.byte i 0) (fun act =>
    Query.branch (act == 1)
      (Query.bind (gateLegs.word i 8) (fun m => Query.pure (acc + m)))
      (Query.pure acc))

@[inline] def gateSumMargin : Query LoopRole 8 UInt64 :=
  gateLegs.foldSlots 0 gateMarginStep

@[inline] def certGateLoopSpec (a0 a1 : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr) : SolanaM Unit := do
  SolanaM.require (ix.len >= 8) Err.invalidInstructionData
  let wr ← AccountView.isWritable a0
  SolanaM.require wr Err.invalidAccountData
  let owned ← pubkeyEq (AccountView.ownerPtr a0) pid
  SolanaM.require owned Err.illegalOwner
  let dlen ← AccountView.dataLen a0
  SolanaM.require (dlen >= 144) Err.invalidAccountData
  let nowSlot ← loadU64 ix.ptr 0
  let cur : Query.Cursor LoopRole := (Query.Cursor.fixed (loopSlot2 a0 a1) ix pid)
  (gateAllFresh nowSlot 10).run cur
  let tot ← gateSumMargin.run cur
  storeU64 (AccountView.dataPtr a0) 0 tot
  (gateLegs.writeSlot ⟨0, by decide⟩ [(8, tot)]).emit (AccountView.dataPtr a0) (Pure.pure ())

/-- Certified `#11` (`DslLoop`) entrypoint anchored to `certGateLoopSpec` by kernel `rfl`. -/
def certGateLoop (input : Ptr) : SolanaM Unit := do
  let (a0, a1, ix, pid) ← Input.parseStrict2 input Err.invalidAccountData
  unroll_loop [certGateLoopSpec, loopSlot2, gateLegs, gateAllFresh, gateLegFresh,
    gateSumMargin, gateMarginStep]
    (certGateLoopSpec a0 a1 ix pid)

theorem certGateLoop_eq (input : Ptr) :
    certGateLoop input =
      (Input.parseStrict2 input Err.invalidAccountData >>= fun r =>
        certGateLoopSpec r.1 r.2.1 r.2.2.1 r.2.2.2) := rfl

/-! ### Gate 1 (`#22` `Handler` with an SPL `TransferChecked`) -/

private def gateStateSpec : AccountSpec (Fin 7) :=
  { writable := true, owner := .program, minSize := 24 }

private def gateSplCall : SplTransferCall (Fin 7) (UInt64 × UInt64 × UInt64) (UInt64 × UInt64) where
  tokProg  := 6
  src      := 2
  mint     := 3
  dst      := 4
  auth     := .signer 5
  amount   := fun r _ => r.2.2
  decimals := fun _ => 6

/-- This gate's data has no opcode of its own before the amount. -/
arguments GateSplArgs where
  amount : u64 @ 0

/-- Two records and a `TransferChecked` that the user signed. -/
@[inline] def gateSplHandler (now : UInt64) :
    Handler 2 (Fin 7) GateSplArgs.len (UInt64 × UInt64 × UInt64) (UInt64 × UInt64) where
  targets  := vec2 0 1
  specs    := [(0, gateStateSpec), (1, gateStateSpec), (5, { signer := true })]
  distinct := [(0, 1)]
  read     := do
    let b0 ← Query.word 0 8
    let b1 ← Query.word 1 8
    let amt ← GateSplArgs.arg.amount
    return (b0, b1, amt)
  compute  := fun r _ => do
    let b0' ← DslArith.checkedSub r.1 r.2.2 Err.insufficientFunds
    let b1' ← DslArith.checkedAdd r.2.1 r.2.2 Err.arithmeticOverflow
    return (b0', b1')
  fields   := vec2 (fun _ _ res => Writes.put 8 res.1 (Writes.put 16 now Writes.nil))
    (fun _ _ res => Writes.put 8 res.2 (Writes.put 16 now Writes.nil))
  event    := fun _ _ _ => ⟨1, 0, 0, 0, 0⟩
  after    := fun a _ b p => gateSplCall.run a b p

/-- Certified `#22` (`Handler` with an SPL `TransferChecked`) entrypoint via `dsl_entry`. -/
def certGateSpl (input : Ptr) : SolanaM Unit :=
  dsl_entry gateSplHandler getClockSlot Err.invalidAccountData input

theorem certGateSpl_eq : certGateSpl = Handler.entry gateSplHandler getClockSlot Err.invalidAccountData :=
  funext fun _ => verifiedBody_eq _ _

/-! ### Gate 2 (`#25` `DslFeeds` Pyth V2 PriceUpdateV2) -/

def gatePythFeedId : Pubkey := ⟨0x1111, 0x2222, 0x3333, 0x4444⟩

@[inline] def certGatePythV2Spec (target feed : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr) : SolanaM Unit := do
  SolanaM.require (ix.len >= 16) Err.invalidInstructionData
  let wr ← AccountView.isWritable target
  SolanaM.require wr Err.invalidAccountData
  let owned ← pubkeyEq (AccountView.ownerPtr target) pid
  SolanaM.require owned Err.illegalOwner
  let dlen ← AccountView.dataLen target
  SolanaM.require (dlen >= 16) Err.invalidAccountData
  let flen ← AccountView.dataLen feed
  SolanaM.require (flen >= 133) Err.invalidAccountData
  let curSlot ← loadU64 ix.ptr 0
  let curTime ← loadU64 ix.ptr 8
  let cur : Query.Cursor LoopRole := (Query.Cursor.fixed (loopSlot2 target feed) ix pid)
  let r ← (queryPythV2 (l := 16) 1).run cur
  (requireValidPythV2 r gatePythFeedId curSlot 20 curTime 60 100 0x7025 30).run
  storeU64 (AccountView.dataPtr target) 0 r.price
  storeU64 (AccountView.dataPtr target) 8 r.postedSlot

/-- Certified `#25` (`DslFeeds` Pyth V2) entrypoint anchored to `certGatePythV2Spec` by `rfl`. -/
def certGatePythV2 (input : Ptr) : SolanaM Unit := do
  let (target, feed, ix, pid) ← Input.parseStrict2 input Err.invalidAccountData
  unroll_handler [certGatePythV2Spec, loopSlot2, queryPythV2, pythV2FullLayout,
    requireValidPythV2, requirePythConfBps, requireFreshSlot, requireFreshTimeSkew,
    DslPubkeyQuery.pubkeyField, Query.word, Query.byte, Query.tag, Query.bind, Query.pure,
    Query.Scalar.bind, Query.Scalar.pure, Query.Scalar.require, isPosI64, isNonNegI64,
    gatePythFeedId, PYTH_V2_DISCRIMINATOR, PYTH_V2_VER_FULL]
    (certGatePythV2Spec target feed ix pid)

theorem certGatePythV2_eq (input : Ptr) :
    certGatePythV2 input =
      (Input.parseStrict2 input Err.invalidAccountData >>= fun r =>
        certGatePythV2Spec r.1 r.2.1 r.2.2.1 r.2.2.2) := rfl

/-! ### Gate 3 (`#26` `DslCpiBind` `invokeBoundSigned`) -/

def gateBoundTargetProg : Pubkey := ⟨0xA1A2A3A4A5A6A7A8, 0xB1B2B3B4B5B6B7B8, 0xC1C2C3C4C5C6C7C8, 0xD1D2D3D4D5D6D7D8⟩

@[inline] def certGateCpiBindSpec (prog acct : AccountView) (ix : LeanSVM.ByteSlice) : SolanaM Unit :=
  invokeBoundSigned gateBoundTargetProg 112 prog ix [(acct, 1, 0)] [acct] 0 0 Err.incorrectProgramId

/-- Certified `#26` (`DslCpiBind` `invokeBoundSigned`) entrypoint anchored by `rfl`. -/
def certGateCpiBind (input : Ptr) : SolanaM Unit := do
  let (prog, acct, ix, _pid) ← Input.parseStrict2 input Err.invalidAccountData
  LeanSVM.Verify.DslCpiEffect.requirePubkeyEq prog gateBoundTargetProg Err.incorrectProgramId
  svm_invoke_signed prog ix metas [(acct, 1, 0)] infos [acct] seeds 0 0

theorem certGateCpiBind_eq (input : Ptr) :
    certGateCpiBind input =
      (Input.parseStrict2 input Err.invalidAccountData >>= fun r =>
        certGateCpiBindSpec r.1 r.2.1 r.2.2.1) := rfl

/-! ### Gate 4 (`#27` `DslIxSysvar`) -/

@[inline] def certGateIxSysvarSpec (target ixSys : AccountView) (ix : LeanSVM.ByteSlice)
    (pid : Ptr) : SolanaM Unit := do
  let wr ← AccountView.isWritable target
  SolanaM.require wr Err.invalidAccountData
  let owned ← pubkeyEq (AccountView.ownerPtr target) pid
  SolanaM.require owned Err.illegalOwner
  let dlen ← AccountView.dataLen target
  SolanaM.require (dlen >= 16) Err.invalidAccountData
  let cur : Query.Cursor LoopRole := (Query.Cursor.fixed (loopSlot2 target ixSys) ix pid)
  (requireIxSysvar (l := 0) 1 Err.invalidAccountData).run cur
  let (_curIdx, entry) ← (queryIxSysvarCurrentEntry (l := 0) 1 Err.invalidAccountData).run cur
  let w0 ← (queryIxSysvarDataWord (l := 0) 1 entry 0 Err.invalidAccountData).run cur
  storeU64 (AccountView.dataPtr target) 0 w0
  storeU64 (AccountView.dataPtr target) 8 entry.numAccounts.toUInt64

/-- Certified `#27` (`DslIxSysvar`) entrypoint anchored to `certGateIxSysvarSpec` by `rfl`. -/
def certGateIxSysvar (input : Ptr) : SolanaM Unit := do
  let (target, ixSys, ix, pid) ← Input.parseStrict2 input Err.invalidAccountData
  unroll_handler [certGateIxSysvarSpec, loopSlot2, requireIxSysvar,
    DslPubkeyQuery.requireKeyEqConst, DslPubkeyQuery.keyEqConst,
    queryIxSysvarCurrentEntry, queryIxSysvarCurrentIndex, queryIxSysvarEntry,
    queryIxSysvarNumInstructions, queryIxSysvarDataWord,
    queryU16, DslPubkeyQuery.pubkeyField, Query.size, Query.word, Query.byte,
    Query.bind, Query.pure, Query.check, Query.Key.ptr, sysvarInstructionsId]
    (certGateIxSysvarSpec target ixSys ix pid)

theorem certGateIxSysvar_eq (input : Ptr) :
    certGateIxSysvar input =
      (Input.parseStrict2 input Err.invalidAccountData >>= fun r =>
        certGateIxSysvarSpec r.1 r.2.1 r.2.2.1 r.2.2.2) := rfl

/-! ### Unified Multi-Opcode Dispatcher (`ops 0..4`) -/

/-- Unified 5-opcode certified dispatcher exercising `#11`, `#22`, `#25`, `#26`, `#27`
    in a single sBPF v3 ELF binary. -/
def dslCertGateEntrypoint (input : Ptr) : SolanaM Unit := do
  let n ← Input.numAccounts input
  SolanaM.require (n >= 2) Err.notEnoughAccountKeys
  let after ← Input.skipAccounts (Input.firstAccount input) n
  let ixLen ← rawLoadU64 after
  SolanaM.require (ixLen >= 1) Err.invalidInstructionData
  let op ← loadU8 (after + 8) 0
  if op == 0 then certGateLoop input
  else if op == 1 then certGateSpl input
  else if op == 2 then certGatePythV2 input
  else if op == 3 then certGateCpiBind input
  else if op == 4 then certGateIxSysvar input
  else SolanaM.fail Err.invalidInstructionData

#eval show Lean.Elab.Command.CommandElabM Unit from do
  match LeanSVM.Compiler.compileEntrypointCertifiedStrict (← Lean.getEnv) ``dslCertGateEntrypoint with
  | .ok res =>
    if !res.lowerValid || res.heapBytes != 0 then throwError "{res.lowerValid} {res.heapBytes}"
  | .error err => throwError "does not certify: {err}"

end Examples.DslCertGate

#eval LeanSVM.Verify.Hygiene.auditNamespace "Examples.DslCertGate."
