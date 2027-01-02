import LeanSVM.Verify.AgaveTxn
import LeanSVM.Verify.DslCreateRecordFacts
import LeanSVM.Verify.DslCreateRecordRent
import LeanSVM.Verify.CpiStageTactic

/-!
# LeanSVM.Verify.DslCreateRecordTest

Concrete runs of `createRecord` on serialized transactions under `defaultCpiHandler`. Only the payer
signs the transaction. The target's authority comes from its PDA seeds.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslCreateRecordTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.DslCreateRecord LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.DslLifecycle LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.SvmPeel LeanSVM.Verify.TxForward
open LeanSVM.Verify.MathSpecs LeanSVM.Verify.CpiStageTactic

def testPid    : Pubkey := ⟨10, 11, 12, 13⟩
def payerKey   : Pubkey := ⟨20, 21, 22, 23⟩
def seedKeyA   : Pubkey := ⟨30, 31, 32, 33⟩
def seedKeyB   : Pubkey := ⟨40, 41, 42, 43⟩
def testTag    : UInt32 := 0x564F5445
/-- PDA of `[testTag, seedKeyA, seedKeyB, 253]` under `testPid`. -/
def recordKey  : Pubkey :=
  ⟨2007317299715448088, 13990741158666618212, 1384377160940121677, 4816505554558135315⟩

def accounts (payer held : UInt64) (k : Pubkey) : Option ChainAcct :=
  if k = systemProgId then some ⟨k, systemProgId, 1, ByteArray.empty, true⟩
  else if k = payerKey then some ⟨k, systemProgId, payer, ByteArray.empty, false⟩
  else if k = recordKey then if held = 0 then none else some ⟨k, systemProgId, held, ByteArray.empty, false⟩
  else if k = seedKeyA then some ⟨k, testPid, 500, ByteArray.empty, false⟩
  else if k = seedKeyB then some ⟨k, systemProgId, 600, ByteArray.empty, false⟩
  else none

private theorem accounts_key (payer held : UInt64) (k : Pubkey) (a : ChainAcct)
    (h : accounts payer held k = some a) : a.key = k := by
  unfold accounts at h
  repeat' split at h
  all_goals simp only [Option.some.injEq, reduceCtorEq] at h
  all_goals rw [← h]

def chain (payer held : UInt64) : Chain where
  accts := accounts payer held
  keysConsistent := accounts_key payer held

def metas (sys target : Pubkey) (payerW targetW : Bool := true) : List TxAccMeta :=
  [⟨sys, false⟩, ⟨payerKey, payerW⟩, ⟨target, targetW⟩, ⟨seedKeyA, false⟩, ⟨seedKeyB, false⟩]

/-- Fixture around the step: write the signer seeds, then create a 64-byte record with two fields. The
    bump is fixed test data. This is not a pattern for a handler, which must find the bump itself. -/
def create (slot : Nat → AccountView) (pid : Ptr) (bump : UInt8) (lamports : UInt64) : SolanaM Unit := do
  let buf ← stackAlloc 88
  let sig ← CPI.writePdaSigner4 buf testTag (AccountView.keyPtr (slot 3)) (AccountView.keyPtr (slot 4)) bump
  createRecord (slot 0) (slot 1) (slot 2) pid lamports 64 sig (.put 0 77 (.put 56 lamports .nil))

/-- Run as a top-level instruction, with the runtime's account checks before each CPI and at the end. -/
def exec (payer held lamports : UInt64) (bump : UInt8) (ms : List TxAccMeta) : Chain × Bool :=
  let specs := txAccSpecs (chain payer held) ms [payerKey]
  executeAgaveTxnWithStatus (chain payer held) testPid
    (fun _ => create (accPtr ACC_MEM_LO specs) (afterAccsPtr ACC_MEM_LO specs + 8 + 0) bump lamports)
    ms [payerKey] ByteArray.empty

def ok : List TxAccMeta := metas systemProgId recordKey

private def summary (r : Chain × Bool) : Bool × List (Option (UInt64 × Bool × UInt64 × UInt64)) :=
  (r.2, [recordKey, payerKey, seedKeyB].map fun k => (r.1.accts k).map fun a =>
    (a.lamports, a.owner == testPid && a.data.size == 64, byteArrayReadU64 a.data 0, byteArrayReadU64 a.data 56))

-- Fresh target, partly funded target, target that already holds more, payer spending everything.
#guard summary (exec 10000 0 2000 253 ok) ==
  (true, [some (2000, true, 77, 2000), some (8000, false, 0, 0), some (600, false, 0, 0)])
#guard summary (exec 10000 500 2000 253 ok) ==
  (true, [some (2000, true, 77, 2000), some (8500, false, 0, 0), some (600, false, 0, 0)])
#guard summary (exec 10000 2500 2000 253 ok) ==
  (true, [some (2500, true, 77, 2000), some (10000, false, 0, 0), some (600, false, 0, 0)])
#guard summary (exec 2000 0 2000 253 ok) ==
  (true, [some (2000, true, 77, 2000), none, some (600, false, 0, 0)])
-- Wrong seeds, so nothing authorizes the target. Then a payer without enough lamports.
#guard (exec 10000 0 2000 252 ok).2 == false
#guard (exec 1999 0 2000 253 ok).2 == false

/-- The step fails with `code` before any CPI. -/
private def rejects (ms : List TxAccMeta) (code : UInt64) : Bool :=
  let specs := txAccSpecs (chain 10000 0) ms [payerKey]
  match create (accPtr ACC_MEM_LO specs) (afterAccsPtr ACC_MEM_LO specs + 8 + 0) 253 2000
      (serializeAgaveTx (chain 10000 0) ms [payerKey] ByteArray.empty testPid) with
  | .err e t => e == code && t.cpiTrace.length == 0
  | .ok _ _ => false

#guard rejects (metas ⟨9, 9, 9, 9⟩ recordKey) Err.incorrectProgramId
#guard rejects (metas systemProgId recordKey (payerW := false)) Err.invalidAccountData
#guard rejects (metas systemProgId recordKey (targetW := false)) Err.invalidAccountData
#guard rejects (metas systemProgId seedKeyA) Err.accountAlreadyInitialized
-- The payer listed again: a duplicate slot, whose flag bytes are zero.
#guard rejects (metas systemProgId payerKey) Err.invalidAccountData

/-- `payer = target`, seen by the step as one account passed twice. -/
private def rejectsSelf : Bool :=
  let specs := txAccSpecs (chain 10000 0) ok [payerKey]
  let slot := accPtr ACC_MEM_LO specs
  let step := createRecord (slot 0) (slot 1) (slot 1) (afterAccsPtr ACC_MEM_LO specs + 8 + 0) 2000 64 0 .nil
  match step (serializeAgaveTx (chain 10000 0) ok [payerKey] ByteArray.empty testPid) with
  | .err e t => e == Err.invalidAccountData && t.cpiTrace.length == 0
  | .ok _ _ => false

#guard rejectsSelf

/-- Run the bare step without fields on `accts`, for a record of `space` bytes. -/
private def bare (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (payer : Nat) (space : UInt64) : SvmStep Unit :=
  let specs := txAccSpecs c ms sg
  let slot := accPtr ACC_MEM_LO specs
  let step := do
    let buf ← stackAlloc 88
    let sig ← CPI.writePdaSigner4 buf testTag (AccountView.keyPtr (slot 3)) (AccountView.keyPtr (slot 4)) 253
    createRecord (slot 0) (slot payer) (slot 2) (afterAccsPtr ACC_MEM_LO specs + 8 + 0) 2000 space sig .nil
      (fun _ h => nomatch h)
  step (serializeAgaveTx c ms sg ByteArray.empty testPid)

/-- The step fails with `code` after exactly `calls` successful CPIs. -/
private def failsWith (r : SvmStep Unit) (code : UInt64) (calls : Nat) : Bool :=
  match r with
  | .err e t => e == code && t.cpiTrace.length == calls
  | .ok _ _ => false

private def succeeds (r : SvmStep Unit) : Bool :=
  match r with
  | .ok _ _ => true
  | .err _ _ => false

/-- The record address is a System account that already has 8 bytes of data. -/
private def chainWithData : Chain where
  accts k := if k = recordKey then some ⟨k, systemProgId, 500, ⟨Array.replicate 8 0⟩, false⟩ else accounts 10000 0 k
  keysConsistent := fun k a h => by
    split at h
    · cases h
      rfl
    · exact accounts_key 10000 0 k a h

-- A target that already has data is rejected before any CPI.
#guard failsWith (bare chainWithData ok [payerKey] 1 64) Err.accountAlreadyInitialized 0
-- 10240 bytes is the largest record. One byte more passes the transfer and fails in Allocate.
#guard succeeds (bare (chain 10000 0) ok [payerKey] 1 10240)
#guard failsWith (bare (chain 10000 0) ok [payerKey] 1 10241) 1 1

-- A field outside the record does not type-check.
/--
error: could not synthesize default value for parameter '_fits' using tactics
---
error: unsolved goals
⊢ False
-/
#guard_msgs in
example : SolanaM Unit := createRecord 0 0 0 0 1 64 0 (.put 57 1 .nil)

/-! ### The general theorem on a concrete transaction where only the payer signs -/

theorem bounds : AgaveTxBounds (chain 10000 0) ok [payerKey] ByteArray.empty := by
  unfold AgaveTxBounds
  decide +kernel

theorem boundsHeld : AgaveTxBounds (chain 10000 500) ok [payerKey] ByteArray.empty := by
  unfold AgaveTxBounds
  decide +kernel

/-- The record address already belongs to the program, with 0 lamports and no data. -/
def chainOwned : Chain where
  accts k := if k = recordKey then some ⟨k, testPid, 0, ByteArray.empty, false⟩ else accounts 10000 0 k
  keysConsistent := fun k a h => by
    split at h
    · cases h
      rfl
    · exact accounts_key 10000 0 k a h

theorem boundsOwned : AgaveTxBounds chainOwned ok [payerKey] ByteArray.empty := by
  unfold AgaveTxBounds
  decide +kernel

/-- `create` at the start of the transaction. -/
def runState {c : Chain} (hB : AgaveTxBounds c ok [payerKey] ByteArray.empty) (bump : UInt8 := 253) :
    SvmStep Unit :=
  let b := HandlerContract.canonical hB testPid
  create b.slotPtr b.progIdPtr bump 2000 (b.sPreCpi defaultCpiHandler)

/-- Writing the seeds touches only the stack. -/
private theorem seeds_ok {k1 k2 : Ptr} {bump : UInt8} {s t : SvmState} {buf sig : Ptr}
    (hSp : s.stackSp = STACK_MEM_HI)
    (h : (stackAlloc 88 >>= fun buf => CPI.writePdaSigner4 buf testTag k1 k2 bump) s = .ok sig t)
    (hBuf : buf = STACK_MEM_HI - 88) : CpiInvokeAuto.CpiScratchFrame buf s.stackSp s t := by
  obtain ⟨p, s1, hAlloc, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj hAlloc
  have hP : s.stackSp - ((88 + 7) &&& 0xFFFFFFFFFFFFFFF8) = buf := by
    rw [hSp, hBuf]
    rfl
  rw [hP] at h
  have start : CpiInvokeAuto.CpiScratchFrame buf s.stackSp s { s with stackSp := buf } :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, rfl⟩
  have hB : buf.toNat ≤ buf.toNat ∧ buf.toNat + 88 ≤ s.stackSp.toNat := by
    rw [hSp, hBuf]
    decide
  exact ScratchConfined.writePdaSigner4 hB _ sig t start h

/-- So `createRecord_commit` covers `create` on any chain. The last conclusion is
    `createRecordEffect_lamports`, with every hypothesis taken from `createRecord_commit`. -/
theorem create_commit {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (b : TxSlotBundle c ms sg ix pid ms.length) {S P T : Fin ms.length} (hS : S.val = 0) (hP : P.val = 1)
    (hT : T.val = 2) {bump : UInt8} {lamports : UInt64} (full : ∀ j : Fin ms.length, b.nonDup j = true)
    {s post : SvmState}
    (frame : MemStackOr b.sPre s (fun _ => False)) (hSp : s.stackSp = STACK_MEM_HI)
    (hHand : s.cpiHandler = defaultCpiHandler) (lens : s.callerSlots = b.sPre.callerSlots)
    (h : create b.slotPtr b.progIdPtr bump lamports s = .ok () post) :
    let effect := createRecordEffect c pid (b.key P) (b.key T) lamports 64 [(0, 77), (56, lamports)]
    (commitIx c ms sg post).acctOrEmpty = effect ∧
      (commitIx c ms sg post).accts (b.key T) = some (effect (b.key T)) ∧
      (effect (b.key P)).lamports.toNat + (effect (b.key T)).lamports.toNat =
        (c.acctOrEmpty (b.key P)).lamports.toNat + (c.acctOrEmpty (b.key T)).lamports.toNat := by
  unfold create at h
  rw [← hS, ← hP, ← hT] at h
  obtain ⟨buf, s1, hAlloc, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨sig, s2, hSig, h⟩ := (bind_ok_iff ..).mp h
  have sc := seeds_ok hSp ((bind_ok_iff ..).mpr ⟨buf, s1, hAlloc, hSig⟩) rfl
  have hSp2 := sc.sp
  have hRoom : 480 < s2.stackSp.toNat ∧ s2.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    rw [hSp2]
    decide
  have frame2 : MemStackOr b.sPre s2 (fun _ => False) := fun x hx =>
    (sc.agreeAbove x (by
      rw [hSp]
      exact Nat.le_of_not_lt fun hl => hx (Or.inl hl))).trans (frame x hx)
  have hHand2 : s2.cpiHandler = defaultCpiHandler := sc.handler.trans hHand
  have E := createRecord_commit (defaultCpiHandler_satisfies_cpiPolicyNested pid) b (full S) (full P) (full T)
    (fields := .put 0 77 (.put 56 lamports .nil)) (lamports := lamports) (space := 64) (sig := sig)
    (s := s2) (post := post) frame2 hHand2 hRoom (sc.origDataLens.trans lens) h
  obtain ⟨all, record, funded, fits, -, -, -, -, distinct⟩ := E
  exact ⟨all, record, createRecordEffect_lamports distinct funded fits⟩

/-- What `record_created` and `record_topped_up` say about the state after the instruction. -/
private theorem created {payer held : UInt64} (hB : AgaveTxBounds (chain payer held) ok [payerKey] ByteArray.empty)
    (full : ∀ j : Fin ok.length, (HandlerContract.canonical hB testPid).nonDup j = true)
    (hOk : (match runState hB with | .ok _ _ => true | .err _ _ => false) = true) :
    ∃ post, runState hB = .ok () post ∧
      let after := commitIx (chain payer held) ok [payerKey] post
      let effect := createRecordEffect (chain payer held) testPid payerKey recordKey 2000 64 [(0, 77), (56, 2000)]
      after.accts recordKey = some (effect recordKey) ∧ after.acctOrEmpty = effect := by
  cases hR : runState hB with
  | err _ _ =>
    rw [hR] at hOk
    cases hOk
  | ok _ post =>
    have h := create_commit (HandlerContract.canonical hB testPid) (S := ⟨0, by decide⟩) (P := ⟨1, by decide⟩)
      (T := ⟨2, by decide⟩) rfl rfl rfl full (MemStackOr.refl _ _) rfl rfl rfl hR
    exact ⟨post, rfl, h.2.1, h.1⟩

/-- **Kernel witness.** Only the payer signs. The run succeeds, and afterwards the record exists with the
    declared owner, lamports and contents, and the payer paid exactly that. -/
theorem record_created : ∃ post, runState bounds = .ok () post ∧
    let after := commitIx (chain 10000 0) ok [payerKey] post
    after.accts recordKey = some ⟨recordKey, testPid, 2000,
      applyWordsBytes (zeroData 64) [(0, 77), (56, 2000)], false⟩ ∧
    after.acctOrEmpty payerKey = ⟨payerKey, systemProgId, 8000, ByteArray.empty, false⟩ := by
  obtain ⟨post, h, hT, hAll⟩ := created bounds (by decide +kernel) (by decide +kernel)
  exact ⟨post, h, hT, congrFun hAll payerKey⟩

/-- **Kernel witness, top-up.** Somebody sent 500 lamports to the address before. The record is created all
    the same, and the payer adds only the missing 1500. -/
theorem record_topped_up : ∃ post, runState boundsHeld = .ok () post ∧
    let after := commitIx (chain 10000 500) ok [payerKey] post
    after.accts recordKey = some ⟨recordKey, testPid, 2000,
      applyWordsBytes (zeroData 64) [(0, 77), (56, 2000)], false⟩ ∧
    after.acctOrEmpty payerKey = ⟨payerKey, systemProgId, 8500, ByteArray.empty, false⟩ := by
  obtain ⟨post, h, hT, hAll⟩ := created boundsHeld (by decide +kernel) (by decide +kernel)
  exact ⟨post, h, hT, congrFun hAll payerKey⟩

/-- **Kernel witness.** The other accounts are as before at the end of the transaction, and payer and record
    together hold what the payer held. -/
theorem others_unchanged : ∃ post, runState bounds = .ok () post ∧
    let after := commitIx (chain 10000 0) ok [payerKey] post
    (∀ k, k ≠ payerKey → k ≠ recordKey →
      (reapZeroLamportAccounts after).accts k = (chain 10000 0).accts k) ∧
    (after.acctOrEmpty payerKey).lamports.toNat + (after.acctOrEmpty recordKey).lamports.toNat = 10000 := by
  obtain ⟨post, h, -, hAll⟩ := created bounds (by decide +kernel) (by decide +kernel)
  refine ⟨post, h, fun k => createRecord_others hAll fun k a found => ?_, ?_⟩
  · change accounts 10000 0 k = some a at found
    unfold accounts at found
    repeat' split at found
    all_goals simp only [Option.some.injEq, reduceCtorEq] at found
    all_goals rw [← found]
    all_goals simp_all
  · rw [hAll]
    exact createRecordEffect_lamports (by decide) (by decide) (by decide)

/-- This one run with seeds for another address fails. It is an example, not a theorem about all seeds. -/
theorem wrong_seeds : (match runState bounds 252 with | .ok _ _ => false | .err _ _ => true) = true := by
  decide +kernel

/-- A target that the program already owns is rejected, even with 0 lamports and no data. Such an account
    exists between two instructions of a transaction, for example after a close. -/
theorem owned_empty_target_rejected :
    (match runState boundsOwned with
      | .ok _ _ => false
      | .err e t => e == Err.accountAlreadyInitialized && t.cpiTrace.length == 0) = true := by
  decide +kernel

/-- `rentMinimum` under the given Rent sysvar: the result, or the error code. -/
def minimum (rate threshold space : UInt64) (bound : space ≤ 10240 := by decide) : Except UInt64 UInt64 :=
  let s : SvmState := { (SvmState.empty : SvmState) with
    stackSp := STACK_MEM_HI, rent := ⟨rate, threshold, 50⟩ }
  match rentMinimum space bound s with
  | .ok v _ => .ok v
  | .err e _ => .error e

private def is (expected : UInt64) : Except UInt64 UInt64 → Bool
  | .ok v => v == expected
  | .error _ => false
private def refused : Except UInt64 UInt64 → Bool
  | .ok _ => false
  | .error e => e == Err.invalidArgument

-- Mainnet values at slot 484722873: threshold 1.0. Then the older representation with threshold 2.0.
#guard is 754475 (minimum 2575 0x3ff0000000000000 165)
#guard is 2039280 (minimum 3480 0x4000000000000000 165)
#guard is 329600 (minimum 2575 0x3ff0000000000000 0)
-- Threshold 1.5, a rate of 0 and a rate above the bound.
#guard refused (minimum 2575 0x3ff8000000000000 165)
#guard refused (minimum 0 0x3ff0000000000000 165)
#guard is (293 * 0x8000000000) (minimum 0x8000000000 0x3ff0000000000000 165)
#guard refused (minimum 0x8000000001 0x3ff0000000000000 165)

end LeanSVM.Verify.DslCreateRecordTest

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslCreateRecordTest."
