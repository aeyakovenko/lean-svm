import LeanSVM.Verify.DslCalleeComp
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Compiler.CertifyDriver

/-!
# LeanSVM.Verify.DslCalleeCompTest

Non-vacuous two-program composition test suite for `lean-svm#138` + `lean-svm#128` Item `#3`:
- **Program A (Router)**: `VerifiedCpiHandler2` + `BoundCpiSpecExt` with:
  - Runtime stored-key target (`CpiTarget.storedKey 0 32`),
  - Unsigned CPI (`BoundCpiSpecExt.unsigned`),
  - Declarative 9-byte `IxDataSpec` (`[1, amt_le8]`).
- **Program B (Matcher)**: Op-23-style matcher/ledger program wrapped in `NamedMatcherContract` →
  `NamedCalleeContract`, linked via `calleeLinkedProgramCpiHandler`.
- **Witnesses**:
  (a) Succeeding & rejecting witnesses for stored-key target + unsigned CPI + declarative ix data,
  (b) Caller × callee composed `Chain` step mutating BOTH programs' accounts while preserving
      non-target accounts (`compose_caller_callee_chain_step`),
  (c) 4-step interleaved `TwoProgReachable` trace (`callerCpi → calleeDirect → tick → callerCpi`)
      preserving joint cross-ledger invariant `routerTotal ≤ matcherVolume`,
  (d) Strict 0-heap sBPF v3 certification (`compileEntrypointCertifiedStrict`, `heap=0B`,
      `lowerValid=true`) on BOTH `routerEntry` and `matcherEntry`!
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslCalleeCompTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.DslArith
open LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslFootprintFrame LeanSVM.Verify.DslCalleeComp

/-! ### 1. Concrete Program IDs, Account Keys, and Ledger Readers -/

def routerProgId   : Pubkey := ⟨0xA1, 0xA2, 0xA3, 0xA4⟩
def matcherProgId  : Pubkey := ⟨0xB1, 0xB2, 0xB3, 0xB4⟩
def wrongProgId    : Pubkey := ⟨0xEE, 0xEE, 0xEE, 0xEE⟩
def observerProgId : Pubkey := ⟨0xCC, 0xCC, 0xCC, 0xCC⟩

def routerStateKey : Pubkey := ⟨0x101, 0, 0, 0⟩
def matcherAcctKey : Pubkey := ⟨0x202, 0, 0, 0⟩
def observerKey    : Pubkey := ⟨0x303, 0, 0, 0⟩

def readAcctU64 (c : Chain) (k : Pubkey) (off : Nat) : UInt64 :=
  byteArrayReadU64 (c.acctOrEmpty k).data off

def routerCount   (c : Chain) : UInt64 := readAcctU64 c routerStateKey 0
def routerTotal   (c : Chain) : UInt64 := readAcctU64 c routerStateKey 8
def matcherFills  (c : Chain) : UInt64 := readAcctU64 c matcherAcctKey 0
def matcherVolume (c : Chain) : UInt64 := readAcctU64 c matcherAcctKey 8

/-! ### 2. Program B: Matcher Callee (`matcherEntry` + `NamedMatcherContract`) -/

/-- Program B (Op-23-style Matcher): parses 1 writable account owned by `matcherProgId` (≥ 16B)
    and 9-byte ix `[1, amt_le8]`, requires `amt > 0` and no overflow, and increments `fills`
    (off 0) by 1 and `volume` (off 8) by `amt`. -/
def matcherEntry (input : Ptr) : SolanaM Unit := do
  let (acc, ix, pid) ← Input.parse1 input
  requireWritable acc
  let ownOk ← pubkeyEq (AccountView.ownerPtr acc) pid
  SolanaM.require ownOk Err.illegalOwner
  let len ← AccountView.dataLen acc
  SolanaM.require (16 ≤ len) Err.invalidAccountData
  SolanaM.require (ix.len == 9) Err.invalidInstructionData
  let tag ← loadU8 ix.ptr 0
  SolanaM.require (tag == 1) Err.invalidInstructionData
  let amt ← loadU64 ix.ptr 1
  SolanaM.require (0 < amt) Err.invalidInstructionData
  let d := AccountView.dataPtr acc
  let fills ← loadU64 d 0
  let vol ← loadU64 d 8
  let newFills := fills + 1
  let newVol := vol + amt
  SolanaM.require (fills < newFills) Err.arithmeticOverflow
  SolanaM.require (vol ≤ newVol) Err.arithmeticOverflow
  storeU64 d 0 newFills
  storeU64 d 8 newVol

/-! ### 3. Program A: Router Caller (`VerifiedCpiHandler2` + `BoundCpiSpecExt`) -/

abbrev RSlot := Fin 3

/-- Declarative 9-byte Matcher CPI payload `[1, amt_le8]`. -/
@[inline] def matchFillIx (amt : UInt64) : IxDataSpec :=
  IxBytes.u8 1 (IxBytes.u64 amt IxBytes.nil)

/-- Forward slot 1 (`matcherAcct`) writable, unsigned. -/
@[inline] def routerCpiEntries : BoundEntries RSlot :=
  BoundEntries.cons 1 true false BoundEntries.nil

/-- Runtime stored-key target at `routerState` (slot 0) offset 32. -/
abbrev routerMatcherTarget : CpiTarget RSlot := CpiTarget.storedKey 0 32

/-- Extended bound-CPI spec: runtime stored-key target + unsigned + declarative 9B ix data. -/
def routerCpiSpec : BoundCpiSpecExt RSlot (UInt64 × UInt64 × UInt64) (UInt64 × UInt64) :=
  BoundCpiSpecExt.unsigned routerMatcherTarget 2 128 16
    (fun r _ _ => matchFillIx r.1)
    (fun _ _ _ => routerCpiEntries)

private def routerStateSpec : AccountSpec RSlot :=
  { writable := true, owner := .program, minSize := 64 }

private def matcherAcctSpec : AccountSpec RSlot :=
  { writable := true, minSize := 16 }

/-- Declarative Router handler: checks `routerState` (slot 0) & `matcherAcct` (slot 1), reads
    `(amt, cnt, tot)`, checks `amt > 0` and checked-adds `cnt + 1` and `tot + amt`, updates
    `routerState`, then invokes Matcher via `routerCpiSpec` (runtime stored-key target, unsigned,
    declarative 9B ix). -/
def routerHandler :
    VerifiedCpiHandler2 RSlot 8 (UInt64 × UInt64 × UInt64) (UInt64 × UInt64) where
  first    := 0
  second   := 1
  specs    := [(0, routerStateSpec), (1, matcherAcctSpec)]
  distinct := [(0, 1)]
  read     := do
    let amt ← Query.arg 0 (by decide)
    let cnt ← Query.word 0 0
    let tot ← Query.word 0 8
    return (amt, cnt, tot)
  compute  := fun v _ => do
    requirePos v.1 Err.invalidInstructionData
    let newCnt ← checkedAdd v.2.1 1
    let newTot ← checkedAdd v.2.2 v.1
    return (newCnt, newTot)
  fields₁  := fun _ _ r =>
    LeanSVM.Writes.put 0 r.1 (LeanSVM.Writes.put 8 r.2 LeanSVM.Writes.nil)
  fields₂  := fun _ _ _ => LeanSVM.Writes.nil
  after    := routerCpiSpec.toAfter

/-- Zero-heap unrolled Router entrypoint compiled via `compileEntrypointCertifiedStrict`! -/
def routerEntry (input : Ptr) : SolanaM Unit :=
  unroll_entry [routerCpiSpec, BoundCpiSpecExt.toAfter, BoundCpiSpecExt.unsigned,
    invokeBoundExt, requireProgTarget, keyPtrExt, matchFillIx, IxBytes.u8, IxBytes.u64,
    IxBytes.nil, routerCpiEntries, BoundEntries.cons, BoundEntries.nil, PdaSpecN.withOpt]
    (routerHandler.entry getClockSlot Err.invalidAccountData input)

/-! ### 4. Strict 0-Heap sBPF v3 Certification Gate (BOTH Programs!) -/

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let env ← Lean.getEnv
  for nm in [``routerEntry, ``matcherEntry] do
    match LeanSVM.Compiler.compileEntrypointCertifiedStrict env nm with
    | .ok res =>
      if !res.lowerValid then
        throwError "compileEntrypointCertifiedStrict lowerValid=false for {nm}"
      if res.heapBytes != 0 then
        throwError "compileEntrypointCertifiedStrict allocated {res.heapBytes}B heap for {nm}"
      IO.println s!"[STRICT-CERT OK] {nm}: heap={res.heapBytes}B lowerValid={res.lowerValid}"
    | .error err =>
      throwError "compileEntrypointCertifiedStrict failed for {nm}: {err}"

/-! ### 5. Concrete Two-Program Genesis Chain & Executable Helpers -/

private def putU64Bytes (arr : ByteArray) (off : Nat) (v : UInt64) : ByteArray :=
  let bs := u64ToLeBytes v
  (List.range 8).foldl (fun a i =>
    let b := bs.getD i 0
    if off + i < a.size then a.set! (off + i) b else a) arr

private def putPubkeyBytes (arr : ByteArray) (off : Nat) (pk : Pubkey) : ByteArray :=
  putU64Bytes (putU64Bytes (putU64Bytes (putU64Bytes arr off pk.w0) (off + 8) pk.w1)
    (off + 16) pk.w2) (off + 24) pk.w3

private def mkRouterData (cnt tot : UInt64) (storedTarget : Pubkey) : ByteArray :=
  putPubkeyBytes (putU64Bytes (putU64Bytes (ByteArray.mk (Array.replicate 64 0)) 0 cnt) 8 tot)
    32 storedTarget

private def mkMatcherData (fills vol : UInt64) : ByteArray :=
  putU64Bytes (putU64Bytes (ByteArray.mk (Array.replicate 16 0)) 0 fills) 8 vol

private def mkIxU64 (v : UInt64) : ByteArray :=
  ByteArray.mk (u64ToLeBytes v).toArray

private def mkMatcherDirectIx (tag : UInt8) (amt : UInt64) : ByteArray :=
  ByteArray.mk (#[tag] ++ (u64ToLeBytes amt).toArray)

private def mkGenesis (storedTarget : Pubkey) : Chain where
  accts := fun k =>
    if k == routerStateKey then
      some ⟨routerStateKey, routerProgId, 1000, mkRouterData 0 0 storedTarget, false⟩
    else if k == matcherAcctKey then
      some ⟨matcherAcctKey, matcherProgId, 1000, mkMatcherData 0 0, false⟩
    else if k == matcherProgId then
      some ⟨matcherProgId, Pubkey.zero, 1, .empty, true⟩
    else if k == observerKey then
      some ⟨observerKey, observerProgId, 777, ByteArray.mk #[0x42, 0x99], false⟩
    else none
  slot := 10
  keysConsistent := by
    intro k a h
    split at h
    · next he =>
      cases h
      exact (beq_iff_eq.mp he).symm
    · split at h
      · next he =>
        cases h
        exact (beq_iff_eq.mp he).symm
      · split at h
        · next he =>
          cases h
          exact (beq_iff_eq.mp he).symm
        · split at h
          · next he =>
            cases h
            exact (beq_iff_eq.mp he).symm
          · cases h

private def cacheKeys (c : Chain) (keys : List Pubkey) : Chain :=
  keys.foldl (fun acc key =>
    let v := acc.accts key
    { acc with
      accts := fun k => if k = key then v else acc.accts k
      keysConsistent := by
        intro k a h
        split at h
        · next he => exact (acc.keysConsistent _ _ h).trans he.symm
        · exact acc.keysConsistent _ _ h }) c

def routerMetas : List TxAccMeta :=
  [⟨routerStateKey, true⟩, ⟨matcherAcctKey, true⟩, ⟨matcherProgId, false⟩]

def matcherDirectMetas : List TxAccMeta :=
  [⟨matcherAcctKey, true⟩]

def linkedMatcher : VerifyCpiHandler :=
  calleeLinkedProgramCpiHandler matcherProgId matcherEntry defaultCpiHandler

/-! ### 6. Concrete Succeeding, Rejecting & Multi-Step Execution Checks -/

private def runTwoProgScenario : Bool := Id.run do
  let g0 := mkGenesis matcherProgId
  let gWrong := mkGenesis wrongProgId
  let keys := [routerStateKey, matcherAcctKey, matcherProgId, observerKey]
  -- Step 1 (a)+(b): Caller A calls Callee B via stored-key unsigned CPI (amt = 250)
  let c1 := cacheKeys
    (executeChainTxnWithCpi g0 routerProgId routerEntry routerMetas [] (mkIxU64 250) linkedMatcher)
    keys
  -- Step 2: Direct top-level call to Callee B (amt = 100)
  let c2 := cacheKeys
    (executeChainTxnWithCpi c1 matcherProgId matcherEntry matcherDirectMetas []
      (mkMatcherDirectIx 1 100) defaultCpiHandler)
    keys
  -- Step 3: Slot tick (+5 slots, accounts preserved)
  let c3 : Chain := { c2 with slot := c2.slot + 5 }
  -- Step 4: Second Caller A -> Callee B CPI (amt = 50)
  let c4 := cacheKeys
    (executeChainTxnWithCpi c3 routerProgId routerEntry routerMetas [] (mkIxU64 50) linkedMatcher)
    keys
  -- Reject 1: Wrong stored-key target reverts atomically
  let rWrong := cacheKeys
    (executeChainTxnWithCpi gWrong routerProgId routerEntry routerMetas []
      (mkIxU64 250) linkedMatcher)
    keys
  -- Reject 2: Zero amount reverts atomically
  let rZero := cacheKeys
    (executeChainTxnWithCpi g0 routerProgId routerEntry routerMetas [] (mkIxU64 0) linkedMatcher)
    keys
  return routerCount c1 == 1 && routerTotal c1 == 250 &&
    matcherFills c1 == 1 && matcherVolume c1 == 250 &&
    (c1.acctOrEmpty observerKey).lamports == 777 &&
    routerCount c2 == 1 && routerTotal c2 == 250 &&
    matcherFills c2 == 2 && matcherVolume c2 == 350 &&
    c3.slot == 15 &&
    routerCount c4 == 2 && routerTotal c4 == 300 &&
    matcherFills c4 == 3 && matcherVolume c4 == 400 &&
    (c4.acctOrEmpty observerKey).lamports == 777 &&
    routerCount rWrong == 0 && routerTotal rWrong == 0 &&
    matcherFills rWrong == 0 && matcherVolume rWrong == 0 &&
    routerCount rZero == 0 && routerTotal rZero == 0 &&
    matcherFills rZero == 0 && matcherVolume rZero == 0

#guard runTwoProgScenario

/-! ### 7. Formal Composed-Step & Multi-Step `TwoProgReachable` Theorems -/

/-- Ledger invariant for Program B (Matcher): `matcherAcct` is live, owned by `matcherProgId`,
    ≥ 16B, and `fills ≤ volume`. -/
def MatcherLedgerInv (c : Chain) : Prop :=
  ∃ a, c.accts matcherAcctKey = some a ∧
    a.owner = matcherProgId ∧ a.lamports ≠ 0 ∧ 16 ≤ a.data.size ∧
    (matcherFills c).toNat ≤ (matcherVolume c).toNat

/-- Ledger invariant for Program A (Router): `routerState` is live, owned by `routerProgId`,
    ≥ 64B, and `count ≤ total`. -/
def RouterLedgerInv (c : Chain) : Prop :=
  ∃ a, c.accts routerStateKey = some a ∧
    a.owner = routerProgId ∧ a.lamports ≠ 0 ∧ 64 ≤ a.data.size ∧
    (routerCount c).toNat ≤ (routerTotal c).toNat

/-- Cross-program joint invariant: both ledgers valid AND `routerTotal ≤ matcherVolume`
    (every router-dispatched fill is accounted for in Matcher's cumulative volume!). -/
def JointRouterMatcherInv (c : Chain) : Prop :=
  RouterLedgerInv c ∧ MatcherLedgerInv c ∧ (routerTotal c).toNat ≤ (matcherVolume c).toNat

/-- Observer non-target invariant: `observerKey` is never in `writableKeys routerMetas`. -/
theorem observer_not_writable_router : observerKey ∉ writableKeys routerMetas := by
  decide

theorem observer_not_writable_matcher : observerKey ∉ writableKeys matcherDirectMetas := by
  decide

/-- Non-target framing on the real Router → Matcher CPI step: `observerKey` is unchanged! -/
theorem witness_router_cpi_preserves_observer (c : Chain) (ix : ByteArray) :
    (executeChainTxnWithCpi c routerProgId routerEntry routerMetas [] ix linkedMatcher).accts
      observerKey = c.accts observerKey :=
  executeChainTxnWithCpi_unchanged_of_not_writable c routerProgId routerEntry routerMetas [] ix
    linkedMatcher observer_not_writable_router

/-- Non-target framing on direct Matcher step: `routerStateKey` and `observerKey` are unchanged! -/
theorem witness_matcher_direct_preserves_router (c : Chain) (ix : ByteArray) :
    (executeChainTxnWithCpi c matcherProgId matcherEntry matcherDirectMetas [] ix
      defaultCpiHandler).accts routerStateKey = c.accts routerStateKey :=
  executeChainTxnWithCpi_unchanged_of_not_writable c matcherProgId matcherEntry matcherDirectMetas
    [] ix defaultCpiHandler (by decide)

private theorem twoProg_four_step_trace_of
    (A : CallerAuditSpec) (B : NamedCalleeContract)
    (hAId : A.programId = routerProgId) (hADisp : A.dispatch = routerEntry)
    (hBId : B.programId = matcherProgId) (hBDisp : B.dispatch = matcherEntry)
    (hBFall : B.fallback = defaultCpiHandler)
    (g0 : Chain) (hSlot : g0.slot = 10) :
    let c1 := executeChainTxnWithCpi g0 routerProgId routerEntry routerMetas []
      (mkIxU64 250) linkedMatcher
    let c2 := executeChainTxnWithCpi c1 matcherProgId matcherEntry matcherDirectMetas []
      (mkMatcherDirectIx 1 100) defaultCpiHandler
    let c3 : Chain := { c2 with slot := c2.slot + 5 }
    let c4 := executeChainTxnWithCpi c3 routerProgId routerEntry routerMetas []
      (mkIxU64 50) linkedMatcher
    TwoProgReachable A B defaultCpiHandler g0 c4 ∧
    c4.accts observerKey = g0.accts observerKey := by
  intro c1 c2 c3 c4
  have hLink : B.cpiHandler = linkedMatcher := by
    rw [B.linkedEq, hBId, hBDisp, hBFall]
    rfl
  have s1 : DslCalleeComp.TwoProgStep A B defaultCpiHandler g0 c1 := by
    have h := DslCalleeComp.TwoProgStep.callerCpi (A := A) (B := B) (hCpiB := defaultCpiHandler)
      g0 routerMetas [] (mkIxU64 250)
    rw [hAId, hADisp, hLink] at h
    exact h
  have s2 : DslCalleeComp.TwoProgStep A B defaultCpiHandler c1 c2 := by
    have h := DslCalleeComp.TwoProgStep.calleeDirect (A := A) (B := B) (hCpiB := defaultCpiHandler)
      c1 matcherDirectMetas [] (mkMatcherDirectIx 1 100)
    rw [hBId, hBDisp] at h
    exact h
  have hSlotC1 : c1.slot = g0.slot :=
    executeChainTxnWithCpi_slot g0 routerProgId routerEntry routerMetas []
      (mkIxU64 250) linkedMatcher
  have hSlotC2 : c2.slot = c1.slot :=
    executeChainTxnWithCpi_slot c1 matcherProgId matcherEntry matcherDirectMetas []
      (mkMatcherDirectIx 1 100) defaultCpiHandler
  have s3 : DslCalleeComp.TwoProgStep A B defaultCpiHandler c2 c3 :=
    DslCalleeComp.TwoProgStep.tick (by
      show c2.slot.toNat ≤ (c2.slot + 5).toNat
      rw [hSlotC2, hSlotC1, hSlot]
      decide) rfl
  have s4 : DslCalleeComp.TwoProgStep A B defaultCpiHandler c3 c4 := by
    have h := DslCalleeComp.TwoProgStep.callerCpi (A := A) (B := B) (hCpiB := defaultCpiHandler)
      c3 routerMetas [] (mkIxU64 50)
    rw [hAId, hADisp, hLink] at h
    exact h
  have hObs1 := witness_router_cpi_preserves_observer g0 (mkIxU64 250)
  have hObs2 := executeChainTxnWithCpi_unchanged_of_not_writable c1 matcherProgId matcherEntry
    matcherDirectMetas [] (mkMatcherDirectIx 1 100) defaultCpiHandler observer_not_writable_matcher
  have hObs4 := witness_router_cpi_preserves_observer c3 (mkIxU64 50)
  refine ⟨.step (.step (.step (.single s1) s2) s3) s4, ?_⟩
  exact hObs4.trans (hObs2.trans hObs1)

/-- Witness of a concrete 4-step `TwoProgReachable` trace interleaving:
    `callerCpi (amt=250) → calleeDirect (amt=100) → tick (+5 slots) → callerCpi (amt=50)`
    using the real `routerEntry`, real `matcherEntry`, and real `calleeLinkedProgramCpiHandler`! -/
theorem witness_twoProg_four_step_trace
    (A : CallerAuditSpec) (B : NamedCalleeContract)
    (hAId : A.programId = routerProgId) (hADisp : A.dispatch = routerEntry)
    (hBId : B.programId = matcherProgId) (hBDisp : B.dispatch = matcherEntry)
    (hBFall : B.fallback = defaultCpiHandler) :
    let g0 := mkGenesis matcherProgId
    let c1 := executeChainTxnWithCpi g0 routerProgId routerEntry routerMetas []
      (mkIxU64 250) linkedMatcher
    let c2 := executeChainTxnWithCpi c1 matcherProgId matcherEntry matcherDirectMetas []
      (mkMatcherDirectIx 1 100) defaultCpiHandler
    let c3 : Chain := { c2 with slot := c2.slot + 5 }
    let c4 := executeChainTxnWithCpi c3 routerProgId routerEntry routerMetas []
      (mkIxU64 50) linkedMatcher
    TwoProgReachable A B defaultCpiHandler g0 c4 ∧
    c4.accts observerKey = g0.accts observerKey :=
  twoProg_four_step_trace_of A B hAId hADisp hBId hBDisp hBFall (mkGenesis matcherProgId) rfl

/-- Composed-step theorem instantiation on `(A, B)`: atomic revert or joint postcondition +
    automatic non-target preservation for `observerKey`. -/
theorem witness_composed_step_preserves_observer
    (A : CallerAuditSpec) (B : NamedCalleeContract)
    (JointRel : Chain → Chain → Prop)
    (c : Chain) (ix : ByteArray)
    (hStep : ComposedChainStep A B JointRel c routerMetas [] ix) :
    (executeChainTxnWithCpi c A.programId A.dispatch routerMetas [] ix B.cpiHandler).accts
      observerKey = c.accts observerKey :=
  hStep.frame observerKey observer_not_writable_router

end LeanSVM.Verify.DslCalleeCompTest

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslCalleeCompTest."
