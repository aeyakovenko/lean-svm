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
- **Program B (Matcher)**: Op-23-style matcher/ledger program linked via
  `calleeLinkedProgramCpiHandler` with registered `.committed` writeback.
- **Witnesses**:
  (a) Succeeding & strengthened rejecting witnesses (explicit `.err` outcomes + full `Chain`
      rollback equality!) for stored-key target + unsigned CPI + declarative ix data,
  (b) Registered `.committed` vs `.direct` writeback contrast demonstrating callee-mediated
      nested account writes reaching the final `Chain` under `executeChainTxnWithLinkedCpi`,
  (c) Concrete instantiation of `compose_verifiedCpi_callee_step` on `routerHandler` +
      `routerCpiSpec` with stored-key disjoint-write preservation (`TargetKey.field_read_preserved_of_disj`)
      and `.committed` writeback mode (`cpiModeOf uPost (call.inv uPost) = .committed`),
  (d) Strict 0-heap sBPF v3 certification (`compileEntrypointCertifiedStrict`, `heap=0B`,
      `lowerValid=true`) on BOTH `routerEntry` and `matcherEntry`!
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslCalleeCompTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslArith LeanSVM.Verify.DslCpiBind LeanSVM.Verify.DslBoundCpiExt
open LeanSVM.Verify.DslFootprintFrame LeanSVM.Verify.DslCalleeComp

/-! ### 1. Concrete Program IDs, Account Keys, and Ledger Readers -/

def routerProgId   : Pubkey := ⟨0xA1, 0xA2, 0xA3, 0xA4⟩
def matcherProgId  : Pubkey := ⟨0xB1, 0xB2, 0xB3, 0xB4⟩
def wrongProgId    : Pubkey := ⟨0xEE, 0xEE, 0xEE, 0xEE⟩
def observerProgId : Pubkey := ⟨0xCC, 0xCC, 0xCC, 0xCC⟩
def escrowProgId   : Pubkey := ⟨0xDD, 0xDD, 0xDD, 0xDD⟩

def routerStateKey : Pubkey := ⟨0x101, 0, 0, 0⟩
def matcherAcctKey : Pubkey := ⟨0x202, 0, 0, 0⟩
def observerKey    : Pubkey := ⟨0x303, 0, 0, 0⟩
def escrowAcctKey  : Pubkey := ⟨0x404, 0, 0, 0⟩

def readAcctU64 (c : Chain) (k : Pubkey) (off : Nat) : UInt64 :=
  byteArrayReadU64 (c.acctOrEmpty k).data off

def routerCount   (c : Chain) : UInt64 := readAcctU64 c routerStateKey 0
def routerTotal   (c : Chain) : UInt64 := readAcctU64 c routerStateKey 8
def matcherFills  (c : Chain) : UInt64 := readAcctU64 c matcherAcctKey 0
def matcherVolume (c : Chain) : UInt64 := readAcctU64 c matcherAcctKey 8
def escrowBal     (c : Chain) : UInt64 := readAcctU64 c escrowAcctKey 0

/-! ### 2. Program B: Matcher Callee (`matcherEntry`) -/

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

def mkRouterData (cnt tot : UInt64) (storedTarget : Pubkey) : ByteArray :=
  ByteArray.mk ((u64ToLeBytes cnt).toArray ++ (u64ToLeBytes tot).toArray ++
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] ++ (pubkeyToBytes storedTarget).toArray)

def mkMatcherData (fills vol : UInt64) : ByteArray :=
  ByteArray.mk ((u64ToLeBytes fills).toArray ++ (u64ToLeBytes vol).toArray)

def mkIxU64 (v : UInt64) : ByteArray :=
  ByteArray.mk (u64ToLeBytes v).toArray

def mkMatcherDirectIx (tag : UInt8) (amt : UInt64) : ByteArray :=
  ByteArray.mk (#[tag] ++ (u64ToLeBytes amt).toArray)

def mkGenesis (storedTarget : Pubkey) : Chain where
  accts := fun k =>
    if k == routerStateKey then
      some ⟨routerStateKey, routerProgId, 1000, mkRouterData 0 0 storedTarget, false⟩
    else if k == matcherAcctKey then
      some ⟨matcherAcctKey, matcherProgId, 1000, mkMatcherData 0 0, false⟩
    else if k == matcherProgId then
      some ⟨matcherProgId, Pubkey.zero, 1, .empty, true⟩
    else if k == observerKey then
      some ⟨observerKey, observerProgId, 777, ByteArray.mk #[0x42, 0x99], false⟩
    else if k == escrowAcctKey then
      some ⟨escrowAcctKey, escrowProgId, 500, mkMatcherData 10 0, false⟩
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
          · split at h
            · next he =>
              cases h
              exact (beq_iff_eq.mp he).symm
            · cases h

def cacheKeys (c : Chain) (keys : List Pubkey) : Chain :=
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

def matcherLinkedProgs : List (List UInt8) := [pubkeyToBytes matcherProgId]

/-! ### 6. Concrete Succeeding, Rejecting & Registered `.committed` Writeback Checks -/

/-- Program C (Escrow/SPL target program): parses 1 writable account owned by `escrowProgId`
    (≥ 16B) and 8-byte ix `amt`, checks `amt > 0` and no overflow, and adds `amt` to balance
    at offset 0. -/
def escrowEntry (input : Ptr) : SolanaM Unit := do
  let (acc, ix, pid) ← Input.parse1 input
  requireWritable acc
  let ownOk ← pubkeyEq (AccountView.ownerPtr acc) pid
  SolanaM.require ownOk Err.illegalOwner
  let len ← AccountView.dataLen acc
  SolanaM.require (16 ≤ len) Err.invalidAccountData
  SolanaM.require (ix.len == 8) Err.invalidInstructionData
  let amt ← loadU64 ix.ptr 0
  SolanaM.require (0 < amt) Err.invalidInstructionData
  let d := AccountView.dataPtr acc
  let bal ← loadU64 d 0
  let newBal := bal + amt
  SolanaM.require (bal < newBal) Err.arithmeticOverflow
  storeU64 d 0 newBal

/-- Program B-nested (Matcher-with-Escrow): parses 1 writable forwarded account (`escrowAcct`,
    owned by `escrowProgId`) and 9-byte ix `[1, amt_le8]`, validates `tag == 1` and `amt > 0`,
    and genuinely invokes `sysInvokeSignedC` targeting `acc.ownerPtr` (`escrowProgId`) with
    8-byte payload `[amt_le8]`. -/
def matcherWithEscrowEntry (input : Ptr) : SolanaM Unit := do
  let (acc, ix, _) ← Input.parse1 input
  requireWritable acc
  let len ← AccountView.dataLen acc
  SolanaM.require (16 ≤ len) Err.invalidAccountData
  SolanaM.require (ix.len == 9) Err.invalidInstructionData
  let tag ← loadU8 ix.ptr 0
  SolanaM.require (tag == 1) Err.invalidInstructionData
  let amt ← loadU64 ix.ptr 1
  SolanaM.require (0 < amt) Err.invalidInstructionData
  let buf ← stackAlloc 128
  let metasPtr := buf + 40
  let infosPtr := buf + 56
  CPI.writeMeta metasPtr acc 1 0
  CPI.writeAccountInfo infosPtr acc
  CPI.writeInstruction buf (AccountView.ownerPtr acc) metasPtr 1 (ix.ptr + 1) 8
  let rc ← sysInvokeSignedC buf infosPtr 1 0 0
  SolanaM.require (rc == 0) rc

/-- Snapshot `[base, base + n)` from `src` into an `Array UInt8` ONCE (cannot be eta-expanded). -/
private def readSlice (src : UInt64 → UInt8) (base : UInt64) (n : Nat) : Array UInt8 :=
  Array.ofFn fun i : Fin n => src (base + UInt64.ofNat i.val)

/-- Snapshot the writable `info.dataPtr` slices from `src` into a plain list of `(base, Array UInt8)`
    (cannot be eta-expanded by the Lean 4 compiler). -/
private def snapshotCpiInfos (src : UInt64 → UInt8) (infos : List CpiAccountInfo) :
    List (UInt64 × Array UInt8) :=
  infos.map fun info => (info.dataPtr, readSlice src info.dataPtr info.dataLen.toNat)

/-- Apply pre-snapshotted slices onto `dst` in O(infos.length) per read. -/
private def applySnapshots (dst : UInt64 → UInt8) (snaps : List (UInt64 × Array UInt8))
    (a : UInt64) : UInt8 :=
  match snaps with
  | [] => dst a
  | (base, arr) :: rest =>
    if base.toNat ≤ a.toNat ∧ a.toNat < base.toNat + arr.size then
      arr[a.toNat - base.toNat]!
    else applySnapshots dst rest a

/-- Execute a linked callee program via `marshalCpiCalleeStateWith` + `calleeEntryOfProgram` +
    `cpiDirectDiffValid` + `commitCpiCalleeWritable`, snapshotting the marshaled input slices
    and committed writable slices once so 2-level nested CPI runs fast during `#guard`. -/
private def runLinkedCalleeFast (progId : Pubkey) (entry : Ptr → SolanaM Unit)
    (innerCpi : VerifyCpiHandler) (innerLinked : List (List UInt8))
    (fallback : VerifyCpiHandler) : VerifyCpiHandler := fun mem inv =>
  if isProgInvBool progId mem inv then
    if !cpiMetasResolveOk mem inv then (1, mem)
    else
      match marshalCpiCalleeStateWith progId mem inv innerCpi innerLinked with
      | none => (1, mem)
      | some cs =>
        let specs := cpiCalleeAccSpecs mem inv
        let totalAccs := totalAccsBytes specs
        let arr1 := readSlice cs.mem ACC_MEM_LO (8 + 88 + 16)
        let base2 := ACC_MEM_LO + UInt64.ofNat (8 + totalAccs)
        let arr2 := readSlice cs.mem base2 (8 + inv.dataLen.toNat + 32)
        let m2 := applySnapshots (fun _ => 0) [(ACC_MEM_LO, arr1), (base2, arr2)]
        let cs0 := { cs with
          mem := m2
          cpiBaselineMem := some m2
          cpiBaselineSlots := cpiBaselineSlotsOf specs }
        match calleeEntryOfProgram entry cs0 with
        | .ok rc cs' =>
          if rc == 0 && cpiDirectDiffValid (cs'.cpiBaselineMem.getD cs0.mem) cs'.mem
              (pubkeyToBytes progId) cs0.cpiBaselineSlots then
            let committed := commitCpiCalleeWritable mem inv cs'
            let snaps := snapshotCpiInfos committed inv.infos
            (0, applySnapshots mem snaps)
          else (1, mem)
        | .err _ _ => (1, mem)
  else fallback mem inv

/-- Inner linked CPI handler for Program C (`escrowEntry`). -/
def linkedEscrow : VerifyCpiHandler :=
  runLinkedCalleeFast escrowProgId escrowEntry defaultCpiHandler [] defaultCpiHandler

/-- Real 2-level linked CPI dispatch (`router -> linked matcherWithEscrow -> linked escrowEntry`):
    marshals `matcherWithEscrowEntry` with `innerCpi := linkedEscrow` and
    `linkedProgs := [pubkeyToBytes escrowProgId]`, executes `matcherWithEscrowEntry`, checks
    `cpiDirectDiffValid`, and commits writable accounts back. Under registered `.committed`
    writeback (`linkedProgs = [pubkeyToBytes matcherProgId]`) the nested escrow write reaches the
    final `Chain` (`10 + 10 = 20`), whereas under `.direct` writeback (`linkedProgs = []`) it is
    blocked (`10`). -/
def linkedMatcherNested : VerifyCpiHandler :=
  runLinkedCalleeFast matcherProgId matcherWithEscrowEntry linkedEscrow
    [pubkeyToBytes escrowProgId] defaultCpiHandler

private def nestedMetas : List TxAccMeta :=
  [⟨routerStateKey, true⟩, ⟨escrowAcctKey, true⟩, ⟨matcherProgId, false⟩]

private def runTwoProgAndCommittedScenario : Bool := Id.run do
  let g0 := mkGenesis matcherProgId
  let gWrong := mkGenesis wrongProgId
  let keys := [routerStateKey, matcherAcctKey, matcherProgId, observerKey, escrowAcctKey]
  -- Step 1: Caller A -> Callee B via registered .committed linked CPI (amt = 250)
  let c1 := cacheKeys
    (executeChainTxnWithLinkedCpi g0 routerProgId routerEntry routerMetas [] (mkIxU64 250)
      linkedMatcher matcherLinkedProgs) keys
  -- Step 2: Direct top-level call to Callee B (amt = 100)
  let c2 := cacheKeys
    (executeChainTxnWithCpi c1 matcherProgId matcherEntry matcherDirectMetas []
      (mkMatcherDirectIx 1 100) defaultCpiHandler) keys
  -- Step 3: Slot tick (+5 slots)
  let c3 : Chain := { c2 with slot := c2.slot + 5 }
  -- Step 4: Second Caller A -> Callee B CPI (amt = 50)
  let linkedMatcherFast :=
    runLinkedCalleeFast matcherProgId matcherEntry defaultCpiHandler [] defaultCpiHandler
  let c4 := cacheKeys
    (executeChainTxnWithLinkedCpi c3 routerProgId routerEntry routerMetas [] (mkIxU64 50)
      linkedMatcherFast matcherLinkedProgs) keys
  -- P1-2: real 2-level dispatch (router -> linked matcherWithEscrow -> linked escrowEntry)
  let cCommitted := cacheKeys
    (executeChainTxnWithLinkedCpi g0 routerProgId routerEntry nestedMetas [] (mkIxU64 10)
      linkedMatcherNested matcherLinkedProgs) keys
  let cDirect := cacheKeys
    (executeChainTxnWithLinkedCpi g0 routerProgId routerEntry nestedMetas [] (mkIxU64 10)
      linkedMatcherNested []) keys
  -- P2-1: Explicit error code checks on rejecting transactions
  let sWrong := serializeTxWithLinkedCpi gWrong routerMetas [] (mkIxU64 250) routerProgId
    linkedMatcher matcherLinkedProgs
  let errWrong := match routerEntry ACC_MEM_LO sWrong with
    | .err code _ => code == Err.incorrectProgramId
    | .ok _ _ => false
  let sZero := serializeTxWithLinkedCpi g0 routerMetas [] (mkIxU64 0) routerProgId
    linkedMatcher matcherLinkedProgs
  let errZero := match routerEntry ACC_MEM_LO sZero with
    | .err code _ => code == Err.invalidInstructionData
    | .ok _ _ => false
  return routerCount c1 == 1 && routerTotal c1 == 250 &&
    matcherFills c1 == 1 && matcherVolume c1 == 250 &&
    (c1.acctOrEmpty observerKey).lamports == 777 &&
    routerCount c2 == 1 && routerTotal c2 == 250 &&
    matcherFills c2 == 2 && matcherVolume c2 == 350 &&
    c3.slot == 15 &&
    routerCount c4 == 2 && routerTotal c4 == 300 &&
    matcherFills c4 == 3 && matcherVolume c4 == 400 &&
    (c4.acctOrEmpty observerKey).lamports == 777 &&
    escrowBal cCommitted == 20 && escrowBal cDirect == 10 &&
    errWrong && errZero

#guard runTwoProgAndCommittedScenario

/-! ### 7. P1-1 Concrete Instantiation of `compose_verifiedCpi_callee_step` on `routerHandler` -/

/-- Stored-key preservation for `routerHandler`: its `fields₁` writes ONLY offsets `0` and `8`
    of slot 0 (`routerState`), and `fields₂ = []`, so the stored target pubkey at offset `32`
    of slot 0 (`routerMatcherTarget = TargetKey.field 0 32`) is preserved identically for EVERY
    successful `routerHandler.eval`! -/
theorem routerHandler_preserves_storedTarget
    {x : Query.Inputs RSlot} {p : Query.Cursor RSlot} {w : SvmState} {slot : UInt64}
    {a : UInt64 × UInt64 × UInt64} {b : UInt64 × UInt64} {fs₁ fs₂ : Contract.Words}
    (hEv : routerHandler.eval x slot = .ok (a, b, fs₁, fs₂))
    (hDataNW : (AccountView.dataPtr (p.slot 0)).toNat + 64 < 2 ^ 64) :
    let mid := Contract.writeWords (AccountView.dataPtr (p.slot routerHandler.second))
      (Contract.writeWords (AccountView.dataPtr (p.slot routerHandler.first)) w fs₁) fs₂
    routerCpiSpec.target.read mid p = routerCpiSpec.target.read w p := by
  have hFs : fs₁ = [(0, b.1), (8, b.2)] ∧ fs₂ = [] := by
    unfold VerifiedCpiHandler2.eval VerifiedCpiHandler2.toCpiUpdate2 Query.CpiUpdate2.eval at hEv
    dsimp only [routerHandler] at hEv
    split at hEv
    · simp only [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hEv
      cases hEv
    · simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at hEv
      split at hEv
      · cases hEv
      · split at hEv
        · cases hEv
        · cases hEv
          exact ⟨rfl, rfl⟩
  rcases hFs with ⟨rfl, rfl⟩
  dsimp only [routerCpiSpec, BoundCpiSpecExt.unsigned, routerMatcherTarget, CpiTarget.storedKey,
    routerHandler, Contract.writeWords]
  have hOff32 : (AccountView.dataPtr (p.slot 0) + 32).toNat =
      (AccountView.dataPtr (p.slot 0)).toNat + 32 :=
    add_ofNat_toNat_ext (a := AccountView.dataPtr (p.slot 0)) (k := 32) (by omega)
  have hOff8 : (AccountView.dataPtr (p.slot 0) + 8).toNat =
      (AccountView.dataPtr (p.slot 0)).toNat + 8 :=
    add_ofNat_toNat_ext (a := AccountView.dataPtr (p.slot 0)) (k := 8) (by omega)
  exact TargetKey.field_read_preserved_of_disj (i := (0 : RSlot)) (off := 32)
    (AccountView.dataPtr (p.slot 0)) p w [(0, b.1), (8, b.2)] (by omega) fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · simp only [u64_add_0]
        exact ⟨by omega, Or.inr (by omega)⟩
      · dsimp only
        exact ⟨by omega, Or.inr (by omega)⟩

/-- Concrete instantiation of `compose_verifiedCpi_callee_step` on `routerHandler` + `routerCpiSpec`
    with runtime stored-key target `CpiTarget.storedKey 0 32`, registered `.committed` writeback,
    and ANY `NamedCalleeContract B` whose `B.programId` matches the stored target key! -/
theorem routerHandler_compose_callee_step
    (B : NamedCalleeContract)
    (hBound : routerHandler.toCpiUpdate2.Bounded)
    {x : Query.Inputs RSlot} {p : Query.Cursor RSlot} {s w t : SvmState}
    {clock : SolanaM UInt64} {slot : UInt64}
    (packet : p.ix.len.toNat = x.ix.size)
    (reads : (8 : UInt64).toNat ≤ x.ix.size → Query.Decodes (8 : UInt64).toNat x p s)
    (time : clock s = .ok slot w)
    (hClockCpi : w.cpiHandler = B.cpiHandler)
    (hStoredEq : routerMatcherTarget.read w p = B.programId)
    (hDataNW : (AccountView.dataPtr (p.slot 0)).toNat + 64 < 2 ^ 64)
    (hRoom : STACK_MEM_LO.toNat + 16 + 0 + 128 ≤ w.stackSp.toNat ∧
      w.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSlot1 : ACC_MEM_LO.toNat ≤ (p.slot 1).toNat ∧ (p.slot 1).toNat + 88 ≤ 2 ^ 64)
    (hProgAbove : w.stackSp.toNat ≤ (p.slot 2).keyPtr.toNat)
    (hProgNW : (p.slot 2).keyPtr.toNat + 32 ≤ 2 ^ 64)
    (hReg : pubkeyToBytes B.programId ∈ w.linkedCalleeProgs)
    (hRun : routerHandler.run clock p s = .ok () t) :
    ∃ a b fs₁ fs₂ groups count sPre uPost cs cs',
      let mid := Contract.writeWords (AccountView.dataPtr (p.slot 1))
        (Contract.writeWords (AccountView.dataPtr (p.slot 0)) w fs₁) fs₂
      let ixBuf := mid.stackSp - 16
      let call := callArgs (ixBuf - 0 - 128)
        (toMetaEntries p routerCpiEntries.list)
        (toAccountViews p routerCpiEntries.list) groups count
      routerHandler.eval x slot = .ok (a, b, fs₁, fs₂) ∧
      BoundCpiTrace B.programId (p.slot 2) ⟨ixBuf, UInt64.ofNat 9⟩
        (toMetaEntries p routerCpiEntries.list)
        (toAccountViews p routerCpiEntries.list) groups count sPre uPost t call ∧
      memReadBytes uPost.mem (call.inv uPost).dataPtr 9 = (matchFillIx a.1).toBytes ∧
      t.cpiTrace = w.cpiTrace ++ [call.inv uPost] ∧
      B.dispatch ACC_MEM_LO cs = .ok () cs' ∧
      cpiModeOf uPost (call.inv uPost) = .committed := by
  obtain ⟨a, b, fs₁, fs₂, groups, count, sPre, uPost, cs, cs',
      hEv, hTrace, hData, hTr, _, _, hDisp, _, hMode⟩ :=
    compose_verifiedCpi_callee_step routerHandler routerCpiSpec B rfl hBound packet reads time
      hClockCpi
      (fun a b fs₁ fs₂ hEv => (routerHandler_preserves_storedTarget hEv hDataNW).trans hStoredEq)
      (by decide)
      (fun _ _ => by
        change 9 ≤ 16
        decide)
      (by decide)
      (fun _ _ => by
        change 40 + 72 * 1 ≤ 128
        decide)
      (fun _ _ => hRoom)
      (fun _ _ e he => by
        simp only [routerCpiSpec, BoundCpiSpecExt.unsigned, routerCpiEntries,
          BoundEntries.cons, BoundEntries.nil, List.mem_singleton] at he
        subst he
        exact hSlot1)
      hProgAbove hProgNW hRun
  exact ⟨a, b, fs₁, fs₂, groups, count, sPre, uPost, cs, cs',
    hEv, hTrace, hData, hTr, hDisp, hMode hReg⟩

/-! ### 8. P2-1 Closed Rejection + Full Chain-Rollback Witnesses (Zero Assumed Hypotheses!) -/

theorem routerEntry_eq :
    routerEntry = routerHandler.entry getClockSlot Err.invalidAccountData :=
  funext fun _ => LeanSVM.Verify.DslEvent.verifiedBody_eq _ _

theorem routerHandler_bounded : routerHandler.toCpiUpdate2.Bounded :=
  routerHandler.bounded
    (fun p hp => by
      simp only [routerHandler, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      all_goals decide)
    (fun x _ hSat _ => by
      have h0 : routerStateSpec.Sat x 0 := hSat (0, routerStateSpec) (by simp [routerHandler])
      exact ⟨trivial, fun _ _ => ⟨h0.fits (by decide) (by decide), fun _ _ =>
        ⟨h0.fits (by decide) (by decide), fun _ _ => trivial⟩⟩⟩)

private theorem mkGenesis_acct0 (pk : Pubkey) :
    (mkGenesis pk).acctOrEmpty routerStateKey =
      ⟨routerStateKey, routerProgId, 1000, mkRouterData 0 0 pk, false⟩ := rfl

private theorem mkGenesis_size0 (pk : Pubkey) :
    ((mkGenesis pk).acctOrEmpty routerStateKey).data.size = 64 := by
  rw [mkGenesis_acct0]
  simp only [mkRouterData, ByteArray.size, Array.size_append, List.size_toArray, u64ToLeBytes,
    pubkeyToBytes, List.length_cons, List.length_nil]
  rfl

private theorem mkGenesis_size1 (pk : Pubkey) :
    ((mkGenesis pk).acctOrEmpty matcherAcctKey).data.size = 16 := by
  unfold mkGenesis Chain.acctOrEmpty
  have hNe : (matcherAcctKey == routerStateKey) = false := by decide
  simp only [hNe, Bool.false_eq_true, ↓reduceIte, BEq.rfl, mkMatcherData, ByteArray.size,
    Array.size_append, List.size_toArray, u64ToLeBytes, List.length_cons, List.length_nil]

private theorem mkGenesis_size2 (pk : Pubkey) :
    ((mkGenesis pk).acctOrEmpty matcherProgId).data.size = 0 := by
  unfold mkGenesis Chain.acctOrEmpty
  have h1 : (matcherProgId == routerStateKey) = false := by decide
  have h2 : (matcherProgId == matcherAcctKey) = false := by decide
  simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, BEq.rfl]
  rfl

private theorem routerGenesis_prefix (storedTarget : Pubkey) (amt : UInt64) :
    StrictInput.Prefix 3 (mkGenesis storedTarget) routerMetas [] (mkIxU64 amt) routerProgId := by
  refine ⟨⟨by decide, ?_, ?_⟩, by decide⟩
  · intro m hm
    simp only [routerMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · rw [mkGenesis_size0]
      decide
    · rw [mkGenesis_size1]
      decide
    · rw [mkGenesis_size2]
      decide
  · have hIx : (mkIxU64 amt).size = 8 := by
      simp only [mkIxU64, ByteArray.size, List.size_toArray, u64ToLeBytes, List.length_cons,
        List.length_nil]
    have hNe01 : (routerStateKey == matcherAcctKey) = false := by decide
    have hNe02 : (routerStateKey == matcherProgId) = false := by decide
    have hNe12 : (matcherAcctKey == matcherProgId) = false := by decide
    have hTot : totalAccsBytes (txAccSpecs (mkGenesis storedTarget) routerMetas []) = 31088 := by
      unfold totalAccsBytes txAccSpecs routerMetas
      simp only [txAccSpecsAux, findKeyIdx, List.reverse_nil, List.reverse_cons, List.nil_append,
        List.cons_append, hNe01, hNe02, hNe12, Bool.false_eq_true, ↓reduceIte, Option.map_none,
        List.length_cons, List.length_nil, accOffsetNat, SerializedAccSpec.stride, mkGenesis_size0,
        mkGenesis_size1, mkGenesis_size2]
      decide
    rw [hTot, hIx]
    decide

private theorem serializeTxWithLinkedCpi_mem_eq (c : Chain) (ms : List TxAccMeta)
    (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey)
    (hCpi : VerifyCpiHandler) (lp : List (List UInt8)) :
    (serializeTxWithLinkedCpi c ms sg ix pid hCpi lp).mem =
      (serializeTxWithCpi c ms sg ix pid defaultCpiHandler).mem := rfl

private theorem solana_bind_ok {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {a : α} {s s' : SvmState} (h : m s = .ok a s') : (m >>= f) s = f a s' := by
  dsimp only [Bind.bind, SolanaM.bind]
  rw [h]

private theorem writeWords_nil (base : Ptr) (st : SvmState) :
    Contract.writeWords base st [] = st := rfl

private theorem routerEntry_on_prefix {storedTarget : Pubkey} {amt : UInt64}
    (S : StrictInput.Prefix 3 (mkGenesis storedTarget) routerMetas [] (mkIxU64 amt) routerProgId) :
    let sPre := serializeTxWithLinkedCpi (mkGenesis storedTarget) routerMetas [] (mkIxU64 amt)
      routerProgId linkedMatcher matcherLinkedProgs
    routerEntry ACC_MEM_LO sPre =
      routerHandler.toCpiUpdate2.run getClockSlot
        (Query.slotCursor S.slots (prefixIndex 3 (by decide))) sPre := by
  intro sPre
  rw [routerEntry_eq]
  have hMem : sPre.mem = S.slots.sPre.mem :=
    serializeTxWithLinkedCpi_mem_eq (mkGenesis storedTarget) routerMetas [] (mkIxU64 amt)
      routerProgId linkedMatcher matcherLinkedProgs
  unfold VerifiedCpiHandler2.entry VerifiedCpiHandler2.run
  exact solana_bind_ok (parsePrefixStrict_valid_mem 3 Err.invalidAccountData S.slots (by decide)
    (fun j => S.full _ j.isLt) hMem)

private theorem getClockSlot_on_stackHi {s : SvmState} (hSp : s.stackSp = STACK_MEM_HI) :
    ∃ w, getClockSlot s = .ok s.slot w ∧
      ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat → w.mem a = s.mem a := by
  have h1 : 40 ≤ s.stackSp.toNat := hSp ▸ (by decide)
  have h2 : s.stackSp - 40 ≠ 0 := hSp ▸ (by decide)
  have h3 : s.stackSp.toNat < ACC_MEM_LO.toNat := hSp ▸ (by decide)
  have h4 : s.stackSp.toNat % 8 = 0 := hSp ▸ (by decide)
  obtain ⟨w, hT, _, hM⟩ := getClockSlot_succeeds s h1 h2 h3 h4
  refine ⟨w, hT, fun a ha => hM a ?_⟩
  unfold inSpan
  rw [hSp]
  have hLo : (STACK_MEM_HI - 40).toNat + 40 < ACC_MEM_LO.toNat := by decide
  have h40 : (40 : UInt64).toNat = 40 := rfl
  omega

private theorem readU64_of_acc_mem_eq {s₁ s₂ : SvmState}
    (hMem : ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat → s₁.mem a = s₂.mem a)
    {a : UInt64} (ha : ACC_MEM_LO.toNat ≤ a.toNat) (hnw : a.toNat + 8 < 2 ^ 64) :
    s₁.readU64 a = s₂.readU64 a := by
  have hb : ∀ k : Nat, k < 8 → s₁.mem (a + UInt64.ofNat k) = s₂.mem (a + UInt64.ofNat k) := by
    intro k hk
    apply hMem
    rw [add_ofNat_toNat_ext (a := a) (k := k) (by omega)]
    omega
  have h0 : s₁.mem a = s₂.mem a := by simpa [u64_add_0] using hb 0 (by decide)
  have h1 : s₁.mem (a + 1) = s₂.mem (a + 1) := hb 1 (by decide)
  have h2 : s₁.mem (a + 2) = s₂.mem (a + 2) := hb 2 (by decide)
  have h3 : s₁.mem (a + 3) = s₂.mem (a + 3) := hb 3 (by decide)
  have h4 : s₁.mem (a + 4) = s₂.mem (a + 4) := hb 4 (by decide)
  have h5 : s₁.mem (a + 4 + 1) = s₂.mem (a + 4 + 1) := by simpa [UInt64.add_assoc] using hb 5 (by decide)
  have h6 : s₁.mem (a + 4 + 2) = s₂.mem (a + 4 + 2) := by simpa [UInt64.add_assoc] using hb 6 (by decide)
  have h7 : s₁.mem (a + 4 + 3) = s₂.mem (a + 4 + 3) := by simpa [UInt64.add_assoc] using hb 7 (by decide)
  unfold SvmState.readU64 SvmState.readU32
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

private theorem wordStores_eq_tail (p : Ptr) (fs : Contract.Words) (tail : SolanaM Unit)
    (s : SvmState) : wordStores p fs tail s = tail (Contract.writeWords p s fs) := by
  induction fs generalizing s with
  | nil => rfl
  | cons f rest ih =>
    simp only [wordStores, storeU64, rawStoreU64, Bind.bind, SolanaM.bind, Contract.writeWords]
    exact ih _

private theorem readPubkey_of_acc_mem_eq {s₁ s₂ : SvmState}
    (hMem : ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat → s₁.mem a = s₂.mem a)
    {a : UInt64} (ha : ACC_MEM_LO.toNat ≤ a.toNat) (hnw : a.toNat + 32 < 2 ^ 64) :
    readPubkey s₁ a = readPubkey s₂ a := by
  unfold readPubkey
  have h8 : ∀ k : Nat, k + 8 ≤ 32 →
      s₁.readU64 (a + UInt64.ofNat k) = s₂.readU64 (a + UInt64.ofNat k) :=
    fun k hk => readU64_of_acc_mem_eq hMem
      (by
        rw [add_ofNat_toNat_ext (a := a) (k := k) (by omega)]
        omega)
      (by
        rw [add_ofNat_toNat_ext (a := a) (k := k) (by omega)]
        omega)
  have h0 : s₁.readU64 a = s₂.readU64 a := by simpa [u64_add_0] using h8 0 (by decide)
  have h1 : s₁.readU64 (a + 8) = s₂.readU64 (a + 8) := h8 8 (by decide)
  have h2 : s₁.readU64 (a + 16) = s₂.readU64 (a + 16) := h8 16 (by decide)
  have h3 : s₁.readU64 (a + 24) = s₂.readU64 (a + 24) := h8 24 (by decide)
  rw [h0, h1, h2, h3]

private theorem routerGenesis_read_ok (pk : Pubkey) (amt : UInt64)
    (hCnt : byteArrayReadU64 ((mkGenesis pk).acctOrEmpty routerStateKey).data 0 = 0)
    (hTot : byteArrayReadU64 ((mkGenesis pk).acctOrEmpty routerStateKey).data 8 = 0) :
    (guardedRead routerHandler.specs routerHandler.errAlias routerHandler.distinct
      routerHandler.read).eval
      (Query.inputs (mkGenesis pk) routerMetas [] (mkIxU64 amt) routerProgId
        (prefixIndex 3 (by decide))) = .ok (byteArrayReadU64 (mkIxU64 amt) 0, 0, 0) := by
  rw [guardedRead_eval_ok_iff]
  have hLen0 : ((mkGenesis pk).acctOrEmpty routerStateKey).data.size = 64 := mkGenesis_size0 pk
  have hLen1 : ((mkGenesis pk).acctOrEmpty matcherAcctKey).data.size = 16 := mkGenesis_size1 pk
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    simp only [routerHandler, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · refine ⟨fun _ => ?_, fun h => ?_, rfl, fun _ => ?_, fun _ _ h => ?_, fun _ _ h => ?_⟩
      · dsimp only [Query.inputs, prefixIndex, routerMetas]
        decide
      · cases h
      · change (64 : UInt64) ≤ UInt64.ofNat ((mkGenesis pk).acctOrEmpty routerStateKey).data.size
        rw [hLen0]
        decide
      · cases h
      · cases h
    · refine ⟨fun _ => ?_, fun h => ?_, trivial, fun _ => ?_, fun _ _ h => ?_, fun _ _ h => ?_⟩
      · dsimp only [Query.inputs, prefixIndex, routerMetas]
        decide
      · cases h
      · change (16 : UInt64) ≤ UInt64.ofNat ((mkGenesis pk).acctOrEmpty matcherAcctKey).data.size
        rw [hLen1]
        decide
      · cases h
      · cases h
  · intro p hp
    simp only [routerHandler, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    dsimp only [Query.inputs, prefixIndex, routerMetas]
    decide
  · dsimp only [routerHandler, Query.inputs, Query.arg, Query.word, Query.pure, Query.bind,
      Bind.bind, Except.bind, Pure.pure, Except.pure, prefixIndex, routerMetas]
    change Except.ok (byteArrayReadU64 (mkIxU64 amt) 0,
      byteArrayReadU64 ((mkGenesis pk).acctOrEmpty routerStateKey).data 0,
      byteArrayReadU64 ((mkGenesis pk).acctOrEmpty routerStateKey).data 8) = _
    rw [hCnt, hTot]

/-- Closed zero-amount rejection witness (zero hypotheses!): proves BOTH exact error code
    `Err.invalidInstructionData` AND full `Chain` rollback equality (`c' = g0`). -/
theorem witness_zero_amt_full_rollback :
    (∃ sErr, routerEntry ACC_MEM_LO
      (serializeTxWithLinkedCpi (mkGenesis matcherProgId) routerMetas [] (mkIxU64 0)
        routerProgId linkedMatcher matcherLinkedProgs) = .err Err.invalidInstructionData sErr) ∧
    executeChainTxnWithLinkedCpi (mkGenesis matcherProgId) routerProgId routerEntry routerMetas []
      (mkIxU64 0) linkedMatcher matcherLinkedProgs = mkGenesis matcherProgId := by
  let S := routerGenesis_prefix matcherProgId 0
  let sPre := serializeTxWithLinkedCpi (mkGenesis matcherProgId) routerMetas [] (mkIxU64 0)
    routerProgId linkedMatcher matcherLinkedProgs
  let x := Query.inputs (mkGenesis matcherProgId) routerMetas [] (mkIxU64 0) routerProgId
    (prefixIndex 3 (by decide))
  have hMem : sPre.mem = S.slots.sPre.mem :=
    serializeTxWithLinkedCpi_mem_eq (mkGenesis matcherProgId) routerMetas [] (mkIxU64 0)
      routerProgId linkedMatcher matcherLinkedProgs
  obtain ⟨w, hTime, _⟩ := getClockSlot_on_stackHi (s := sPre) rfl
  have hEval : routerHandler.toCpiUpdate2.eval x sPre.slot = .error Err.invalidInstructionData := by
    unfold Query.CpiUpdate2.eval VerifiedCpiHandler2.toCpiUpdate2
    have hIx : x.ix.size = 8 := by decide
    have hAmt : byteArrayReadU64 (mkIxU64 0) 0 = 0 := by decide
    have hR := routerGenesis_read_ok matcherProgId 0
      (by
        rw [mkGenesis_acct0]
        decide)
      (by
        rw [mkGenesis_acct0]
        decide)
    rw [hAmt] at hR
    change (if x.ix.size < (8 : UInt64).toNat then _ else _) = _
    simp only [hIx, show ¬ (8 < (8 : UInt64).toNat) by decide, ↓reduceIte, Bind.bind, Except.bind]
    rw [hR]
    dsimp only [routerHandler, requirePos, DslArith.requirePos, Scalar.bind, Scalar.require,
      Scalar.pure, Bind.bind, Pure.pure]
    rfl
  have hErr : ∃ sErr, routerEntry ACC_MEM_LO sPre = .err Err.invalidInstructionData sErr := by
    rw [routerEntry_on_prefix S]
    exact routerHandler.toCpiUpdate2.run_error (x := x) routerHandler_bounded
      S.slots.ixSlice_len_toNat
      (fun hIx => Query.decodeSlots S.slots (prefixIndex 3 (by decide))
        (fun j => S.full _ j.isLt) (Query.Update.memStackOr_of_mem_eq hMem) hIx)
      hTime hEval
  obtain ⟨sErr, hE⟩ := hErr
  exact ⟨⟨sErr, hE⟩, executeChainTxnWithLinkedCpi_err_eq hE⟩

/-- Closed wrong-stored-key rejection witness (zero hypotheses!): proves BOTH exact error code
    `Err.incorrectProgramId` AND full `Chain` rollback equality (`c' = gWrong`). -/
theorem witness_wrong_stored_key_full_rollback :
    (∃ sErr, routerEntry ACC_MEM_LO
      (serializeTxWithLinkedCpi (mkGenesis wrongProgId) routerMetas [] (mkIxU64 250)
        routerProgId linkedMatcher matcherLinkedProgs) = .err Err.incorrectProgramId sErr) ∧
    executeChainTxnWithLinkedCpi (mkGenesis wrongProgId) routerProgId routerEntry routerMetas []
      (mkIxU64 250) linkedMatcher matcherLinkedProgs = mkGenesis wrongProgId := by
  let S := routerGenesis_prefix wrongProgId 250
  let sPre := serializeTxWithLinkedCpi (mkGenesis wrongProgId) routerMetas [] (mkIxU64 250)
    routerProgId linkedMatcher matcherLinkedProgs
  let p := Query.slotCursor S.slots (prefixIndex 3 (by decide))
  let x := Query.inputs (mkGenesis wrongProgId) routerMetas [] (mkIxU64 250) routerProgId
    (prefixIndex 3 (by decide))
  have hMem : sPre.mem = S.slots.sPre.mem :=
    serializeTxWithLinkedCpi_mem_eq (mkGenesis wrongProgId) routerMetas [] (mkIxU64 250)
      routerProgId linkedMatcher matcherLinkedProgs
  obtain ⟨w, hTime, hWMem⟩ := getClockSlot_on_stackHi (s := sPre) rfl
  have hEval : routerHandler.toCpiUpdate2.eval x sPre.slot =
      .ok ((250, 0, 0), (1, 250), [(0, 1), (8, 250)], []) := by
    unfold Query.CpiUpdate2.eval VerifiedCpiHandler2.toCpiUpdate2
    have hIx : x.ix.size = 8 := by decide
    have hAmt : byteArrayReadU64 (mkIxU64 250) 0 = 250 := by decide
    have hR := routerGenesis_read_ok wrongProgId 250
      (by
        rw [mkGenesis_acct0]
        decide)
      (by
        rw [mkGenesis_acct0]
        decide)
    rw [hAmt] at hR
    change (if x.ix.size < (8 : UInt64).toNat then _ else _) = _
    simp only [hIx, show ¬ (8 < (8 : UInt64).toNat) by decide, ↓reduceIte, Bind.bind, Except.bind]
    rw [hR]
    dsimp only [routerHandler, requirePos, checkedAdd, DslArith.requirePos, DslArith.checkedAdd,
      Scalar.bind, Scalar.require, Scalar.pure, Writes.words, Writes.put, Writes.nil,
      Bind.bind, Pure.pure]
    rfl
  have hPerf := routerHandler.toCpiUpdate2.performs (x := x) routerHandler_bounded
    S.slots.ixSlice_len_toNat
    (fun hIx => Query.decodeSlots S.slots (prefixIndex 3 (by decide))
      (fun j => S.full _ j.isLt) (Query.Update.memStackOr_of_mem_eq hMem) hIx)
    hTime
  rw [hEval] at hPerf
  dsimp only [Query.CpiUpdate2.Performs] at hPerf
  let mid := Contract.writeWords (AccountView.dataPtr (p.slot 1))
    (Contract.writeWords (AccountView.dataPtr (p.slot 0)) w [(0, 1), (8, 250)]) []
  have hP0 : p.slot 0 = ACC_MEM_LO + 8 := rfl
  have hP2 : p.slot 2 = ACC_MEM_LO + 8 + 20752 := by
    have hNe01 : (routerStateKey == matcherAcctKey) = false := by decide
    have hNe02 : (routerStateKey == matcherProgId) = false := by decide
    have hNe12 : (matcherAcctKey == matcherProgId) = false := by decide
    show accPtr ACC_MEM_LO (txAccSpecs (mkGenesis wrongProgId) routerMetas []) 2 =
      ACC_MEM_LO + 8 + 20752
    unfold accPtr accOffsetNat txAccSpecs routerMetas
    simp only [txAccSpecsAux, findKeyIdx, List.reverse_nil, List.reverse_cons, List.nil_append,
      List.cons_append, hNe01, hNe02, hNe12, Bool.false_eq_true, ↓reduceIte, Option.map_none,
      SerializedAccSpec.stride, mkGenesis_size0, mkGenesis_size1, mkGenesis_size2]
    decide
  have hWMemAcc : ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat → w.mem a = S.slots.sPre.mem a :=
    fun a ha => (hWMem a ha).trans (congrFun hMem a)
  have hTgtMid : routerMatcherTarget.read mid p = routerMatcherTarget.read w p :=
    routerHandler_preserves_storedTarget (a := (250, 0, 0)) (b := (1, 250))
      (fs₁ := [(0, 1), (8, 250)]) (fs₂ := []) hEval (by
        rw [hP0]
        decide)
  have hStoredW : routerMatcherTarget.read w p = wrongProgId := by
    dsimp only [routerMatcherTarget, CpiTarget.storedKey, TargetKey.read, Query.Key.ptr]
    have hF0 := ConstructiveChainAuto.slotFacts S.slots (k := 0) (by decide)
      (S.full ⟨0, by decide⟩ (by decide))
    have hRP := hF0.readPubkey 32 (by
      change 32 + 32 ≤ ((mkGenesis wrongProgId).acctOrEmpty routerStateKey).data.size
      rw [mkGenesis_size0]
      decide)
    rw [readPubkey_of_acc_mem_eq hWMemAcc
      (by
        rw [hP0]
        decide)
      (by
        rw [hP0]
        decide)]
    change readPubkey S.slots.sPre (AccountView.dataPtr (S.slots.slotPtr 0) + 32) = wrongProgId
    rw [hRP]
    change byteArrayReadPubkey ((mkGenesis wrongProgId).acctOrEmpty routerStateKey).data 32 =
      wrongProgId
    rw [mkGenesis_acct0]
    decide
  have hProgKey : accKey mid (p.slot 2) = matcherProgId := by
    have hEq := readPubkey_writeWords_disj (AccountView.dataPtr (p.slot 0))
      (p.slot 2).keyPtr w [(0, 1), (8, 250)] (by
        rw [hP2]
        decide) (fun f hf => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl
        · rw [hP0, hP2]
          decide
        · rw [hP0, hP2]
          decide)
    change readPubkey mid (p.slot 2).keyPtr = matcherProgId
    dsimp only [mid]
    rw [writeWords_nil, hEq,
      readPubkey_of_acc_mem_eq hWMemAcc
        (by
          rw [hP2]
          decide)
        (by
          rw [hP2]
          decide)]
    have hF2 := ConstructiveChainAuto.slotFacts S.slots (k := 2) (by decide)
      (S.full ⟨2, by decide⟩ (by decide))
    exact hF2.key
  have hRej : requireProgTarget (p.slot 2) routerMatcherTarget p Err.incorrectProgramId mid =
      .err Err.incorrectProgramId mid :=
    requireProgTarget_reject (p.slot 2) routerMatcherTarget p Err.incorrectProgramId mid (by
      rw [hProgKey, hTgtMid, hStoredW]
      decide)
  have hErr : routerEntry ACC_MEM_LO sPre = .err Err.incorrectProgramId mid := by
    rw [routerEntry_on_prefix S]
    refine hPerf.trans ?_
    dsimp only [routerHandler, VerifiedCpiHandler2.toCpiUpdate2]
    rw [wordStores_eq_tail, wordStores_eq_tail]
    dsimp only [routerCpiSpec, BoundCpiSpecExt.toAfter, BoundCpiSpecExt.unsigned, invokeBoundExt,
      Bind.bind, SolanaM.bind]
    rw [hRej]
  exact ⟨⟨mid, hErr⟩, executeChainTxnWithLinkedCpi_err_eq hErr⟩

end LeanSVM.Verify.DslCalleeCompTest

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslCalleeCompTest."
