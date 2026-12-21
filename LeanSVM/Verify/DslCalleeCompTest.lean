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

def putU64Bytes (arr : ByteArray) (off : Nat) (v : UInt64) : ByteArray :=
  let bs := u64ToLeBytes v
  (List.range 8).foldl (fun a i =>
    let b := bs.getD i 0
    if off + i < a.size then a.set! (off + i) b else a) arr

def putPubkeyBytes (arr : ByteArray) (off : Nat) (pk : Pubkey) : ByteArray :=
  putU64Bytes (putU64Bytes (putU64Bytes (putU64Bytes arr off pk.w0) (off + 8) pk.w1)
    (off + 16) pk.w2) (off + 24) pk.w3

def mkRouterData (cnt tot : UInt64) (storedTarget : Pubkey) : ByteArray :=
  putPubkeyBytes (putU64Bytes (putU64Bytes (ByteArray.mk (Array.replicate 64 0)) 0 cnt) 8 tot)
    32 storedTarget

def mkMatcherData (fills vol : UInt64) : ByteArray :=
  putU64Bytes (putU64Bytes (ByteArray.mk (Array.replicate 16 0)) 0 fills) 8 vol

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

/-- Simulated callee-mediated nested CPI handler (models `Caller -> Core -> SPL`):
    writes `999` to the forwarded writable non-callee-owned `escrowAcct` (owned by
    `escrowProgId ≠ matcherProgId`). Under registered `.committed` writeback
    (`linkedProgs = [pubkeyToBytes matcherProgId]`) the write reaches the final `Chain`,
    whereas under `.direct` writeback (`linkedProgs = []`) it is blocked! -/
private def nestedEscrowCpiHandler : VerifyCpiHandler := fun mem inv =>
  match inv.infos with
  | info :: _ =>
    let bs := u64ToLeBytes 999
    let mem' := (List.range 8).foldl (fun m i =>
      fun a => if a == info.dataPtr + UInt64.ofNat i then bs.getD i 0 else m a) mem
    (0, mem')
  | [] => (1, mem)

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
  let c4 := cacheKeys
    (executeChainTxnWithLinkedCpi c3 routerProgId routerEntry routerMetas [] (mkIxU64 50)
      linkedMatcher matcherLinkedProgs) keys
  -- P1-3 contrast: callee-mediated write to non-callee-owned escrowAcct
  let cCommitted := cacheKeys
    (executeChainTxnWithLinkedCpi g0 routerProgId routerEntry nestedMetas [] (mkIxU64 10)
      nestedEscrowCpiHandler matcherLinkedProgs) keys
  let cDirect := cacheKeys
    (executeChainTxnWithLinkedCpi g0 routerProgId routerEntry nestedMetas [] (mkIxU64 10)
      nestedEscrowCpiHandler []) keys
  -- P2-2: Explicit error code checks on rejecting transactions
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
    escrowBal cCommitted == 999 && escrowBal cDirect == 10 &&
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

/-! ### 8. P2-2 Full Chain-Rollback Rejection Witnesses -/

/-- Wrong stored-key rejection produces full `Chain` rollback equality (`c' = gWrong`),
    preserving EVERY account in the chain database! -/
theorem witness_wrong_stored_key_full_rollback
    (hErr : ∃ sErr, routerEntry ACC_MEM_LO
      (serializeTxWithLinkedCpi (mkGenesis wrongProgId) routerMetas [] (mkIxU64 250)
        routerProgId linkedMatcher matcherLinkedProgs) = .err Err.incorrectProgramId sErr) :
    executeChainTxnWithLinkedCpi (mkGenesis wrongProgId) routerProgId routerEntry routerMetas []
      (mkIxU64 250) linkedMatcher matcherLinkedProgs = mkGenesis wrongProgId := by
  obtain ⟨sErr, hE⟩ := hErr
  exact executeChainTxnWithLinkedCpi_err_eq hE

/-- Zero-amount rejection produces full `Chain` rollback equality (`c' = g0`). -/
theorem witness_zero_amt_full_rollback
    (hErr : ∃ sErr, routerEntry ACC_MEM_LO
      (serializeTxWithLinkedCpi (mkGenesis matcherProgId) routerMetas [] (mkIxU64 0)
        routerProgId linkedMatcher matcherLinkedProgs) = .err Err.invalidInstructionData sErr) :
    executeChainTxnWithLinkedCpi (mkGenesis matcherProgId) routerProgId routerEntry routerMetas []
      (mkIxU64 0) linkedMatcher matcherLinkedProgs = mkGenesis matcherProgId := by
  obtain ⟨sErr, hE⟩ := hErr
  exact executeChainTxnWithLinkedCpi_err_eq hE

end LeanSVM.Verify.DslCalleeCompTest

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslCalleeCompTest."
