import LeanSVM.Verify.DslBoundCpiExt
import LeanSVM.Verify.DslFootprintFrame
import LeanSVM.Verify.CalleeLink
import LeanSVM.Verify.MemBytes
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.DslCalleeComp

Deliverable for `lean-svm#128` Item `#3` — Named Callee Contracts & Two-Program Composition:
1. **Registered `.committed` Writeback (`serializeTxWithLinkedCpi`,
   `executeChainTxnWithLinkedCpi`)**: supports both `.direct` (`linkedProgs = []`) and registered
   `.committed` writeback (`linkedProgs = [pubkeyToBytes B.programId]`, enabling nested
   `Caller -> Callee -> SPL` transfers whose callee-mediated writes reach the final `Chain`!).
2. **`CalleeAuditSpec` & `NamedCalleeContract`**: pairs a callee program's `programId`,
   `dispatch : Ptr → SolanaM Unit`, ledger invariant `Inv : Chain → Prop`, and Audit promise
   (`Pre → Post` on `Chain`) with its real Agave-linked `VerifyCpiHandler`
   (`calleeLinkedProgramCpiHandler`) and registered `linkedProgs`.
3. **Automatic Callee Dispatch Extraction & `direct_post` Lift
   (`NamedCalleeContract.boundTrace_runs_callee`, `NamedCalleeContract.cpiModeOf_committed`,
   `NamedCalleeContract.lift_direct_post_of_dispatch`)**:
   directly bridges `BoundCpiTrace` (from `BoundCpiSpecExt` / `VerifiedCpiHandler2`) to
   `calleeLinkedCpiHandler_callee_ok` AND genuinely consumes `CalleeAuditSpec.direct_preserves`
   and `CalleeAuditSpec.direct_post` via `CalleeChainBridge`!
4. **Caller × Callee Single-Step Composition (`compose_verifiedCpi_callee_step`,
   `compose_verifiedCpi_callee_audit_step`, `compose_caller_callee_chain_step`)**: combines a
   caller `VerifiedCpiHandler2` + `BoundCpiSpecExt` (with `hTarget` scoped to actual `h.eval`
   outputs and stored-key disjoint-write preservation `TargetKey.field_read_preserved_of_disj`)
   with a `NamedCalleeContract` into ONE composed `Chain` step preserving BOTH ledgers.
5. **Two-Program Interleaved Trace (`TwoProgStep`, `TwoProgReachable`,
   `twoProg_trace_preserves_inv`, `twoProg_trace_preserves_joint`)**: any arbitrary interleaving
   of Program A (calling Program B via linked CPI), Program B (called directly), and slot ticks
   preserves `(InvA ∧ InvB)` and any cross-program `JointInv`!
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslCalleeComp

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslCpiBind LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslFootprintFrame

/-! ### 1. Registered `.committed` Writeback Chain Execution -/

/-- Serialize a transaction with custom CPI handler `hCpi` and registered linked callee programs
    `linkedProgs` (for Agave `.committed` writeback on nested `Caller -> Callee -> SPL` CPIs). -/
def serializeTxWithLinkedCpi (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey) (hCpi : VerifyCpiHandler)
    (linkedProgs : List (List UInt8)) : SvmState :=
  { serializeTxWithCpi c metas signers ix progId hCpi with linkedCalleeProgs := linkedProgs }

/-- Execute one transaction against `entrypoint` with CPI handler `hCpi` and registered
    `linkedProgs` (enabling `.committed` writeback when `pubkeyToBytes callee ∈ linkedProgs`). -/
def executeChainTxnWithLinkedCpi (c : Chain) (progId : Pubkey) (entrypoint : Ptr → SolanaM Unit)
    (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (hCpi : VerifyCpiHandler)
    (linkedProgs : List (List UInt8)) : Chain :=
  let sPre := serializeTxWithLinkedCpi c metas signers ix progId hCpi linkedProgs
  match entrypoint ACC_MEM_LO sPre with
  | .ok () sPost => commitTx c metas signers sPost
  | .err _ _     => c

theorem serializeTxWithLinkedCpi_nil (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey) (hCpi : VerifyCpiHandler) :
    serializeTxWithLinkedCpi c metas signers ix progId hCpi [] =
      serializeTxWithCpi c metas signers ix progId hCpi := rfl

theorem executeChainTxnWithLinkedCpi_nil (c : Chain) (progId : Pubkey)
    (entrypoint : Ptr → SolanaM Unit) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (hCpi : VerifyCpiHandler) :
    executeChainTxnWithLinkedCpi c progId entrypoint metas signers ix hCpi [] =
      executeChainTxnWithCpi c progId entrypoint metas signers ix hCpi := rfl

theorem executeChainTxnWithCpi_slot (c : Chain) (progId : Pubkey)
    (dispatch : Ptr → SolanaM Unit) (metas : List TxAccMeta)
    (signers : List Pubkey) (ix : ByteArray) (hCpi : VerifyCpiHandler) :
    (executeChainTxnWithCpi c progId dispatch metas signers ix hCpi).slot = c.slot := by
  unfold executeChainTxnWithCpi
  dsimp only
  cases dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) with
  | err _ _ => rfl
  | ok u _ =>
    cases u
    rfl

theorem executeChainTxnWithLinkedCpi_slot (c : Chain) (progId : Pubkey)
    (dispatch : Ptr → SolanaM Unit) (metas : List TxAccMeta)
    (signers : List Pubkey) (ix : ByteArray) (hCpi : VerifyCpiHandler)
    (linkedProgs : List (List UInt8)) :
    (executeChainTxnWithLinkedCpi c progId dispatch metas signers ix hCpi linkedProgs).slot =
      c.slot := by
  unfold executeChainTxnWithLinkedCpi
  dsimp only
  cases dispatch ACC_MEM_LO
      (serializeTxWithLinkedCpi c metas signers ix progId hCpi linkedProgs) with
  | err _ _ => rfl
  | ok u _ =>
    cases u
    rfl

theorem executeChainTxnWithLinkedCpi_preserves {progId : Pubkey} {entrypoint : Ptr → SolanaM Unit}
    {Inv : Chain → Prop} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {hCpi : VerifyCpiHandler} {linkedProgs : List (List UInt8)}
    (hInv : Inv c)
    (hOk : ∀ sPost,
      entrypoint ACC_MEM_LO (serializeTxWithLinkedCpi c metas signers ix progId hCpi linkedProgs) =
        .ok () sPost →
      Inv (commitTx c metas signers sPost)) :
    Inv (executeChainTxnWithLinkedCpi c progId entrypoint metas signers ix hCpi linkedProgs) := by
  unfold executeChainTxnWithLinkedCpi
  dsimp only
  cases h : entrypoint ACC_MEM_LO
      (serializeTxWithLinkedCpi c metas signers ix progId hCpi linkedProgs) with
  | err _ _ => exact hInv
  | ok u sPost =>
    cases u
    exact hOk sPost h

theorem executeChainTxnWithLinkedCpi_unchanged_of_not_writable (c : Chain) (progId : Pubkey)
    (prog : SvmProgram) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (hCpi : VerifyCpiHandler) (linkedProgs : List (List UInt8)) {k : Pubkey}
    (h : k ∉ writableKeys metas) :
    (executeChainTxnWithLinkedCpi c progId prog metas signers ix hCpi linkedProgs).accts k =
      c.accts k := by
  unfold executeChainTxnWithLinkedCpi
  dsimp only
  cases prog ACC_MEM_LO
      (serializeTxWithLinkedCpi c metas signers ix progId hCpi linkedProgs) with
  | err _ _ => rfl
  | ok u post =>
    cases u
    exact commitTx_unchanged_of_not_writable c metas signers post h

theorem executeChainTxnWithLinkedCpi_err_eq {c : Chain} {progId : Pubkey}
    {prog : SvmProgram} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {hCpi : VerifyCpiHandler} {linkedProgs : List (List UInt8)}
    {code : UInt64} {sErr : SvmState}
    (hErr : prog ACC_MEM_LO (serializeTxWithLinkedCpi c metas signers ix progId hCpi linkedProgs) =
      .err code sErr) :
    executeChainTxnWithLinkedCpi c progId prog metas signers ix hCpi linkedProgs = c := by
  unfold executeChainTxnWithLinkedCpi
  dsimp only
  rw [hErr]

/-! ### 2. Stored-Key Disjoint-Write Preservation Helper -/

/-- If every word `(off, val)` written by `Contract.writeWords base st fs` is disjoint from the
    32-byte stored-key range `[keyPtr, keyPtr + 32)`, then `readPubkey` at `keyPtr` is
    preserved identically! -/
theorem readPubkey_writeWords_disj (base keyPtr : Ptr) (st : SvmState) (fs : Contract.Words)
    (hKeyNW : keyPtr.toNat + 32 ≤ 2 ^ 64)
    (hDisj : ∀ f ∈ fs,
      (base + f.1).toNat + 8 < 2 ^ 64 ∧
      (keyPtr.toNat + 32 ≤ (base + f.1).toNat ∨ (base + f.1).toNat + 8 ≤ keyPtr.toNat)) :
    readPubkey (Contract.writeWords base st fs) keyPtr = readPubkey st keyPtr := by
  induction fs generalizing st with
  | nil => rfl
  | cons f rest ih =>
    have hf := hDisj f List.mem_cons_self
    have hRest : ∀ g ∈ rest,
        (base + g.1).toNat + 8 < 2 ^ 64 ∧
        (keyPtr.toNat + 32 ≤ (base + g.1).toNat ∨ (base + g.1).toNat + 8 ≤ keyPtr.toNat) :=
      fun g hg => hDisj g (List.mem_cons_of_mem f hg)
    rw [Contract.writeWords, ih (st.writeU64 (base + f.1) f.2) hRest]
    unfold readPubkey
    have hA8 : (keyPtr + 8).toNat = keyPtr.toNat + 8 :=
      add_ofNat_toNat_ext (a := keyPtr) (k := 8) (by omega)
    have hA16 : (keyPtr + 16).toNat = keyPtr.toNat + 16 :=
      add_ofNat_toNat_ext (a := keyPtr) (k := 16) (by omega)
    have hA24 : (keyPtr + 24).toNat = keyPtr.toNat + 24 :=
      add_ofNat_toNat_ext (a := keyPtr) (k := 24) (by omega)
    congr 1
    · exact MemBytes.readU64_writeU64_disj st (base + f.1) keyPtr f.2
        (by omega) (by omega) (by omega)
    · exact MemBytes.readU64_writeU64_disj st (base + f.1) (keyPtr + 8) f.2
        (by omega) (by omega) (by omega)
    · exact MemBytes.readU64_writeU64_disj st (base + f.1) (keyPtr + 16) f.2
        (by omega) (by omega) (by omega)
    · exact MemBytes.readU64_writeU64_disj st (base + f.1) (keyPtr + 24) f.2
        (by omega) (by omega) (by omega)

/-- Specialized stored-key preservation for `TargetKey.field i off` across `Contract.writeWords`. -/
theorem TargetKey.field_read_preserved_of_disj {ι : Type} (i : ι) (off : UInt64)
    (base : Ptr) (p : Query.Cursor ι) (st : SvmState) (fs : Contract.Words)
    (hKeyNW : (AccountView.dataPtr (p.slot i) + off).toNat + 32 ≤ 2 ^ 64)
    (hDisj : ∀ f ∈ fs,
      (base + f.1).toNat + 8 < 2 ^ 64 ∧
      ((AccountView.dataPtr (p.slot i) + off).toNat + 32 ≤ (base + f.1).toNat ∨
        (base + f.1).toNat + 8 ≤ (AccountView.dataPtr (p.slot i) + off).toNat)) :
    (TargetKey.field i off).read (Contract.writeWords base st fs) p =
      (TargetKey.field i off).read st p :=
  readPubkey_writeWords_disj base (AccountView.dataPtr (p.slot i) + off) st fs hKeyNW hDisj

/-! ### 3. `CalleeAuditSpec`, `NamedCalleeContract`, & `direct_post` Lift -/

/-- Abstract Audit-level contract for a callee Solana program (Program B).
    Pairs `programId`, `dispatch`, ledger invariant `Inv`, and direct-transaction `Pre → Post`
    promise over `Chain`. -/
structure CalleeAuditSpec where
  programId : Pubkey
  dispatch  : Ptr → SolanaM Unit
  Inv       : Chain → Prop
  Pre       : Chain → List TxAccMeta → List Pubkey → ByteArray → Prop
  Post      : Chain → Chain → Prop
  direct_preserves :
    ∀ c metas signers ix hCpi,
      AgaveTxBounds c metas signers ix → Inv c →
      Inv (executeChainTxnWithCpi c programId dispatch metas signers ix hCpi)
  direct_post :
    ∀ c metas signers ix hCpi,
      AgaveTxBounds c metas signers ix → Inv c → Pre c metas signers ix →
      let c' := executeChainTxnWithCpi c programId dispatch metas signers ix hCpi
      c' = c ∨ Post c c'
  tick_preserves :
    ∀ c c', Inv c → c.slot.toNat ≤ c'.slot.toNat → c'.accts = c.accts → Inv c'

/-- Named callee contract linking a `CalleeAuditSpec` to its real Agave-linked
    `VerifyCpiHandler` (`calleeLinkedProgramCpiHandler`) and registered `linkedProgs`
    (default `[pubkeyToBytes programId]` for `.committed` writeback!). -/
structure NamedCalleeContract extends CalleeAuditSpec where
  fallback    : VerifyCpiHandler := defaultCpiHandler
  cpiHandler  : VerifyCpiHandler :=
    calleeLinkedProgramCpiHandler programId dispatch fallback
  linkedEq    : cpiHandler = calleeLinkedProgramCpiHandler programId dispatch fallback := by rfl
  linkedProgs : List (List UInt8) := [pubkeyToBytes programId]

/-- Construct a `NamedCalleeContract` canonically from a `CalleeAuditSpec` and fallback handler,
    registered for `.committed` writeback by default. -/
def NamedCalleeContract.ofSpec (spec : CalleeAuditSpec)
    (fallback : VerifyCpiHandler := defaultCpiHandler)
    (linkedProgs : List (List UInt8) := [pubkeyToBytes spec.programId]) : NamedCalleeContract where
  toCalleeAuditSpec := spec
  fallback := fallback
  cpiHandler := calleeLinkedProgramCpiHandler spec.programId spec.dispatch fallback
  linkedEq := rfl
  linkedProgs := linkedProgs

private theorem isProgInv_of_readPubkey {targetProg : Pubkey} {u : SvmState} {inv : CpiInvocation}
    (hEq : readPubkey u inv.progKeyPtr = targetProg) :
    isProgInv targetProg u.mem inv := by
  unfold readPubkey at hEq
  cases targetProg with
  | mk w0 w1 w2 w3 =>
    simp only [Pubkey.mk.injEq] at hEq
    unfold isProgInv
    simp only [memReadU64_eq_readU64]
    exact hEq

/-- When `B.programId` is registered in `uPost.linkedCalleeProgs`, any `BoundCpiTrace` targeting
    `B.programId` executes with Agave `.committed` writeback mode (enabling nested
    `Caller -> Callee -> SPL` writes!). -/
theorem NamedCalleeContract.cpiModeOf_committed
    (B : NamedCalleeContract)
    {program : AccountView} {ix : ByteSlice}
    {entries : List MetaEntry} {views : List AccountView} {groups count : Ptr}
    {sPre uPost postCpi : SvmState} {call : CpiCallArgs}
    (hTrace : BoundCpiTrace B.programId program ix entries views groups count sPre uPost postCpi call)
    (hReg : pubkeyToBytes B.programId ∈ uPost.linkedCalleeProgs) :
    cpiModeOf uPost (call.inv uPost) = .committed := by
  unfold cpiModeOf
  have hBytes : memReadBytes uPost.mem (call.inv uPost).progKeyPtr 32 =
      pubkeyToBytes B.programId := by
    rw [← hTrace.targetEq]
    exact memReadBytes_32_eq_pubkeyToBytes uPost (call.inv uPost).progKeyPtr
  rw [hBytes]
  simp [hReg]

/-- **Automatic Callee Dispatch Extraction (`NamedCalleeContract.boundTrace_runs_callee`)**:
    Given ANY `BoundCpiTrace` targeting `B.programId` whose runtime handler is `B.cpiHandler`,
    proves automatically that `B.dispatch` actually executed on the marshaled callee state `cs`,
    yielding `cs'` and committing writable callee accounts back into `proposal call uPost`. -/
theorem NamedCalleeContract.boundTrace_runs_callee
    (B : NamedCalleeContract)
    {program : AccountView} {ix : ByteSlice}
    {entries : List MetaEntry} {views : List AccountView} {groups count : Ptr}
    {sPre uPost postCpi : SvmState} {call : CpiCallArgs}
    (hTrace : BoundCpiTrace B.programId program ix entries views groups count sPre uPost postCpi call)
    (hLink : uPost.cpiHandler = B.cpiHandler) :
    isProgInv B.programId uPost.mem (call.inv uPost) ∧
    ∃ cs cs',
      marshalCpiCalleeState B.programId uPost.mem (call.inv uPost) = some cs ∧
      B.dispatch ACC_MEM_LO cs = .ok () cs' ∧
      proposal call uPost = commitCpiCalleeWritable uPost.mem (call.inv uPost) cs' := by
  have hProg : isProgInv B.programId uPost.mem (call.inv uPost) :=
    isProgInv_of_readPubkey hTrace.targetEq
  have hOk : calleeLinkedCpiHandler B.programId (calleeEntryOfProgram B.dispatch) B.fallback
      uPost.mem (call.inv uPost) = (0, proposal call uPost) := by
    have h0 := hTrace.signed.success
    rw [hLink, B.linkedEq] at h0
    exact h0
  obtain ⟨cs, cs', hMarshal, hEntry, hCommit⟩ :=
    calleeLinkedCpiHandler_callee_ok B.programId (calleeEntryOfProgram B.dispatch) B.fallback
      uPost.mem (proposal call uPost) (call.inv uPost) hProg hOk
  rw [calleeEntryOfProgram_ok0_iff] at hEntry
  exact ⟨hProg, cs, cs', hMarshal, hEntry, hCommit⟩

/-- Erase the four CPI-callee-frame fields (`txDataAllocated`, `cpiBaselineMem`,
    `cpiBaselineSlots`, `cpiReturnDataHandler`) to recover the direct-transaction `SvmState` view
    matching `serializeTxWithCpi` (definitionally identical to `LinkedCpiAuto.eraseCpiFrame`). -/
def eraseCalleeCpiFrame (s : SvmState) : SvmState :=
  { s with txDataAllocated := 0, cpiBaselineMem := none, cpiBaselineSlots := [],
           cpiReturnDataHandler := fun _ _ => none }

/-- Chain-level bridge witnessing that a marshaled CPI callee execution `(cs → cs')` of
    `B.dispatch` corresponds to a direct-transaction view `(eraseCalleeCpiFrame cs → csDirect')`
    (without requiring `cs.cpiBaselineMem = none`!) committing `(cMid → cAfter)` under `B.Pre`. -/
def CalleeChainBridge (B : NamedCalleeContract) (cs cs' : SvmState)
    (cMid cAfter : Chain) : Prop :=
  ∃ metas signers ix hCpiB csDirect',
    AgaveTxBounds cMid metas signers ix ∧
    eraseCalleeCpiFrame cs = serializeTxWithCpi cMid metas signers ix B.programId hCpiB ∧
    B.dispatch ACC_MEM_LO (eraseCalleeCpiFrame cs) = .ok () csDirect' ∧
    csDirect'.mem = cs'.mem ∧
    commitTx cMid metas signers csDirect' = cAfter ∧
    B.Pre cMid metas signers ix

/-- **Direct-Post Lift (`NamedCalleeContract.lift_direct_post_of_dispatch`)**:
    Genuinely consumes BOTH `B.direct_preserves` AND `B.direct_post`!
    Given a marshaled CPI dispatch `B.dispatch ACC_MEM_LO cs = .ok () cs'` bridged via
    `eraseCalleeCpiFrame` to `(cMid, cAfter)` and `B.Inv cMid`, AUTOMATICALLY derives
    `B.Inv cAfter` AND `cAfter = cMid ∨ B.Post cMid cAfter` from Program B's Audit promise! -/
theorem NamedCalleeContract.lift_direct_post_of_dispatch
    (B : NamedCalleeContract) {cs cs' : SvmState} {cMid cAfter : Chain}
    (_hDisp : B.dispatch ACC_MEM_LO cs = .ok () cs')
    (hBridge : CalleeChainBridge B cs cs' cMid cAfter)
    (hInvB : B.Inv cMid) :
    B.Inv cAfter ∧ (cAfter = cMid ∨ B.Post cMid cAfter) := by
  obtain ⟨metas, signers, ix, hCpiB, csDirect', hB, hPre, hDirDisp, _, hPost, hPreCond⟩ := hBridge
  have hExec : executeChainTxnWithCpi cMid B.programId B.dispatch metas signers ix hCpiB = cAfter := by
    unfold executeChainTxnWithCpi
    dsimp only
    rw [← hPre, hDirDisp]
    exact hPost
  have hInvAfter : B.Inv cAfter := by
    rw [← hExec]
    exact B.direct_preserves cMid metas signers ix hCpiB hB hInvB
  have hPostAfter : cAfter = cMid ∨ B.Post cMid cAfter := by
    have hp := B.direct_post cMid metas signers ix hCpiB hB hInvB hPreCond
    dsimp only at hp
    rw [hExec] at hp
    exact hp
  exact ⟨hInvAfter, hPostAfter⟩

/-! ### 4. `CallerAuditSpec` & Caller × Callee Single-Step Composition -/

/-- Abstract Audit-level contract for a caller Solana program (Program A) that invokes a callee
    program (Program B) via linked CPI. -/
structure CallerAuditSpec where
  programId      : Pubkey
  dispatch       : Ptr → SolanaM Unit
  Inv            : Chain → Prop
  tick_preserves :
    ∀ c c', Inv c → c.slot.toNat ≤ c'.slot.toNat → c'.accts = c.accts → Inv c'

/-- Result of a single composed caller × callee `Chain` step (`A` calling `B` via
    `executeChainTxnWithLinkedCpi` with `B.cpiHandler` and `B.linkedProgs`). -/
structure ComposedChainStep (A : CallerAuditSpec) (B : NamedCalleeContract)
    (JointRel : Chain → Chain → Prop) (c : Chain) (metas : List TxAccMeta)
    (signers : List Pubkey) (ix : ByteArray) : Prop where
  invA      : A.Inv (executeChainTxnWithLinkedCpi c A.programId A.dispatch metas signers ix
    B.cpiHandler B.linkedProgs)
  invB      : B.Inv (executeChainTxnWithLinkedCpi c A.programId A.dispatch metas signers ix
    B.cpiHandler B.linkedProgs)
  postOrRev :
    let c' := executeChainTxnWithLinkedCpi c A.programId A.dispatch metas signers ix
      B.cpiHandler B.linkedProgs
    c' = c ∨ (B.Post c c' ∧ JointRel c c')
  frame     :
    ∀ k, k ∉ writableKeys metas →
      (executeChainTxnWithLinkedCpi c A.programId A.dispatch metas signers ix
        B.cpiHandler B.linkedProgs).accts k = c.accts k

/-- **Bound-CPI Caller × Callee Composition (`compose_verifiedCpi_callee_step`)**:
    Connects a declarative `VerifiedCpiHandler2` + `BoundCpiSpecExt` caller `h` with a
    `NamedCalleeContract B` — with `hTarget` scoped to ACTUAL `h.eval` outputs!
    Automatically extracts:
    1. `h.eval x slot = .ok (a, b, fs₁, fs₂)`,
    2. `BoundCpiTrace B.programId ...`, exact `IxBytes`, exact `t.cpiTrace`, and above-stack
       memory frame `∀ x, w.stackSp ≤ x → uPost.mem x = mid.mem x`,
    3. Real callee execution `B.dispatch ACC_MEM_LO cs = .ok () cs'` + writeback commitment,
    4. Registered `.committed` writeback mode `cpiModeOf uPost (call.inv uPost) = .committed`
       whenever `pubkeyToBytes B.programId ∈ w.linkedCalleeProgs`! -/
theorem compose_verifiedCpi_callee_step
    {ι α β : Type} {len : UInt64}
    (h : VerifiedCpiHandler2 ι len α β) (spec : BoundCpiSpecExt ι α β)
    (B : NamedCalleeContract)
    (hAfter : h.after = spec.toAfter) (bound : h.toCpiUpdate2.Bounded)
    {x : Query.Inputs ι} {p : Query.Cursor ι} {s w t : SvmState}
    {clock : SolanaM UInt64} {slot : UInt64}
    (packet : p.ix.len.toNat = x.ix.size)
    (reads : len.toNat ≤ x.ix.size → Query.Decodes len.toNat x p s)
    (time : clock s = .ok slot w)
    (hClockCpi : w.cpiHandler = B.cpiHandler)
    (hTarget : ∀ a b fs₁ fs₂,
      h.eval x slot = .ok (a, b, fs₁, fs₂) →
      let mid := Contract.writeWords (AccountView.dataPtr (p.slot h.second))
        (Contract.writeWords (AccountView.dataPtr (p.slot h.first)) w fs₁) fs₂
      spec.target.read mid p = B.programId)
    (hIxAl : ((spec.ixReserve + 7) &&& 0xfffffffffffffff8) = spec.ixReserve)
    (hIxFit : ∀ a b, (spec.data a slot b).byteLen ≤ spec.ixReserve.toNat)
    (hResAl : ((spec.reserve + 7) &&& 0xfffffffffffffff8) = spec.reserve)
    (hResFit : ∀ a b, 40 + 72 * (spec.entries a slot b).list.length ≤ spec.reserve.toNat)
    (hRoom : ∀ a b,
      STACK_MEM_LO.toNat + spec.ixReserve.toNat +
        (PdaSpecN.optReserve (spec.signer a slot b)).toNat + spec.reserve.toNat ≤ w.stackSp.toNat ∧
      w.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hHeaders : ∀ a b, ∀ e ∈ (spec.entries a slot b).list,
      ACC_MEM_LO.toNat ≤ (p.slot e.1).toNat ∧ (p.slot e.1).toNat + 88 ≤ 2 ^ 64)
    (hProgAbove : w.stackSp.toNat ≤ (p.slot spec.progSlot).keyPtr.toNat)
    (hProgNW : (p.slot spec.progSlot).keyPtr.toNat + 32 ≤ 2 ^ 64)
    (hRun : h.run clock p s = .ok () t) (plain : spec.passed = none := by rfl) :
    ∃ a b fs₁ fs₂ groups count sPre uPost cs cs',
      let mid := Contract.writeWords (AccountView.dataPtr (p.slot h.second))
        (Contract.writeWords (AccountView.dataPtr (p.slot h.first)) w fs₁) fs₂
      let ixBuf := mid.stackSp - spec.ixReserve
      let spAfter := ixBuf - PdaSpecN.optReserve (spec.signer a slot b)
      let call := callArgs (spAfter - spec.reserve)
        (toMetaEntries p (spec.entries a slot b).list)
        (toAccountViews p (spec.entries a slot b).list) groups count
      h.eval x slot = .ok (a, b, fs₁, fs₂) ∧
      BoundCpiTrace B.programId (p.slot spec.progSlot)
        ⟨ixBuf, UInt64.ofNat (spec.data a slot b).byteLen⟩
        (toMetaEntries p (spec.entries a slot b).list)
        (toAccountViews p (spec.entries a slot b).list)
        groups count sPre uPost t call ∧
      memReadBytes uPost.mem (call.inv uPost).dataPtr (spec.data a slot b).byteLen =
        (spec.data a slot b).toBytes ∧
      t.cpiTrace = w.cpiTrace ++ [call.inv uPost] ∧
      (∀ z, w.stackSp.toNat ≤ z.toNat → uPost.mem z = mid.mem z) ∧
      marshalCpiCalleeState B.programId uPost.mem (call.inv uPost) = some cs ∧
      B.dispatch ACC_MEM_LO cs = .ok () cs' ∧
      proposal call uPost = commitCpiCalleeWritable uPost.mem (call.inv uPost) cs' ∧
      (pubkeyToBytes B.programId ∈ w.linkedCalleeProgs →
        cpiModeOf uPost (call.inv uPost) = .committed) := by
  obtain ⟨a, b, fs₁, fs₂, groups, count, sPre, uPost, hEv, hTrace, hData, _, _, hTr,
      hUHand, hULink, hAbove⟩ :=
    DslBoundCpiExt.VerifiedCpiHandler2.only_invokes_bound_ext h spec hAfter bound packet reads time
      hIxAl hIxFit hResAl hResFit hRoom hHeaders hProgAbove hProgNW hRun plain
  have hTgt := hTarget a b fs₁ fs₂ hEv
  dsimp only at hTgt hTrace
  rw [hTgt] at hTrace
  have hUCpi : uPost.cpiHandler = B.cpiHandler := hUHand.trans hClockCpi
  obtain ⟨_, cs, cs', hMarshal, hDisp, hProp⟩ := B.boundTrace_runs_callee hTrace hUCpi
  have hMode := fun hReg => B.cpiModeOf_committed hTrace (hULink ▸ hReg)
  exact ⟨a, b, fs₁, fs₂, groups, count, sPre, uPost, cs, cs',
    hEv, hTrace, hData, hTr, hAbove, hMarshal, hDisp, hProp, hMode⟩

/-- **Audit-Promise Composed Step (`compose_verifiedCpi_callee_audit_step`)**:
    End-to-end lift from `VerifiedCpiHandler2` + `BoundCpiSpecExt` + `NamedCalleeContract` +
    `CalleeChainBridge` that GENUINELY CONSUMES `B.direct_preserves` and `B.direct_post` to
    derive `B.Inv cAfter` and `cAfter = cMid ∨ B.Post cMid cAfter`! -/
theorem compose_verifiedCpi_callee_audit_step
    {ι α β : Type} {len : UInt64}
    (h : VerifiedCpiHandler2 ι len α β) (spec : BoundCpiSpecExt ι α β)
    (B : NamedCalleeContract)
    (hAfter : h.after = spec.toAfter) (bound : h.toCpiUpdate2.Bounded)
    {x : Query.Inputs ι} {p : Query.Cursor ι} {s w t : SvmState}
    {clock : SolanaM UInt64} {slot : UInt64} {cMid cAfter : Chain}
    (packet : p.ix.len.toNat = x.ix.size)
    (reads : len.toNat ≤ x.ix.size → Query.Decodes len.toNat x p s)
    (time : clock s = .ok slot w)
    (hClockCpi : w.cpiHandler = B.cpiHandler)
    (hTarget : ∀ a b fs₁ fs₂,
      h.eval x slot = .ok (a, b, fs₁, fs₂) →
      let mid := Contract.writeWords (AccountView.dataPtr (p.slot h.second))
        (Contract.writeWords (AccountView.dataPtr (p.slot h.first)) w fs₁) fs₂
      spec.target.read mid p = B.programId)
    (hIxAl : ((spec.ixReserve + 7) &&& 0xfffffffffffffff8) = spec.ixReserve)
    (hIxFit : ∀ a b, (spec.data a slot b).byteLen ≤ spec.ixReserve.toNat)
    (hResAl : ((spec.reserve + 7) &&& 0xfffffffffffffff8) = spec.reserve)
    (hResFit : ∀ a b, 40 + 72 * (spec.entries a slot b).list.length ≤ spec.reserve.toNat)
    (hRoom : ∀ a b,
      STACK_MEM_LO.toNat + spec.ixReserve.toNat +
        (PdaSpecN.optReserve (spec.signer a slot b)).toNat + spec.reserve.toNat ≤ w.stackSp.toNat ∧
      w.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hHeaders : ∀ a b, ∀ e ∈ (spec.entries a slot b).list,
      ACC_MEM_LO.toNat ≤ (p.slot e.1).toNat ∧ (p.slot e.1).toNat + 88 ≤ 2 ^ 64)
    (hProgAbove : w.stackSp.toNat ≤ (p.slot spec.progSlot).keyPtr.toNat)
    (hProgNW : (p.slot spec.progSlot).keyPtr.toNat + 32 ≤ 2 ^ 64)
    (hRun : h.run clock p s = .ok () t) (plain : spec.passed = none := by rfl)
    (hInvBMid : B.Inv cMid)
    (hBridge : ∀ a b fs₁ fs₂ groups count sPre uPost cs cs',
      let mid := Contract.writeWords (AccountView.dataPtr (p.slot h.second))
        (Contract.writeWords (AccountView.dataPtr (p.slot h.first)) w fs₁) fs₂
      let ixBuf := mid.stackSp - spec.ixReserve
      let spAfter := ixBuf - PdaSpecN.optReserve (spec.signer a slot b)
      let call := callArgs (spAfter - spec.reserve)
        (toMetaEntries p (spec.entries a slot b).list)
        (toAccountViews p (spec.entries a slot b).list) groups count
      h.eval x slot = .ok (a, b, fs₁, fs₂) →
      BoundCpiTrace B.programId (p.slot spec.progSlot)
        ⟨ixBuf, UInt64.ofNat (spec.data a slot b).byteLen⟩
        (toMetaEntries p (spec.entries a slot b).list)
        (toAccountViews p (spec.entries a slot b).list)
        groups count sPre uPost t call →
      marshalCpiCalleeState B.programId uPost.mem (call.inv uPost) = some cs →
      B.dispatch ACC_MEM_LO cs = .ok () cs' →
      proposal call uPost = commitCpiCalleeWritable uPost.mem (call.inv uPost) cs' →
      CalleeChainBridge B cs cs' cMid cAfter) :
    B.Inv cAfter ∧ (cAfter = cMid ∨ B.Post cMid cAfter) := by
  obtain ⟨a, b, fs₁, fs₂, groups, count, sPre, uPost, cs, cs',
      hEv, hTrace, _, _, _, hMarshal, hDisp, hProp, _⟩ :=
    compose_verifiedCpi_callee_step h spec B hAfter bound packet reads time hClockCpi hTarget
      hIxAl hIxFit hResAl hResFit hRoom hHeaders hProgAbove hProgNW hRun plain
  exact B.lift_direct_post_of_dispatch hDisp
    (hBridge a b fs₁ fs₂ groups count sPre uPost cs cs' hEv hTrace hMarshal hDisp hProp) hInvBMid

/-- **Composed Caller × Callee `Chain` Step (`compose_caller_callee_chain_step`)**:
    Consumes `B.direct_preserves` and `B.direct_post` via `CalleeChainBridge` whenever
    `A.dispatch` succeeds (producing `B.Inv c'` and `B.Post c c'` automatically from Program B's
    Audit promise!), handles atomic revert on error, and frames all non-writable accounts! -/
theorem compose_caller_callee_chain_step
    (A : CallerAuditSpec) (B : NamedCalleeContract)
    (JointRel : Chain → Chain → Prop)
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hInvA : A.Inv c) (hInvB : B.Inv c)
    (hOk : ∀ sPost,
      A.dispatch ACC_MEM_LO
        (serializeTxWithLinkedCpi c metas signers ix A.programId B.cpiHandler B.linkedProgs) =
        .ok () sPost →
      let c' := commitTx c metas signers sPost
      A.Inv c' ∧ JointRel c c' ∧
      (c' = c ∨ ∃ cs cs', B.dispatch ACC_MEM_LO cs = .ok () cs' ∧
        CalleeChainBridge B cs cs' c c' ∧ (c' = c → B.Post c c'))) :
    ComposedChainStep A B JointRel c metas signers ix := by
  have hFrame : ∀ k, k ∉ writableKeys metas →
      (executeChainTxnWithLinkedCpi c A.programId A.dispatch metas signers ix
        B.cpiHandler B.linkedProgs).accts k = c.accts k :=
    fun k hk => executeChainTxnWithLinkedCpi_unchanged_of_not_writable c A.programId A.dispatch
      metas signers ix B.cpiHandler B.linkedProgs hk
  refine ⟨?_, ?_, ?_, hFrame⟩
  · exact executeChainTxnWithLinkedCpi_preserves hInvA (fun sPost hRun => (hOk sPost hRun).1)
  · exact executeChainTxnWithLinkedCpi_preserves hInvB fun sPost hRun => by
      rcases (hOk sPost hRun).2.2 with hEq | ⟨cs, cs', hDisp, hBr, _⟩
      · rw [hEq]
        exact hInvB
      · exact (B.lift_direct_post_of_dispatch hDisp hBr hInvB).1
  · unfold executeChainTxnWithLinkedCpi
    dsimp only
    cases hRun : A.dispatch ACC_MEM_LO
        (serializeTxWithLinkedCpi c metas signers ix A.programId B.cpiHandler B.linkedProgs) with
    | err _ _ => exact Or.inl rfl
    | ok u sPost =>
      cases u
      obtain ⟨_, hJoint, hB⟩ := hOk sPost hRun
      rcases hB with hEq | ⟨cs, cs', hDisp, hBr, hRefl⟩
      · exact Or.inl hEq
      · rcases (B.lift_direct_post_of_dispatch hDisp hBr hInvB).2 with hEq | hPost
        · exact Or.inr ⟨hRefl hEq, hJoint⟩
        · exact Or.inr ⟨hPost, hJoint⟩

/-! ### 5. Two-Program Interleaved Trace (`TwoProgStep` & `TwoProgReachable`) -/

/-- One atomic step of a two-program Solana system:
    - `callerCpi`: Program A executes with Program B linked (`B.cpiHandler`, `B.linkedProgs`),
    - `calleeDirect`: Program B executes a direct top-level transaction,
    - `tick`: arbitrary non-decreasing slot advance preserving all accounts.

    ONE INSTRUCTION PER TRANSACTION. For new promises use `Transactions`
    (`LeanSVM.Verify.Transaction`, `#185`). -/
inductive TwoProgStep (A : CallerAuditSpec) (B : NamedCalleeContract)
    (hCpiB : VerifyCpiHandler := defaultCpiHandler) : Chain → Chain → Prop where
  | callerCpi (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
      (hB : AgaveTxBounds c metas signers ix) :
      TwoProgStep A B hCpiB c
        (executeChainTxnWithLinkedCpi c A.programId A.dispatch metas signers ix
          B.cpiHandler B.linkedProgs)
  | calleeDirect (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
      (hB : AgaveTxBounds c metas signers ix) :
      TwoProgStep A B hCpiB c
        (executeChainTxnWithCpi c B.programId B.dispatch metas signers ix hCpiB)
  | tick {c c' : Chain}
      (hSlot : c.slot.toNat ≤ c'.slot.toNat)
      (hAccts : c'.accts = c.accts) :
      TwoProgStep A B hCpiB c c'

/-- Multi-step interleaved reachability trace for a two-program system `(A, B)`.

    ONE INSTRUCTION PER TRANSACTION. For new promises use `Transactions`
    (`LeanSVM.Verify.Transaction`, `#185`). -/
inductive TwoProgReachable (A : CallerAuditSpec) (B : NamedCalleeContract)
    (hCpiB : VerifyCpiHandler := defaultCpiHandler) : Chain → Chain → Prop where
  | refl (c : Chain) : TwoProgReachable A B hCpiB c c
  | step {c0 c1 c2 : Chain}
      (hTr : TwoProgReachable A B hCpiB c0 c1)
      (hS  : TwoProgStep A B hCpiB c1 c2) :
      TwoProgReachable A B hCpiB c0 c2

theorem TwoProgReachable.single {A : CallerAuditSpec} {B : NamedCalleeContract}
    {hCpiB : VerifyCpiHandler} {c0 c1 : Chain}
    (hS : TwoProgStep A B hCpiB c0 c1) :
    TwoProgReachable A B hCpiB c0 c1 :=
  .step (.refl c0) hS

theorem TwoProgReachable.trans {A : CallerAuditSpec} {B : NamedCalleeContract}
    {hCpiB : VerifyCpiHandler} {c0 c1 c2 : Chain}
    (h1 : TwoProgReachable A B hCpiB c0 c1)
    (h2 : TwoProgReachable A B hCpiB c1 c2) :
    TwoProgReachable A B hCpiB c0 c2 := by
  induction h2 with
  | refl => exact h1
  | step _ hS ih => exact .step ih hS

theorem twoProg_step_preserves_inv
    {A : CallerAuditSpec} {B : NamedCalleeContract} {hCpiB : VerifyCpiHandler}
    (hCallerOk : ∀ c metas signers ix sPost,
      AgaveTxBounds c metas signers ix →
      A.Inv c → B.Inv c →
      A.dispatch ACC_MEM_LO
        (serializeTxWithLinkedCpi c metas signers ix A.programId B.cpiHandler B.linkedProgs) =
        .ok () sPost →
      A.Inv (commitTx c metas signers sPost) ∧ B.Inv (commitTx c metas signers sPost))
    (hCalleePresA : ∀ c metas signers ix,
      AgaveTxBounds c metas signers ix →
      A.Inv c → B.Inv c →
      A.Inv (executeChainTxnWithCpi c B.programId B.dispatch metas signers ix hCpiB))
    {c c' : Chain} (hS : TwoProgStep A B hCpiB c c')
    (hInv : A.Inv c ∧ B.Inv c) :
    A.Inv c' ∧ B.Inv c' := by
  cases hS with
  | callerCpi metas signers ix hB =>
    exact executeChainTxnWithLinkedCpi_preserves (Inv := fun ch => A.Inv ch ∧ B.Inv ch) hInv
      (fun sPost hOk => hCallerOk c metas signers ix sPost hB hInv.1 hInv.2 hOk)
  | calleeDirect metas signers ix hB =>
    exact ⟨hCalleePresA c metas signers ix hB hInv.1 hInv.2,
      B.direct_preserves c metas signers ix hCpiB hB hInv.2⟩
  | tick hSlot hAccts =>
    exact ⟨A.tick_preserves _ _ hInv.1 hSlot hAccts,
      B.tick_preserves _ _ hInv.2 hSlot hAccts⟩

theorem twoProg_trace_preserves_inv
    {A : CallerAuditSpec} {B : NamedCalleeContract} {hCpiB : VerifyCpiHandler}
    (hCallerOk : ∀ c metas signers ix sPost,
      AgaveTxBounds c metas signers ix →
      A.Inv c → B.Inv c →
      A.dispatch ACC_MEM_LO
        (serializeTxWithLinkedCpi c metas signers ix A.programId B.cpiHandler B.linkedProgs) =
        .ok () sPost →
      A.Inv (commitTx c metas signers sPost) ∧ B.Inv (commitTx c metas signers sPost))
    (hCalleePresA : ∀ c metas signers ix,
      AgaveTxBounds c metas signers ix →
      A.Inv c → B.Inv c →
      A.Inv (executeChainTxnWithCpi c B.programId B.dispatch metas signers ix hCpiB))
    {c0 cN : Chain} (hTr : TwoProgReachable A B hCpiB c0 cN)
    (hInit : A.Inv c0 ∧ B.Inv c0) :
    A.Inv cN ∧ B.Inv cN := by
  induction hTr with
  | refl => exact hInit
  | step _ hS ih => exact twoProg_step_preserves_inv hCallerOk hCalleePresA hS ih

theorem twoProg_trace_preserves_joint
    {A : CallerAuditSpec} {B : NamedCalleeContract} {hCpiB : VerifyCpiHandler}
    {JointInv : Chain → Prop}
    (hCallerOk : ∀ c metas signers ix sPost,
      AgaveTxBounds c metas signers ix →
      JointInv c →
      A.dispatch ACC_MEM_LO
        (serializeTxWithLinkedCpi c metas signers ix A.programId B.cpiHandler B.linkedProgs) =
        .ok () sPost →
      JointInv (commitTx c metas signers sPost))
    (hCalleeOk : ∀ c metas signers ix sPost,
      AgaveTxBounds c metas signers ix →
      JointInv c →
      B.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix B.programId hCpiB) =
        .ok () sPost →
      JointInv (commitTx c metas signers sPost))
    (hTick : ∀ c c', JointInv c → c.slot.toNat ≤ c'.slot.toNat → c'.accts = c.accts → JointInv c')
    {c0 cN : Chain} (hTr : TwoProgReachable A B hCpiB c0 cN)
    (hInit : JointInv c0) :
    JointInv cN := by
  induction hTr with
  | refl => exact hInit
  | step _ hS ih =>
    cases hS with
    | callerCpi metas signers ix hB =>
      exact executeChainTxnWithLinkedCpi_preserves ih
        (fun sPost hOk => hCallerOk _ metas signers ix sPost hB ih hOk)
    | calleeDirect metas signers ix hB =>
      exact executeChainTxnWithCpi_preserves ih
        (fun sPost hOk => hCalleeOk _ metas signers ix sPost hB ih hOk)
    | tick hSlot hAccts =>
      exact hTick _ _ ih hSlot hAccts

/-! ### 6. Matcher / Op-23 Callee Contract Specialization (`NamedMatcherContract`) -/

/-- Named matcher / external-callee contract (e.g. Percolator Op 23 matcher):
    binds a matcher `programId`, `dispatch`, matcher account invariant `MatcherInv`, and
    quote/fill postcondition `MatcherPost` into a `NamedCalleeContract` registered for
    `.committed` writeback! -/
structure NamedMatcherContract where
  programId    : Pubkey
  dispatch     : Ptr → SolanaM Unit
  MatcherInv   : Chain → Prop
  MatcherPre   : Chain → List TxAccMeta → List Pubkey → ByteArray → Prop
  MatcherPost  : Chain → Chain → Prop
  direct_pres  :
    ∀ c metas signers ix hCpi,
      AgaveTxBounds c metas signers ix → MatcherInv c →
      MatcherInv (executeChainTxnWithCpi c programId dispatch metas signers ix hCpi)
  direct_post  :
    ∀ c metas signers ix hCpi,
      AgaveTxBounds c metas signers ix → MatcherInv c → MatcherPre c metas signers ix →
      let c' := executeChainTxnWithCpi c programId dispatch metas signers ix hCpi
      c' = c ∨ MatcherPost c c'
  tick_pres    :
    ∀ c c', MatcherInv c → c.slot.toNat ≤ c'.slot.toNat → c'.accts = c.accts → MatcherInv c'
  fallback     : VerifyCpiHandler := defaultCpiHandler
  linkedProgs  : List (List UInt8) := [pubkeyToBytes programId]

/-- Lift a `NamedMatcherContract` directly to a `NamedCalleeContract`. -/
def NamedMatcherContract.toNamedCallee (M : NamedMatcherContract) : NamedCalleeContract where
  programId := M.programId
  dispatch := M.dispatch
  Inv := M.MatcherInv
  Pre := M.MatcherPre
  Post := M.MatcherPost
  direct_preserves := M.direct_pres
  direct_post := M.direct_post
  tick_preserves := M.tick_pres
  fallback := M.fallback
  cpiHandler := calleeLinkedProgramCpiHandler M.programId M.dispatch M.fallback
  linkedEq := rfl
  linkedProgs := M.linkedProgs

end LeanSVM.Verify.DslCalleeComp

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslCalleeComp."
