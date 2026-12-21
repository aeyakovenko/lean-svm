import LeanSVM.Verify.DslBoundCpiExt
import LeanSVM.Verify.DslFootprintFrame
import LeanSVM.Verify.CalleeLink
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.DslCalleeComp

Deliverable for `lean-svm#128` Item `#3` — Named Callee Contracts & Two-Program Composition:
1. **`CalleeAuditSpec` & `NamedCalleeContract`**: pairs a callee program's `programId`,
   `dispatch : Ptr → SolanaM Unit`, ledger invariant `Inv : Chain → Prop`, and Audit promise
   (`Pre → Post` on `Chain`) with its real Agave-linked `VerifyCpiHandler`
   (`calleeLinkedProgramCpiHandler`).
2. **Automatic Callee Dispatch Extraction (`NamedCalleeContract.boundTrace_runs_callee`)**:
   directly bridges `BoundCpiTrace` (from `BoundCpiSpecExt` / `VerifiedCpiHandler2`) to
   `calleeLinkedCpiHandler_callee_ok` — proving the real callee `dispatch` ran on the marshaled
   callee state with ZERO hand-written memory-level `CoreAccepts` / `CoreClaimRewardCpi` /
   `CoreRely` glue!
3. **Caller × Callee Single-Step Composition (`compose_caller_callee_chain_step`,
   `compose_verifiedCpi_callee_step`)**: combines a caller `VerifiedCpiHandler2` +
   `BoundCpiSpecExt` with a `NamedCalleeContract` into ONE composed `Chain` step preserving
   BOTH caller & callee ledgers and framing all non-writable accounts.
4. **Two-Program Interleaved Trace (`TwoProgStep`, `TwoProgReachable`,
   `twoProg_trace_preserves_inv`, `twoProg_trace_preserves_joint`)**: any arbitrary interleaving
   of Program A (calling Program B via CPI), Program B (called directly), and slot ticks
   preserves the joint `(InvA ∧ InvB)` (and any cross-program `JointInv`) invariant!
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslCalleeComp

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslCpiBind LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslFootprintFrame

/-- `executeChainTxnWithCpi` preserves `Chain.slot` on both success and atomic revert. -/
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

/-! ### 1. `CalleeAuditSpec` & `NamedCalleeContract` -/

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
      Inv c →
      Inv (executeChainTxnWithCpi c programId dispatch metas signers ix hCpi)
  direct_post :
    ∀ c metas signers ix hCpi,
      Inv c → Pre c metas signers ix →
      let c' := executeChainTxnWithCpi c programId dispatch metas signers ix hCpi
      c' = c ∨ Post c c'
  tick_preserves :
    ∀ c c', Inv c → c.slot.toNat ≤ c'.slot.toNat → c'.accts = c.accts → Inv c'

/-- Named callee contract linking a `CalleeAuditSpec` to its real Agave-linked
    `VerifyCpiHandler` (`calleeLinkedProgramCpiHandler`). -/
structure NamedCalleeContract extends CalleeAuditSpec where
  fallback   : VerifyCpiHandler := defaultCpiHandler
  cpiHandler : VerifyCpiHandler :=
    calleeLinkedProgramCpiHandler programId dispatch fallback
  linkedEq   : cpiHandler = calleeLinkedProgramCpiHandler programId dispatch fallback := by rfl

/-- Construct a `NamedCalleeContract` canonically from a `CalleeAuditSpec` and fallback handler. -/
def NamedCalleeContract.ofSpec (spec : CalleeAuditSpec)
    (fallback : VerifyCpiHandler := defaultCpiHandler) : NamedCalleeContract where
  toCalleeAuditSpec := spec
  fallback := fallback
  cpiHandler := calleeLinkedProgramCpiHandler spec.programId spec.dispatch fallback
  linkedEq := rfl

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

/-- **Automatic Callee Dispatch Extraction (`NamedCalleeContract.boundTrace_runs_callee`)**:
    Given ANY `BoundCpiTrace` targeting `B.programId` (produced by `BoundCpiSpecExt` /
    `VerifiedCpiHandler2.only_invokes_bound_ext`) whose runtime handler is `B.cpiHandler`,
    proves automatically that `B.dispatch` actually executed on the marshaled callee state `cs`,
    yielding `cs'` and committing writable callee accounts back into `proposal call uPost`.
    Eliminates hand-written memory-level `CoreAccepts` / `CoreClaimRewardCpi` / `CoreRely` glue! -/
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

/-! ### 2. `CallerAuditSpec` & Caller × Callee Single-Step Composition -/

/-- Abstract Audit-level contract for a caller Solana program (Program A) that invokes a callee
    program (Program B) via CPI. -/
structure CallerAuditSpec where
  programId      : Pubkey
  dispatch       : Ptr → SolanaM Unit
  Inv            : Chain → Prop
  tick_preserves :
    ∀ c c', Inv c → c.slot.toNat ≤ c'.slot.toNat → c'.accts = c.accts → Inv c'

/-- Result of a single composed caller × callee `Chain` step (`A` calling `B` via `B.cpiHandler`). -/
structure ComposedChainStep (A : CallerAuditSpec) (B : NamedCalleeContract)
    (JointRel : Chain → Chain → Prop) (c : Chain) (metas : List TxAccMeta)
    (signers : List Pubkey) (ix : ByteArray) : Prop where
  invA      : A.Inv (executeChainTxnWithCpi c A.programId A.dispatch metas signers ix B.cpiHandler)
  invB      : B.Inv (executeChainTxnWithCpi c A.programId A.dispatch metas signers ix B.cpiHandler)
  postOrRev :
    let c' := executeChainTxnWithCpi c A.programId A.dispatch metas signers ix B.cpiHandler
    c' = c ∨ (B.Post c c' ∧ JointRel c c')
  frame     :
    ∀ k, k ∉ writableKeys metas →
      (executeChainTxnWithCpi c A.programId A.dispatch metas signers ix B.cpiHandler).accts k =
        c.accts k

/-- **Composed Caller × Callee `Chain` Step (`compose_caller_callee_chain_step`)**:
    Given Program A (`CallerAuditSpec`) invoking Program B (`NamedCalleeContract`) via
    `B.cpiHandler`, if every successful execution of `A.dispatch` preserves `A.Inv ∧ B.Inv` and
    establishes `B.Post ∧ JointRel`, then `executeChainTxnWithCpi` yields a single composed
    `Chain` step preserving BOTH ledgers, atomic revert on error, and automatic non-target
    account framing! -/
theorem compose_caller_callee_chain_step
    (A : CallerAuditSpec) (B : NamedCalleeContract)
    (JointRel : Chain → Chain → Prop)
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hInvA : A.Inv c) (hInvB : B.Inv c)
    (hOk : ∀ sPost,
      A.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix A.programId B.cpiHandler) =
        .ok () sPost →
      let c' := commitTx c metas signers sPost
      A.Inv c' ∧ B.Inv c' ∧ B.Post c c' ∧ JointRel c c') :
    ComposedChainStep A B JointRel c metas signers ix := by
  have hFrame : ∀ k, k ∉ writableKeys metas →
      (executeChainTxnWithCpi c A.programId A.dispatch metas signers ix B.cpiHandler).accts k =
        c.accts k :=
    fun k hk => executeChainTxnWithCpi_unchanged_of_not_writable c A.programId A.dispatch
      metas signers ix B.cpiHandler hk
  refine ⟨?_, ?_, ?_, hFrame⟩
  · exact executeChainTxnWithCpi_preserves hInvA (fun sPost hRun => (hOk sPost hRun).1)
  · exact executeChainTxnWithCpi_preserves hInvB (fun sPost hRun => (hOk sPost hRun).2.1)
  · unfold executeChainTxnWithCpi
    dsimp only
    cases hRun : A.dispatch ACC_MEM_LO
        (serializeTxWithCpi c metas signers ix A.programId B.cpiHandler) with
    | err _ _ => exact Or.inl rfl
    | ok u sPost =>
      cases u
      obtain ⟨_, _, hPostB, hJoint⟩ := hOk sPost hRun
      exact Or.inr ⟨hPostB, hJoint⟩

/-- **Bound-CPI Caller × Callee Composition (`compose_verifiedCpi_callee_step`)**:
    Directly connects a declarative `VerifiedCpiHandler2` + `BoundCpiSpecExt` caller `h`
    targeting `B.programId` (constant OR runtime stored-key `TargetKey.field`!) with a
    `NamedCalleeContract B`:
    Whenever `h.run clock p sPre = .ok () t`, AUTOMATICALLY extracts:
    1. The caller's `h.eval x slot = .ok (a, b, fs₁, fs₂)`,
    2. The exact `BoundCpiTrace` targeting `B.programId` and exact serialized `IxBytes`,
    3. The real callee execution `B.dispatch ACC_MEM_LO cs = .ok () cs'` on the marshaled state
       with `proposal call uPost = commitCpiCalleeWritable uPost.mem (call.inv uPost) cs'`! -/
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
    (hTarget : ∀ fs₁ fs₂,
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
    (hRun : h.run clock p s = .ok () t) :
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
      marshalCpiCalleeState B.programId uPost.mem (call.inv uPost) = some cs ∧
      B.dispatch ACC_MEM_LO cs = .ok () cs' ∧
      proposal call uPost = commitCpiCalleeWritable uPost.mem (call.inv uPost) cs' := by
  obtain ⟨a, b, fs₁, fs₂, groups, count, sPre, uPost, hEv, hTrace, hData, _, _, hUHand⟩ :=
    DslBoundCpiExt.VerifiedCpiHandler2.only_invokes_bound_ext h spec hAfter bound packet reads time
      hIxAl hIxFit hResAl hResFit hRoom hHeaders hProgAbove hProgNW hRun
  have hTgt := hTarget fs₁ fs₂
  dsimp only at hTgt hTrace
  rw [hTgt] at hTrace
  have hUCpi : uPost.cpiHandler = B.cpiHandler := hUHand.trans hClockCpi
  obtain ⟨_, cs, cs', hMarshal, hDisp, hProp⟩ := B.boundTrace_runs_callee hTrace hUCpi
  exact ⟨a, b, fs₁, fs₂, groups, count, sPre, uPost, cs, cs',
    hEv, hTrace, hData, hMarshal, hDisp, hProp⟩

/-! ### 3. Two-Program Interleaved Trace (`TwoProgStep` & `TwoProgReachable`) -/

/-- One atomic step of a two-program Solana system consisting of:
    - `callerCpi`: Program A executes a transaction with Program B linked as its CPI callee
      (`B.cpiHandler`),
    - `calleeDirect`: Program B executes a direct top-level transaction,
    - `tick`: arbitrary non-decreasing slot advance preserving all accounts. -/
inductive TwoProgStep (A : CallerAuditSpec) (B : NamedCalleeContract)
    (hCpiB : VerifyCpiHandler := defaultCpiHandler) : Chain → Chain → Prop where
  | callerCpi (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) :
      TwoProgStep A B hCpiB c
        (executeChainTxnWithCpi c A.programId A.dispatch metas signers ix B.cpiHandler)
  | calleeDirect (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) :
      TwoProgStep A B hCpiB c
        (executeChainTxnWithCpi c B.programId B.dispatch metas signers ix hCpiB)
  | tick {c c' : Chain}
      (hSlot : c.slot.toNat ≤ c'.slot.toNat)
      (hAccts : c'.accts = c.accts) :
      TwoProgStep A B hCpiB c c'

/-- Multi-step interleaved reachability trace for a two-program system `(A, B)`. -/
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

/-- **Single-Step Two-Program Invariant Preservation (`twoProg_step_preserves_inv`)**:
    `B.direct_preserves`, `A.tick_preserves`, and `B.tick_preserves` are discharged automatically
    from `A` and `B`! The user supplies only:
    1. `hCallerOk`: when `A.dispatch` succeeds (with `B.cpiHandler`), `A.Inv ∧ B.Inv` is preserved.
    2. `hCalleePresA`: when `B.dispatch` runs directly, `A.Inv` is preserved (e.g., by owner
       isolation / non-writable framing). -/
theorem twoProg_step_preserves_inv
    {A : CallerAuditSpec} {B : NamedCalleeContract} {hCpiB : VerifyCpiHandler}
    (hCallerOk : ∀ c metas signers ix sPost,
      A.Inv c → B.Inv c →
      A.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix A.programId B.cpiHandler) =
        .ok () sPost →
      A.Inv (commitTx c metas signers sPost) ∧ B.Inv (commitTx c metas signers sPost))
    (hCalleePresA : ∀ c metas signers ix,
      A.Inv c → B.Inv c →
      A.Inv (executeChainTxnWithCpi c B.programId B.dispatch metas signers ix hCpiB))
    {c c' : Chain} (hS : TwoProgStep A B hCpiB c c')
    (hInv : A.Inv c ∧ B.Inv c) :
    A.Inv c' ∧ B.Inv c' := by
  cases hS with
  | callerCpi metas signers ix =>
    exact executeChainTxnWithCpi_preserves (Inv := fun ch => A.Inv ch ∧ B.Inv ch) hInv
      (fun sPost hOk => hCallerOk c metas signers ix sPost hInv.1 hInv.2 hOk)
  | calleeDirect metas signers ix =>
    exact ⟨hCalleePresA c metas signers ix hInv.1 hInv.2,
      B.direct_preserves c metas signers ix hCpiB hInv.2⟩
  | tick hSlot hAccts =>
    exact ⟨A.tick_preserves _ _ hInv.1 hSlot hAccts,
      B.tick_preserves _ _ hInv.2 hSlot hAccts⟩

/-- **Two-Program Interleaved Trace Preservation (`twoProg_trace_preserves_inv`)**:
    Any arbitrary interleaving of Program A (calling Program B via CPI), Program B (direct),
    and slot ticks preserves the joint `(A.Inv ∧ B.Inv)` invariant! -/
theorem twoProg_trace_preserves_inv
    {A : CallerAuditSpec} {B : NamedCalleeContract} {hCpiB : VerifyCpiHandler}
    (hCallerOk : ∀ c metas signers ix sPost,
      A.Inv c → B.Inv c →
      A.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix A.programId B.cpiHandler) =
        .ok () sPost →
      A.Inv (commitTx c metas signers sPost) ∧ B.Inv (commitTx c metas signers sPost))
    (hCalleePresA : ∀ c metas signers ix,
      A.Inv c → B.Inv c →
      A.Inv (executeChainTxnWithCpi c B.programId B.dispatch metas signers ix hCpiB))
    {c0 cN : Chain} (hTr : TwoProgReachable A B hCpiB c0 cN)
    (hInit : A.Inv c0 ∧ B.Inv c0) :
    A.Inv cN ∧ B.Inv cN := by
  induction hTr with
  | refl => exact hInit
  | step _ hS ih => exact twoProg_step_preserves_inv hCallerOk hCalleePresA hS ih

/-- **General Joint-Invariant Trace Preservation (`twoProg_trace_preserves_joint`)**:
    Preserves an arbitrary cross-program invariant `JointInv : Chain → Prop` (including
    cross-ledger inequalities like `caller.claimed ≤ callee.deposited` or matcher quote bounds)
    across any `TwoProgReachable` interleaving! -/
theorem twoProg_trace_preserves_joint
    {A : CallerAuditSpec} {B : NamedCalleeContract} {hCpiB : VerifyCpiHandler}
    {JointInv : Chain → Prop}
    (hCallerOk : ∀ c metas signers ix sPost,
      JointInv c →
      A.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix A.programId B.cpiHandler) =
        .ok () sPost →
      JointInv (commitTx c metas signers sPost))
    (hCalleeOk : ∀ c metas signers ix sPost,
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
    | callerCpi metas signers ix =>
      exact executeChainTxnWithCpi_preserves ih (fun sPost hOk => hCallerOk _ metas signers ix sPost ih hOk)
    | calleeDirect metas signers ix =>
      exact executeChainTxnWithCpi_preserves ih (fun sPost hOk => hCalleeOk _ metas signers ix sPost ih hOk)
    | tick hSlot hAccts =>
      exact hTick _ _ ih hSlot hAccts

/-! ### 4. Matcher / Op-23 Callee Contract Specialization (`NamedMatcherContract`) -/

/-- Named matcher / external-callee contract (e.g. Percolator Op 23 matcher):
    binds a matcher `programId`, `dispatch`, matcher account invariant `MatcherInv`, and
    quote/fill postcondition `MatcherPost` into a `NamedCalleeContract` ready for direct
    composition with `BoundCpiSpecExt` (runtime stored-key target + unsigned/signed CPI +
    declarative `IxBytes`)! -/
structure NamedMatcherContract where
  programId    : Pubkey
  dispatch     : Ptr → SolanaM Unit
  MatcherInv   : Chain → Prop
  MatcherPre   : Chain → List TxAccMeta → List Pubkey → ByteArray → Prop
  MatcherPost  : Chain → Chain → Prop
  direct_pres  :
    ∀ c metas signers ix hCpi,
      MatcherInv c →
      MatcherInv (executeChainTxnWithCpi c programId dispatch metas signers ix hCpi)
  direct_post  :
    ∀ c metas signers ix hCpi,
      MatcherInv c → MatcherPre c metas signers ix →
      let c' := executeChainTxnWithCpi c programId dispatch metas signers ix hCpi
      c' = c ∨ MatcherPost c c'
  tick_pres    :
    ∀ c c', MatcherInv c → c.slot.toNat ≤ c'.slot.toNat → c'.accts = c.accts → MatcherInv c'
  fallback     : VerifyCpiHandler := defaultCpiHandler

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

end LeanSVM.Verify.DslCalleeComp

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslCalleeComp."
