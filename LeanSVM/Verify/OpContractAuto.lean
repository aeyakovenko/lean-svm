/- LeanSVM.Verify.OpContractAuto — Opcode specs, trace lifting (`TxStep`/`MultiProgTxStep`/
   `MultiProgSim`/`dispatch_inv`/`dispatch_frame`/`refines_star`/`refines_stutter`/
   `multiProg_refines_star`/`multiProg_preserves_inv`), linked CPI (`CalleeTxView`/`LinkedCpiSpec`/
   `ComposedLinkedTxStep`/`composeLinkedStep`), exit lifts (`opContractFwd_exitTrace`..), and witnesses. -/
import LeanSVM.Verify.CpiChainStepAuto
import LeanSVM.Verify.ConstructiveTokenOpsAuto
import LeanSVM.Verify.CalleeLinkDepth
import LeanSVM.Verify.LinkedCpiAuto
set_option autoImplicit false
namespace LeanSVM.Verify.OpContractAuto
open LeanSVM LeanSVM.Verify LinkedCpiAuto CpiInvokeAuto CpiChainStepAuto CalleeLinkDepth ConstructiveChainAuto
open ConstructiveExitAuto ConstructiveTokenOpsAuto TxCommitFrame TxCommitAuto AccountFrameAuto

/-! ### 1. Opcode contracts -/
def executeChainTxnWithLinkedCpi (c : Chain) (progId : Pubkey) (prog : SvmProgram) (ms : List TxAccMeta)
    (sg : List Pubkey) (ix : ByteArray) (hCpi : VerifyCpiHandler) (linked : List (List UInt8)) : Chain :=
  match prog ACC_MEM_LO (serializeTxWithLinkedCpi c ms sg ix progId hCpi linked) with
  | .ok () t => commitTx c ms sg t | .err _ _ => c
abbrev TxPred := Chain → List TxAccMeta → List Pubkey → ByteArray → VerifyCpiHandler → List (List UInt8) → Prop
/-- Backward contract of opcode `op`: committed runs obey `Spec` (carrying per-field frames) and touch `Foot`. -/
structure OpContract (progId : Pubkey) (dispatch : SvmProgram) (op : UInt8) where
  Enabled : TxPred
  Spec : Chain → List TxAccMeta → List Pubkey → ByteArray → VerifyCpiHandler → List (List UInt8) → Chain → Prop
  Foot : List TxAccMeta → Pubkey → Prop
  sound : ∀ {c ms sg ix hCpi linked t}, AgaveTxBounds c ms sg ix → byteArrayRead ix 0 = op →
    dispatch ACC_MEM_LO (serializeTxWithLinkedCpi c ms sg ix progId hCpi linked) = .ok () t →
    Spec c ms sg ix hCpi linked (commitTx c ms sg t)
  frame : ∀ {c ms sg ix hCpi linked t}, AgaveTxBounds c ms sg ix → byteArrayRead ix 0 = op →
    dispatch ACC_MEM_LO (serializeTxWithLinkedCpi c ms sg ix progId hCpi linked) = .ok () t →
    ∀ k, ¬ Foot ms k →
      (metaIsWritable ms k = true → (c.acctOrEmpty k).lamports ≠ 0 ∨ c.acctOrEmpty k = emptyChainAcct k) →
      (commitTx c ms sg t).acctOrEmpty k = c.acctOrEmpty k
structure OpContractFwd (progId : Pubkey) (dispatch : SvmProgram) (op : UInt8) extends
    OpContract progId dispatch op where
  complete : ∀ {c ms sg ix hCpi linked}, AgaveTxBounds c ms sg ix → byteArrayRead ix 0 = op →
    Enabled c ms sg ix hCpi linked →
    ∃ t, dispatch ACC_MEM_LO (serializeTxWithLinkedCpi c ms sg ix progId hCpi linked) = .ok () t
variable {progId pid : Pubkey} {dispatch : SvmProgram} {op : UInt8} {c c' : Chain} {ms : List TxAccMeta}
  {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {linked : List (List UInt8)} {t : SvmState}
theorem OpContractFwd.forward (F : OpContractFwd progId dispatch op) (bounds : AgaveTxBounds c ms sg ix)
    (hOp : byteArrayRead ix 0 = op) (enabled : F.Enabled c ms sg ix hCpi linked) :
    ∃ t, dispatch ACC_MEM_LO (serializeTxWithLinkedCpi c ms sg ix progId hCpi linked) = .ok () t ∧
      executeChainTxnWithLinkedCpi c progId dispatch ms sg ix hCpi linked = commitTx c ms sg t ∧
      F.Spec c ms sg ix hCpi linked (commitTx c ms sg t) ∧
      ∀ k, ¬ F.Foot ms k →
        (metaIsWritable ms k = true → (c.acctOrEmpty k).lamports ≠ 0 ∨ c.acctOrEmpty k = emptyChainAcct k) →
        (commitTx c ms sg t).acctOrEmpty k = c.acctOrEmpty k :=
  have ⟨t, r⟩ := F.complete bounds hOp enabled
  ⟨t, r, by simp only [executeChainTxnWithLinkedCpi, r], F.sound bounds hOp r, F.frame bounds hOp r⟩

/-! ### 2. Whole-trace lifting -/
inductive TxStep (progId : Pubkey) (dispatch : SvmProgram) (Adm : TxPred) : Chain → Chain → Prop where
  | tx c ms sg ix hCpi linked (bounds : AgaveTxBounds c ms sg ix) (adm : Adm c ms sg ix hCpi linked) :
      TxStep progId dispatch Adm c (executeChainTxnWithLinkedCpi c progId dispatch ms sg ix hCpi linked)
def Stutter {α : Type} (AStep : α → α → Prop) (a a' : α) : Prop := a' = a ∨ AStep a a'
def Committed (K : ∀ op, OpContract progId dispatch op) (Adm : TxPred) (x y : Chain) : Prop :=
  ∃ ms sg ix hCpi linked, Adm x ms sg ix hCpi linked ∧ (K (byteArrayRead ix 0)).Spec x ms sg ix hCpi linked y ∧
    ∀ k, ¬ (K (byteArrayRead ix 0)).Foot ms k →
      (metaIsWritable ms k = true → (x.acctOrEmpty k).lamports ≠ 0 ∨ x.acctOrEmpty k = emptyChainAcct k) →
      y.acctOrEmpty k = x.acctOrEmpty k
variable {Adm : TxPred} (K : ∀ op, OpContract progId dispatch op)
theorem TxStep.committed (step : TxStep progId dispatch Adm c c') : c' = c ∨ Committed K Adm c c' := by
  cases step with | tx ms sg ix hCpi linked bounds adm =>
    unfold executeChainTxnWithLinkedCpi
    split
    · next r => exact .inr ⟨_, _, _, _, _, adm, (K _).sound bounds rfl r, (K _).frame bounds rfl r⟩
    · exact .inl rfl
theorem OpContract.dispatch_inv {Inv : Chain → Prop} (pres : ∀ x y, Committed K Adm x y → Inv x → Inv y)
    (trace : Star (TxStep progId dispatch Adm) c c') (start : Inv c) : Inv c' := by
  induction trace with | refl => exact start | snoc _ s ih => exact (s.committed K).elim (· ▸ ih) (pres _ _ · ih)
theorem OpContract.dispatch_frame {k : Pubkey} (trace : Star (TxStep progId dispatch Adm) c c')
    (clean : ∀ x ms sg ix hCpi linked, Adm x ms sg ix hCpi linked → ¬ (K (byteArrayRead ix 0)).Foot ms k)
    (live : ((c.acctOrEmpty k).lamports ≠ 0 ∨ c.acctOrEmpty k = emptyChainAcct k) ∨
      ∀ x ms sg ix hCpi linked, Adm x ms sg ix hCpi linked → metaIsWritable ms k = false) :
    c'.acctOrEmpty k = c.acctOrEmpty k :=
  OpContract.dispatch_inv K (Inv := fun y => y.acctOrEmpty k = c.acctOrEmpty k)
    (fun _ _ ⟨_, _, _, _, _, adm, _, fr⟩ inv =>
      (fr k (clean _ _ _ _ _ _ adm) fun hw => live.elim (inv.symm ▸ ·)
        (fun ro => Bool.noConfusion ((ro _ _ _ _ _ _ adm).symm.trans hw))).trans inv) trace rfl
/-- Multi-program transaction step indexed by `ι` dispatching `(progId i, dispatch i)` with admission `Adm i`. -/
inductive MultiProgTxStep {ι : Type} (progId : ι → Pubkey) (dispatch : ι → SvmProgram)
    (Adm : ι → TxPred) : Chain → Chain → Prop where
  | step (i : ι) {c c' : Chain} :
      TxStep (progId i) (dispatch i) (Adm i) c c' → MultiProgTxStep progId dispatch Adm c c'
/-- Shared simulation premise for lifting `OpContract` families over `MultiProgTxStep` traces. -/
abbrev MultiProgSim {ι Abs : Type} {progId : ι → Pubkey} {dispatch : ι → SvmProgram}
    (Adm : ι → TxPred) (K : ∀ i op, OpContract (progId i) (dispatch i) op)
    (R : Chain → Abs → Prop) (AStep : Abs → Abs → Prop) : Prop :=
  ∀ i x ms sg ix hCpi linked y a, Adm i x ms sg ix hCpi linked → R x a →
    (K i (byteArrayRead ix 0)).Spec x ms sg ix hCpi linked y →
    (∀ k, ¬ (K i (byteArrayRead ix 0)).Foot ms k →
      (metaIsWritable ms k = true → (x.acctOrEmpty k).lamports ≠ 0 ∨ x.acctOrEmpty k = emptyChainAcct k) →
      y.acctOrEmpty k = x.acctOrEmpty k) →
    ∃ a', R y a' ∧ Star AStep a a'
theorem multiProg_refines_star {ι Abs : Type} {progId : ι → Pubkey} {dispatch : ι → SvmProgram}
    {Adm : ι → TxPred} (K : ∀ i op, OpContract (progId i) (dispatch i) op)
    {R : Chain → Abs → Prop} {AStep : Abs → Abs → Prop} (sim : MultiProgSim Adm K R AStep)
    {c c' : Chain} (trace : Star (MultiProgTxStep progId dispatch Adm) c c') {a : Abs} (start : R c a) :
    ∃ a', R c' a' ∧ Star AStep a a' := by
  induction trace with
  | refl => exact ⟨a, start, .refl a⟩
  | snoc _ s ih =>
    obtain ⟨b, rel, path⟩ := ih
    obtain ⟨i, st⟩ := s
    obtain ⟨b', rel', seg⟩ := (st.committed (K i)).elim (fun e => e ▸ ⟨b, rel, .refl b⟩)
      fun ⟨ms, sg, ix, hCpi, linked, adm, sp, fr⟩ => sim i _ ms sg ix hCpi linked _ b adm rel sp fr
    exact ⟨b', rel', path.trans seg⟩
theorem multiProg_preserves_inv {ι Abs : Type} {progId : ι → Pubkey} {dispatch : ι → SvmProgram}
    {Adm : ι → TxPred} (K : ∀ i op, OpContract (progId i) (dispatch i) op)
    {R : Chain → Abs → Prop} {AStep : Abs → Abs → Prop} {GlobalInv : Abs → Prop}
    (sim : MultiProgSim Adm K R AStep) (pres : ∀ a a', GlobalInv a → AStep a a' → GlobalInv a')
    {c c' : Chain} (trace : Star (MultiProgTxStep progId dispatch Adm) c c') {a : Abs}
    (start : R c a) (inv : GlobalInv a) : ∃ a', R c' a' ∧ GlobalInv a' ∧ Star AStep a a' := by
  obtain ⟨a', rel, path⟩ := multiProg_refines_star K sim trace start
  have hInv : ∀ {x y}, Star AStep x y → GlobalInv x → GlobalInv y := fun p h => by
    induction p with | refl => exact h | snoc _ s ih => exact pres _ _ ih s
  exact ⟨a', rel, hInv path inv, path⟩
theorem OpContract.refines_star {α : Type} {R : Chain → α → Prop} {AStep : α → α → Prop}
    (sim : ∀ x ms sg ix hCpi linked y a, Adm x ms sg ix hCpi linked → R x a →
      (K (byteArrayRead ix 0)).Spec x ms sg ix hCpi linked y →
      (∀ k, ¬ (K (byteArrayRead ix 0)).Foot ms k →
        (metaIsWritable ms k = true → (x.acctOrEmpty k).lamports ≠ 0 ∨ x.acctOrEmpty k = emptyChainAcct k) →
        y.acctOrEmpty k = x.acctOrEmpty k) →
      ∃ a', R y a' ∧ Star AStep a a')
    (trace : Star (TxStep progId dispatch Adm) c c') {a : α} (start : R c a) :
    ∃ a', R c' a' ∧ Star AStep a a' :=
  multiProg_refines_star (ι := Unit) (fun _ => K) (fun _ => sim) (by
    induction trace with | refl => exact .refl _ | snoc _ s ih => exact ih.snoc (.step () s)) start
theorem OpContract.refines_stutter {α : Type} {R : Chain → α → Prop} {AStep : α → α → Prop}
    (sim : ∀ x y a, Committed K Adm x y → R x a → ∃ a', R y a' ∧ Stutter AStep a a')
    (trace : Star (TxStep progId dispatch Adm) c c') {a : α} (start : R c a) :
    ∃ a', R c' a' ∧ Star (Stutter AStep) a a' :=
  OpContract.refines_star K (fun x ms sg ix hCpi linked y a adm rel sp fr =>
    let ⟨a', rel', mv⟩ := sim x y a ⟨ms, sg, ix, hCpi, linked, adm, sp, fr⟩ rel
    ⟨a', rel', Star.single mv⟩) trace start
theorem OpContractFwd.txStep (F : OpContractFwd progId dispatch op) (bounds : AgaveTxBounds c ms sg ix)
    (hOp : byteArrayRead ix 0 = op) (adm : Adm c ms sg ix hCpi linked) (enabled : F.Enabled c ms sg ix hCpi linked) :
    ∃ t, dispatch ACC_MEM_LO (serializeTxWithLinkedCpi c ms sg ix progId hCpi linked) = .ok () t ∧
      TxStep progId dispatch Adm c (commitTx c ms sg t) ∧ F.Spec c ms sg ix hCpi linked (commitTx c ms sg t) ∧
      ∀ k, ¬ F.Foot ms k →
        (metaIsWritable ms k = true → (c.acctOrEmpty k).lamports ≠ 0 ∨ c.acctOrEmpty k = emptyChainAcct k) →
        (commitTx c ms sg t).acctOrEmpty k = c.acctOrEmpty k :=
  let ⟨t, r, ex, sp, fr⟩ := F.forward bounds hOp enabled
  ⟨t, r, ex ▸ .tx c ms sg ix hCpi linked bounds adm, sp, fr⟩

/-! ### 3. Linked CPI composition -/
abbrev calleeTx (m : Memory) (i : CpiInvocation) (p : Pubkey) (h : VerifyCpiHandler) (l : List (List UInt8)) :=
  serializeTxWithLinkedCpi (calleeViewChain m i) (calleeViewMetas m i) (calleeViewSigners m i) (calleeViewIx m i) p h l
abbrev calleeCommit (m : Memory) (i : CpiInvocation) (t : SvmState) :=
  commitTx (calleeViewChain m i) (calleeViewMetas m i) (calleeViewSigners m i) t
/-- **Representation relation**: CPI callee frame `s` represents top-level tx `(c, ms, sg, ix)` of `pid`. -/
structure CalleeTxView (pid : Pubkey) (s : SvmState) (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) : Prop where
  bounds : AgaveTxBounds c ms sg ix
  state : eraseCpiFrame s = serializeTxWithLinkedCpi c ms sg ix pid s.cpiHandler s.linkedCalleeProgs
theorem CalleeTxView.of_marshal {mem : Memory} {inv : CpiInvocation} {innerCpi : VerifyCpiHandler}
    {linkedProgs : List (List UInt8)} {innerRet : Memory → CpiInvocation → Option (List UInt8 × List UInt8)}
    {s : SvmState} (h : marshalCpiCalleeStateWith pid mem inv innerCpi linkedProgs innerRet = some s) :
    CalleeTxView pid s (calleeViewChain mem inv) (calleeViewMetas mem inv) (calleeViewSigners mem inv)
      (calleeViewIx mem inv) := ⟨(marshalCpiCalleeStateWith_view h).1, (marshalCpiCalleeStateWith_view h).2⟩
theorem CalleeTxView.mem {s : SvmState} (v : CalleeTxView pid s c ms sg ix) :
    s.mem = (serializeTx c ms sg ix pid).mem :=
  (congrArg SvmState.mem v.state).trans (serializeTxWithLinkedCpi_mem c ms sg ix pid _ _)
def Unsigned (C : CalleeContract) (caller : Pubkey) (mem : Memory) (inv : CpiInvocation) : Prop :=
  isProgInv C.programId mem inv ∧ inv.callerProgramId = pubkeyToBytes caller ∧ inv.seedsLen = 0 ∧ C.Pre mem inv
def CalleeFrame (C : CalleeContract) (Admit : Memory → CpiInvocation → Prop) (mem : Memory) (inv : CpiInvocation)
    (s : SvmState) : Prop :=
  Admit mem inv ∧ ∃ nested linked ret, marshalCpiCalleeStateWith C.programId mem inv nested linked ret = some s
variable {C : CalleeContract} {caller : Pubkey} {callee : SvmProgram} {α β : Type} {mem : Memory}
  {inv : CpiInvocation} {Admit : Memory → CpiInvocation → Prop} {s : SvmState}
structure LinkedCpiSpec (C : CalleeContract) (Admit : Memory → CpiInvocation → Prop) (callee : SvmProgram)
    (op : UInt8) (K : OpContract C.programId callee op) : Prop where
  target : ∀ {mem inv}, Admit mem inv → isProgInv C.programId mem inv
  opcode : ∀ {mem inv}, Admit mem inv → byteArrayRead (calleeViewIx mem inv) 0 = op
  sim : ∀ {mem inv s t}, CalleeFrame C Admit mem inv s → callee ACC_MEM_LO s = .ok () t → ∃ sPost, sPost.mem = t.mem ∧
    callee ACC_MEM_LO (calleeTx mem inv C.programId s.cpiHandler s.linkedCalleeProgs) = .ok () sPost
  wire : ∀ {mem inv s t sPost}, CalleeFrame C Admit mem inv s → sPost.mem = t.mem →
    K.Spec (calleeViewChain mem inv) (calleeViewMetas mem inv) (calleeViewSigners mem inv) (calleeViewIx mem inv)
      s.cpiHandler s.linkedCalleeProgs (calleeCommit mem inv sPost) →
    (∀ k, ¬ K.Foot (calleeViewMetas mem inv) k →
      (metaIsWritable (calleeViewMetas mem inv) k = true →
        ((calleeViewChain mem inv).acctOrEmpty k).lamports ≠ 0 ∨
        (calleeViewChain mem inv).acctOrEmpty k = emptyChainAcct k) →
      (calleeCommit mem inv sPost).acctOrEmpty k = (calleeViewChain mem inv).acctOrEmpty k) →
    C.Effect mem (commitCpiCalleeWritable mem inv t) inv
theorem LinkedCpiSpec.effect {K : OpContract C.programId callee op} (L : LinkedCpiSpec C Admit callee op K)
    (frame : CalleeFrame C Admit mem inv s) (run : callee ACC_MEM_LO s = .ok () t) :
    C.Effect mem (commitCpiCalleeWritable mem inv t) inv :=
  let ⟨_, _, _, m⟩ := frame.2
  let ⟨_, same, top⟩ := L.sim frame run
  L.wire frame same (K.sound (CalleeTxView.of_marshal m).bounds (L.opcode frame.1) top)
    (K.frame (CalleeTxView.of_marshal m).bounds (L.opcode frame.1) top)
theorem LinkedCpiSpec.contract {K : OpContract C.programId callee op} (L : LinkedCpiSpec C Admit callee op K)
    (fallback : VerifyCpiHandler) : CpiContract (calleeLinkedProgramCpiHandler C.programId callee fallback)
    Admit C.Effect := fun _ _ _ ok adm =>
  let ⟨_, _, m, _, run, eq⟩ := calleeLinkedProgramCpiHandler_callee_ok _ _ _ _ _ _ (L.target adm) ok
  eq ▸ L.effect ⟨adm, _, _, _, m⟩ run
theorem LinkedCpiSpec.depthContract {K : OpContract C.programId callee op} (L : LinkedCpiSpec C Admit callee op K)
    {reg : ProgramRegistry} (registered : reg C.programId = some callee) (d : Nat) (fallback : VerifyCpiHandler)
    (stack : List Pubkey) (linked : List (List UInt8)) :
    CpiContract (depthCpiHandler reg (d + 1) fallback stack linked) Admit C.Effect := fun mem inv _ ok adm =>
  let key : memReadPubkey mem inv.progKeyPtr = C.programId :=
    (isProgInv_iff_readPubkey C.programId { mem := mem } inv).mp (L.target adm)
  let ⟨_, _, _, m, run, eq, _⟩ :=
    depthCpiHandler_callee_ok reg d fallback stack linked mem _ inv callee (key ▸ registered) ok
  eq ▸ L.effect ⟨adm, _, _, _, key ▸ m⟩ run
section LinkedComposition
variable {n budget k₁ k₃ : Nat} {dirty d₁ d₂ d₃ : List Nat} {b : TxSlotBundle c ms sg ix caller n}
  {handler : VerifyCpiHandler} {entry : SvmProgram} {finish t : SvmState}
  {Rel : Chain → Chain → Prop} {JointInv : Chain → Prop}
/-- Linked counterpart of `ComposedTxStep` supporting arbitrary `linkedCalleeProgs` (`.committed` writeback). -/
structure ComposedLinkedTxStep (b : TxSlotBundle c ms sg ix caller n) (handler : VerifyCpiHandler)
    (linked : List (List UInt8)) (entry : SvmProgram) (dirty : List Nat) (budget : Nat) (finish : SvmState)
    (c' : Chain) (Rel : Chain → Chain → Prop) (JointInv : Chain → Prop) : Prop where
  run : entry ACC_MEM_LO (serializeTxWithLinkedCpi c ms sg ix caller handler linked) = .ok () finish
  executed : executeChainTxnWithLinkedCpi c caller entry ms sg ix handler linked = c'
  committed : c' = commitTx c ms sg finish
  frame : StepFrame (b.inDirtySlots dirty) budget (serializeTxWithLinkedCpi c ms sg ix caller handler linked) finish
  accounts : CommittedAccounts b dirty finish c'
  relation : Rel c c'
  invariant : JointInv c → JointInv c'
theorem composedTxStep_toLinked (step : ComposedTxStep b handler entry dirty budget finish c' Rel JointInv) :
    ComposedLinkedTxStep b handler [] entry dirty budget finish c' Rel JointInv :=
  ⟨step.run, by simp only [executeChainTxnWithLinkedCpi, show entry ACC_MEM_LO
    (serializeTxWithLinkedCpi c ms sg ix caller handler []) = .ok () finish from step.run, step.committed],
    step.committed, step.frame, step.accounts, step.relation, step.invariant⟩
theorem composedLinkedTxStep_opSpec {linked : List (List UInt8)}
    (step : ComposedLinkedTxStep b handler linked entry dirty budget finish c' Rel JointInv) {opA : UInt8}
    (A : OpContract caller entry opA) (hOp : byteArrayRead ix 0 = opA) : A.Spec c ms sg ix handler linked c' ∧
    ∀ k, ¬ A.Foot ms k →
      (metaIsWritable ms k = true → (c.acctOrEmpty k).lamports ≠ 0 ∨ c.acctOrEmpty k = emptyChainAcct k) →
      c'.acctOrEmpty k = c.acctOrEmpty k :=
  step.committed ▸ ⟨A.sound b.hB hOp step.run, A.frame b.hB hOp step.run⟩
theorem composedTxStep_opSpec (step : ComposedTxStep b handler entry dirty budget finish c' Rel JointInv)
    {opA : UInt8} (A : OpContract caller entry opA) (hOp : byteArrayRead ix 0 = opA) :
    A.Spec c ms sg ix handler [] c' ∧
    ∀ k, ¬ A.Foot ms k →
      (metaIsWritable ms k = true → (c.acctOrEmpty k).lamports ≠ 0 ∨ c.acctOrEmpty k = emptyChainAcct k) →
      c'.acctOrEmpty k = c.acctOrEmpty k :=
  composedLinkedTxStep_opSpec (composedTxStep_toLinked step) A hOp
theorem cpiModeOf_committed {pid : Pubkey} {s : SvmState} {inv : CpiInvocation} (prog : isProgInv pid s.mem inv)
    (mem : pubkeyToBytes pid ∈ s.linkedCalleeProgs) : cpiModeOf s inv = .committed := by
  simp [cpiModeOf, (memReadBytes_32_eq_pubkeyToBytes_mem ..).trans
    (congrArg pubkeyToBytes ((isProgInv_iff_readPubkey pid s inv).mp prog)), mem]
theorem marshal_linkedCalleeProgs {call : CpiCallArgs} {program : AccountView} {ixS : ByteSlice}
    {es : List MetaEntry} {vs : List AccountView} {s u : SvmState}
    (h : marshal call program ixS es vs s = .ok () u) : u.linkedCalleeProgs = s.linkedCalleeProgs :=
  ((SwapCpiFree.bind (SwapCpiFree.writeInfosList call.infosPtr vs) fun _ => SwapCpiFree.bind
    (SwapCpiFree.writeMetasList (call.ixPtr + 40) es) fun _ => SwapCpiFree.writeInstruction call.ixPtr program.keyPtr
      (call.ixPtr + 40) (UInt64.ofNat es.length) ixS.ptr ixS.len).preserves_cfg h).2
theorem unsigned_of_wire {call : CpiCallArgs} {s u : SvmState} {program : AccountView} {ixS : ByteSlice}
    {es : List MetaEntry} {vs : List AccountView} (wire : CpiInvokeSpec s u call program ixS es vs)
    (progH : AccountHeader program) (room : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (target : accKey s program = C.programId) (sender : s.callerProgramId = pubkeyToBytes caller)
    (unsigned : call.seedsLen = 0) (pre : C.Pre u.mem (call.inv u)) : Unsigned C caller u.mem (call.inv u) :=
  have k := (wire.programKey progH room).trans target
  ⟨⟨congrArg Pubkey.w0 k, congrArg Pubkey.w1 k, congrArg Pubkey.w2 k, congrArg Pubkey.w3 k⟩,
    wire.caller.trans sender, unsigned, pre⟩
theorem composeLinkedStep {linked : List (List UInt8)} {Admit : Memory → CpiInvocation → Prop} {γ : Type}
    {pre : Ptr → SolanaM γ} {request : γ → SignedInvoke} {post : γ → SolanaM Unit} {a : γ}
    (meaning : ChainInterpretation C α β) (contract : CpiContract handler Admit C.Effect)
    (preFree : SwapCpiFree (pre ACC_MEM_LO))
    (preRun : pre ACC_MEM_LO (serializeTxWithLinkedCpi c ms sg ix caller handler linked) = .ok a s)
    (invoke : (request a).run s = .ok () t) (postRun : post a t = .ok () finish)
    (preFrame : StepFrame (b.inDirtySlots d₁) k₁ (serializeTxWithLinkedCpi c ms sg ix caller handler linked) s)
    (postFrame : StepFrame (b.inDirtySlots d₃) k₃ t finish)
    (inLinked : pubkeyToBytes C.programId ∈ linked)
    (layout : (request a).Layout s) (headers : ∀ x ∈ (request a).views, AccountHeader x)
    (target : ∀ {mem inv}, Admit mem inv → isProgInv C.programId mem inv)
    (adm : ∀ u, (request a).Wire s u → SignedCpiCallSpec ((request a).call s) u t →
      Admit u.mem (((request a).call s).inv u))
    (slots : ∀ u, (request a).Wire s u → SlotBinding b C d₂ u.mem (((request a).call s).inv u))
    (covers : CoversNew b (d₁ ++ d₂ ++ d₃))
    (slotLive : ∀ j : Fin n, TxCommitFrame.WritableSlot b j →
      finish.readU64 (b.slotPtr j.val + ABI.accLamportsOffset) ≠ 0)
    (cleanLive : ∀ pk, CleanKey b (d₁ ++ d₂ ++ d₃) pk → metaIsWritable ms pk = true →
      ∀ a, c.accts pk = some a → a.lamports ≠ 0)
    (input : ∀ u, (request a).Wire s u → meaning.before c = meaning.input u.mem (((request a).call s).inv u))
    (output : ∀ u, (request a).Wire s u → SignedCpiCallSpec ((request a).call s) u t →
      cpiModeOf u (((request a).call s).inv u) = .committed →
      C.Post u.mem (proposal ((request a).call s) u) (((request a).call s).inv u) →
      CommittedAccounts b (d₁ ++ d₂ ++ d₃) finish (commitTx c ms sg finish) → meaning.after (commitTx c ms sg finish) =
        meaning.output u.mem (proposal ((request a).call s) u) (((request a).call s).inv u))
    (stable : ∀ y, meaning.transition (meaning.before c) (meaning.after y) →
      CommittedAccounts b (d₁ ++ d₂ ++ d₃) finish y → JointInv c → JointInv y) :
    ComposedLinkedTxStep b handler linked (callerEntry pre request post) (d₁ ++ d₂ ++ d₃)
      (k₁ + (request a).reserve.toNat + k₃) finish (commitTx c ms sg finish)
      (fun x y => meaning.transition (meaning.before x) (meaning.after y)) JointInv ∧
    ∃ u, (request a).Wire s u ∧ SignedCpiCallSpec ((request a).call s) u t ∧
      cpiModeOf u (((request a).call s).inv u) = .committed := by
  obtain ⟨u, prep, wire, ok, raw⟩ := invokeSigned_spec layout.aligned layout.fit layout.room headers invoke
  have ⟨installed, sLinked⟩ := preFree.preserves_cfg preRun
  change s.cpiHandler = handler at installed
  change s.linkedCalleeProgs = linked at sLinked
  have eff := wire.lift ok (installed ▸ contract) (adm u wire ok)
  have ⟨frame, reads⟩ := composeInvokeFrame (serializeTxWithLinkedCpi c ms sg ix caller handler linked)
    (serializeTxWithLinkedCpi_mem ..) rfl preFrame postFrame layout wire ok raw eff (slots u wire) covers
    slotLive cleanLive
  have hMode : cpiModeOf u (((request a).call s).inv u) = .committed :=
    cpiModeOf_committed (target (adm u wire ok))
      ((marshal_linkedCalleeProgs (s := { s with stackSp := s.stackSp - (request a).reserve }) prep).symm ▸
        sLinked.symm ▸ inLinked)
  have run := callerEntry_ok_iff.mpr ⟨a, s, t, preRun, invoke, postRun⟩
  have stepRel : meaning.transition (meaning.before c) (meaning.after (commitTx c ms sg finish)) :=
    (input u wire).symm ▸ (output u wire ok hMode eff.1 reads).symm ▸ meaning.refine _ _ _ eff.1
  exact ⟨⟨run, by simp only [executeChainTxnWithLinkedCpi, run], rfl, frame, reads, stepRel,
    stable _ stepRel reads⟩, u, wire, ok, hMode⟩
end LinkedComposition
structure LinkedCpiSpecFwd (C : CalleeContract) (Admit : Memory → CpiInvocation → Prop) (callee : SvmProgram)
    (op : UInt8) (F : OpContractFwd C.programId callee op) : Prop extends
    LinkedCpiSpec C Admit callee op F.toOpContract where
  live : ∀ {mem inv}, Admit mem inv → ∃ s, cpiMetasResolveOk mem inv = true ∧
    marshalCpiCalleeState C.programId mem inv = some s ∧ F.Enabled (calleeViewChain mem inv)
      (calleeViewMetas mem inv) (calleeViewSigners mem inv) (calleeViewIx mem inv) s.cpiHandler
      s.linkedCalleeProgs ∧ ∀ sPost, callee ACC_MEM_LO
        (calleeTx mem inv C.programId s.cpiHandler s.linkedCalleeProgs) = .ok () sPost →
      ∃ t, callee ACC_MEM_LO s = .ok () t ∧ cpiDirectDiffValid (t.cpiBaselineMem.getD s.mem) t.mem
        (pubkeyToBytes C.programId) s.cpiBaselineSlots = true
theorem LinkedCpiSpecFwd.handler_complete {F : OpContractFwd C.programId callee op}
    (L : LinkedCpiSpecFwd C Admit callee op F) (meaning : ChainInterpretation C α β) (fallback : VerifyCpiHandler)
    (admitted : Admit mem inv) : ∃ next, calleeLinkedProgramCpiHandler C.programId callee fallback mem inv =
      (0, next) ∧ C.Effect mem next inv ∧ meaning.transition (meaning.input mem inv) (meaning.output mem next inv) :=
  let ⟨s, resolve, marshal, enabled, follow⟩ := L.live admitted
  let ⟨sPost, top⟩ := F.complete (CalleeTxView.of_marshal marshal).bounds (L.opcode admitted) enabled
  let ⟨t, run, diff⟩ := follow sPost top
  let eff := L.effect ⟨admitted, _, _, _, marshal⟩ run
  ⟨_, calleeLinkedCpiHandler_callee_succeeds _ _ fallback _ _ _ _ (L.target admitted) resolve marshal
    ((calleeEntryOfProgram_ok0_iff callee s t).mpr run) diff, eff, meaning.refine _ _ _ eff.1⟩

/-! ### 4. Exit steps from forward contracts -/
variable {P : AgavePolicy} {prog : SvmProgram} {dirty : List (Fin ms.length)}
theorem exitTrace_snoc {c₀ : Chain} {ds₀ ks₀ ds ks : List Pubkey} {R Q : SvmState → Prop}
    (prior : ExitTrace P pid prog ds₀ ks₀ c₀ c)
    (next : ∃ t, R t ∧ Q t ∧ ExitTrace P pid prog ds ks c (commitTx c ms sg t)) :
    ∃ t, R t ∧ Q t ∧ ExitTrace P pid prog (ds₀ ++ ds) (ks₀ ++ ks) c₀ (commitTx c ms sg t) :=
  let ⟨t, r, q, s⟩ := next
  ⟨t, r, q, prior.trans s⟩
variable (F : OpContractFwd pid prog op) (S : LocalTxSetup c ms sg ix pid) (hOp : byteArrayRead ix 0 = op)
  (enabled : F.Enabled c ms sg ix hCpi linked)
  (env : (hCpi = defaultCpiHandler ∧ linked = []) ∨ SwapCpiFree (prog ACC_MEM_LO))
include S hOp enabled env
theorem opContractFwd_run : ∃ t, prog ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () t ∧
    F.Spec c ms sg ix defaultCpiHandler [] (commitTx c ms sg t) ∧
    ∀ k, ¬ F.Foot ms k →
      (metaIsWritable ms k = true → (c.acctOrEmpty k).lamports ≠ 0 ∨ c.acctOrEmpty k = emptyChainAcct k) →
      (commitTx c ms sg t).acctOrEmpty k = c.acctOrEmpty k := by
  obtain ⟨t, run⟩ := F.complete S.bounds hOp enabled
  obtain ⟨t, run⟩ : ∃ t, prog ACC_MEM_LO (serializeTxWithLinkedCpi c ms sg ix pid defaultCpiHandler []) = .ok () t :=
    env.elim (fun ⟨hH, hL⟩ => ⟨t, hH ▸ hL ▸ run⟩) fun free =>
      ⟨_, (serializeTxWithLinkedCpi_default c ms sg ix pid).symm ▸ free.transport_linked_to_default run⟩
  exact ⟨t, serializeTxWithLinkedCpi_default c ms sg ix pid ▸ run, F.sound S.bounds hOp run, F.frame S.bounds hOp run⟩
theorem opContractFwd_exitTrace (signed : P.Signed sg) {ds : List Pubkey} (foot : ∀ k, F.Foot ms k → k ∈ ds)
    (live : ∀ k ∉ ds, metaIsWritable ms k = true →
      (c.acctOrEmpty k).lamports ≠ 0 ∨ c.acctOrEmpty k = emptyChainAcct k)
    (shape : ∀ y, F.Spec c ms sg ix defaultCpiHandler [] y → ∀ k ∈ ds, AcctShape (c.acctOrEmpty k) (y.acctOrEmpty k)) :
    ∃ t, prog ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () t ∧
      F.Spec c ms sg ix defaultCpiHandler [] (commitTx c ms sg t) ∧
      ExitTrace P pid prog ds (ms.map TxAccMeta.key) c (commitTx c ms sg t) :=
  let ⟨t, run, spec, frame⟩ := opContractFwd_run F S hOp enabled env
  ⟨t, run, spec, .commit (S := S) signed run (fun k => if hk : k ∈ ds then shape _ spec k hk else
    frame k (hk ∘ foot k) (live k hk) ▸ AcctShape.refl _) (fun k out => frame k (out ∘ foot k) (live k out))⟩
theorem opContractFwd_exitStep (signed : P.Signed sg)
    (frame : ∀ t, prog ACC_MEM_LO S.slots.sPre = .ok () t → MemStackOr S.slots.sPre t (dirtyData S.slots dirty))
    (writable : ∀ i ∈ dirty, metaIsWritable ms (S.slots.key i) = true)
    (live : ∀ i : Fin ms.length, metaIsWritable ms (S.slots.key i) = true → (S.slots.acct i).lamports ≠ 0) :
    ∃ t, ExitStep P pid prog S dirty t ∧ F.Spec c ms sg ix defaultCpiHandler [] (commitTx c ms sg t) :=
  let ⟨t, run, spec, _⟩ := opContractFwd_run F S hOp enabled env
  ⟨t, ⟨constructive_local_step S signed run (frame t run) writable live, run⟩, spec⟩
theorem opContractFwd_exitStepLamports (signed : P.Signed sg)
    (frame : ∀ t, prog ACC_MEM_LO S.slots.sPre = .ok () t → MemStackOr S.slots.sPre t (dirtySlots S dirty))
    (writable : ∀ i ∈ dirty, metaIsWritable ms (S.slots.key i) = true)
    (cleanLive : ∀ i : Fin ms.length, i ∉ dirty → metaIsWritable ms (S.slots.key i) = true →
      (S.slots.acct i).lamports ≠ 0) :
    ∃ t, ExitStepLamports P pid prog S dirty t ∧ F.Spec c ms sg ix defaultCpiHandler [] (commitTx c ms sg t) :=
  let ⟨t, run, spec, _⟩ := opContractFwd_run F S hOp enabled env
  ⟨t, ⟨signed, frame t run, writable, cleanLive, run⟩, spec⟩
omit S hOp enabled env

/-! ### 5. Self-test: multi-account counter with CPI & exit witnesses -/
private def counter : SvmProgram := fun input => do
  let (acct, ix, _) ← Input.parse1 input
  SolanaM.require (ix.len ≥ 1) 2
  requireWritable acct
  SolanaM.require ((← acct.dataLen) ≥ 1) 3
  SolanaM.require ((← rawLoadU64 (acct + ABI.accLamportsOffset)) ≠ 0) 4
  if (← loadU8 ix.ptr) == 0 then
    storeU8 acct.dataPtr 0 ((← loadU8 acct.dataPtr) + 1)
  else
    storeU8 acct.dataPtr 0 99
    SolanaM.fail 1
private def count (c : Chain) (k : Pubkey) : UInt8 := byteArrayRead (c.acctOrEmpty k).data 0
private def Ready (c : Chain) (ms : List TxAccMeta) (ix : ByteArray) : Prop :=
  0 < ix.size ∧ ∃ m rest, ms = m :: rest ∧ metaIsWritable ms m.key = true ∧
    0 < (c.acctOrEmpty m.key).data.size ∧ (c.acctOrEmpty m.key).lamports ≠ 0
private abbrev cell (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) : Ptr :=
  AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0) + 0
private abbrev bump (s : SvmState) (p : Ptr) : SvmState := s.writeU8 p (s.readU8 p + 1)
private theorem counter_facts (bounds : AgaveTxBounds c ms sg ix) {s : SvmState}
    (hMem : s.mem = (serializeTx c ms sg ix pid).mem) {m : TxAccMeta} {rest : List TxAccMeta}
    (hMs : ms = m :: rest) :
    let p0 := accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0
    (UInt64.ofNat ix.size).toNat = ix.size ∧
      (s.readU8 (p0 + ABI.accIsWritableOffset) ≠ 0 ↔ metaIsWritable ms m.key = true) ∧
      (s.readU64 (p0 + ABI.accDataLenOffset)).toNat = (c.acctOrEmpty m.key).data.size ∧
      s.readU64 (p0 + ABI.accLamportsOffset) = (c.acctOrEmpty m.key).lamports ∧
      (0 < ix.size → s.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 0) = byteArrayRead ix 0) := by
  subst hMs
  obtain ⟨_, _, _, _, _, lam, len, _, wr, _⟩ :=
    serializeTx_slot_info c (m :: rest) sg ix pid bounds (j := 0) (Nat.zero_lt_succ _) rfl
  let p0 := accPtr ACC_MEM_LO (txAccSpecs c (m :: rest) sg) 0
  have hR64 := readU64_eq_of_mem_eq (p := p0 + ABI.accDataLenOffset) fun k _ => congrFun hMem _
  have hL64 := readU64_eq_of_mem_eq (p := p0 + ABI.accLamportsOffset) fun k _ => congrFun hMem _
  refine ⟨Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left ix.size _) (Nat.le_add_right _ 32))
    bounds.2.2), by simpa only [SvmState.readU8, hMem, p0, List.getElem_cons_zero] using wr, ?_, ?_,
    fun hp => (congrFun hMem _).trans (ChainLiveness.serializeTx_ix_readU8 c _ sg ix pid bounds 0 hp)⟩
  · simp only [p0, hR64, len, List.getElem_cons_zero, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (bounds.2.1 m List.mem_cons_self))]
  · simp only [p0, hL64, lam, List.getElem_cons_zero]
private theorem counter_run (bounds : AgaveTxBounds c ms sg ix) {s : SvmState}
    (hMem : s.mem = (serializeTx c ms sg ix pid).mem) :
    counter ACC_MEM_LO s = .ok () t ↔ (byteArrayRead ix 0 = 0 ∧ Ready c ms ix) ∧ t = bump s (cell c ms sg) := by
  have hv := validSerializedInput_of_mem_eq hMem (serializeTx_valid_input_of_bounds c ms sg ix pid bounds)
  have wrIff {acc : AccountView} {err : UInt64} {u : Unit} {x x' : SvmState} : requireWritable acc err x = .ok u x' ↔
    x.readU8 (acc + ABI.accIsWritableOffset) ≠ 0 ∧ x' = x := match u with | () => requireWritable_ok_iff acc err x x'
  have ixLen : (UInt64.ofNat ix.size).toNat = ix.size := Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt
    (Nat.le_trans (Nat.le_add_left ix.size _) (Nat.le_add_right _ 32)) bounds.2.2)
  constructor
  · intro run
    obtain ⟨⟨_, _, _⟩, _, parsed, body⟩ := (bind_ok_iff ..).mp run
    obtain ⟨rfl, len, rfl, rfl, rfl⟩ := hv.parse1_ok parsed
    simp only [bind_ok_iff, AccountView.dataLen, rawLoadU64_ok_iff, require_ok_iff, loadU8_ok_iff, wrIff,
      decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le, ixLen, txAccSpecs_length,
      show UInt64.toNat 1 = 1 from rfl] at body len
    obtain ⟨⟨⟩, _, ⟨guard, rfl⟩, ⟨⟩, _, ⟨wr, rfl⟩, _, _, ⟨rfl, rfl⟩, ⟨⟩, _, ⟨size, rfl⟩,
      _, _, ⟨rfl, rfl⟩, ⟨⟩, _, ⟨nz, rfl⟩, _, _, ⟨rfl, rfl⟩, body⟩ := body
    obtain ⟨m, rest, rfl⟩ : ∃ m rest, ms = m :: rest :=
      match ms, len with | [], h => (Nat.not_lt_zero 0 h).elim | m :: r, _ => ⟨m, r, rfl⟩
    split at body
    · next hOp =>
      obtain ⟨_, _, ⟨rfl, rfl⟩, rfl⟩ := by simpa only [bind_ok_iff, loadU8_ok_iff, storeU8_ok_iff] using body
      have ⟨_, fw, fl, fLam, fi⟩ := counter_facts bounds hMem rfl
      exact ⟨⟨(fi guard).symm.trans (beq_iff_eq.mp hOp), guard, m, rest, rfl, fw.mp wr, fl ▸ size, fLam ▸ nz⟩, rfl⟩
    · exact absurd ((bind_ok_iff ..).mp body).choose_spec.choose_spec.2 (by simp [fail_ok_iff])
  · rintro ⟨⟨op0, pos, m, rest, rfl, wr, size, nz⟩, rfl⟩
    have ⟨_, fw, fl, fLam, fi⟩ := counter_facts bounds hMem rfl
    refine (bind_ok_iff ..).mpr ⟨_, _, hv.parse1_valid (by simp [txAccSpecs_length]), ?_⟩
    simp only [bind_ok_iff, AccountView.dataLen, rawLoadU64_ok_iff, require_ok_iff, loadU8_ok_iff, wrIff,
      decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le, ixLen, show UInt64.toNat 1 = 1 from rfl]
    refine ⟨(), _, ⟨pos, rfl⟩, (), _, ⟨fw.mpr wr, rfl⟩, _, _, ⟨rfl, rfl⟩, (), _, ⟨fl ▸ size, rfl⟩,
      _, _, ⟨rfl, rfl⟩, (), _, ⟨fLam ▸ nz, rfl⟩, _, _, ⟨rfl, rfl⟩, ?_⟩
    simp only [(fi pos).trans op0, beq_self_eq_true, ↓reduceIte, bind_ok_iff, loadU8_ok_iff, storeU8_ok_iff]
    exact ⟨_, _, ⟨rfl, rfl⟩, rfl⟩
private theorem counter_commit {m : TxAccMeta} {rest : List TxAccMeta} (bounds : AgaveTxBounds c (m :: rest) sg ix)
    (wr : metaIsWritable (m :: rest) m.key = true) (size : 0 < (c.acctOrEmpty m.key).data.size)
    (live : (c.acctOrEmpty m.key).lamports ≠ 0) {s : SvmState}
    (hMem : s.mem = (serializeTx c (m :: rest) sg ix pid).mem) :
    AcctShape (c.acctOrEmpty m.key) ((commitTx c (m :: rest) sg (bump s (cell c (m :: rest) sg))).acctOrEmpty m.key) ∧
      count (commitTx c (m :: rest) sg (bump s (cell c (m :: rest) sg))) m.key = count c m.key + 1 ∧
      ((commitTx c (m :: rest) sg (bump s (cell c (m :: rest) sg))).acctOrEmpty m.key).lamports =
        (c.acctOrEmpty m.key).lamports ∧
      ∀ k ≠ m.key,
        (metaIsWritable (m :: rest) k = true →
          (c.acctOrEmpty k).lamports ≠ 0 ∨ c.acctOrEmpty k = emptyChainAcct k) →
        (commitTx c (m :: rest) sg (bump s (cell c (m :: rest) sg))).acctOrEmpty k = c.acctOrEmpty k := by
  let b : TxSlotBundle c (m :: rest) sg ix pid 1 :=
    ⟨bounds, Nat.succ_le_succ (Nat.zero_le _), fun _ => true, fun ⟨0, _⟩ _ => rfl⟩
  have hCell : MemStackOr b.sPre (bump s (b.dataPtr 0)) (b.inDirtyDataSlots [0]) := fun x hx =>
    (mem_writeU8_ne s _ x _ fun eq => hx (.inr ⟨⟨0, Nat.zero_lt_one⟩, List.mem_cons_self, rfl, by
      have hSz : 0 < (b.acct ⟨0, Nat.zero_lt_one⟩).data.size := size
      unfold inSpanNat
      rw [eq, show b.dataPtr 0 = b.dataPtr (⟨0, Nat.zero_lt_one⟩ : Fin 1).val from rfl]
      exact ⟨Nat.le_refl _, by omega⟩⟩)).trans (congrFun hMem x)
  have ⟨rb, lamEq⟩ := TxCommitFrame.readback_of_header (b := b) (i := ⟨0, Nat.zero_lt_one⟩) ⟨rfl, wr⟩ live
    (b.hdr_unchanged_of_inDirtyDataSlots hCell rfl)
  rw [show cell c (m :: rest) sg = b.dataPtr 0 from u64_add_0 _]
  refine ⟨⟨rb.owner_eq, rb.executable_eq, rb.data_size_eq⟩, ?_, lamEq, fun k hne hLive => ?_⟩
  · rw [count, ← show b.key ⟨0, Nat.zero_lt_one⟩ = m.key from rfl, rb.data_eq,
      byteArrayRead_readByteArray _ _ _ 0 (by exact size), show UInt64.ofNat 0 = 0 from rfl, u64_add_0]
    have hInit := serializeTx_data_byte c (m :: rest) sg ix pid bounds.2.1 bounds.2.2 (k := 0)
      (Nat.zero_lt_succ _) rfl (i := 0) size
    rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at hInit
    exact (mem_writeU8_same ..).trans (congrArg (· + 1) ((congrFun hMem (b.dataPtr 0)).trans hInit))
  · cases hWrtK : metaIsWritable (m :: rest) k with
    | false =>
      unfold Chain.acctOrEmpty
      rw [commitTx_readOnly_eq c (m :: rest) sg (bump s (b.dataPtr 0)) hWrtK]
    | true =>
      have hDisjSlot (j : Nat) (hj : j < (m :: rest).length) (hkj : ((m :: rest)[j]'hj).key = k)
          (hnd : ((txAccSpecs c (m :: rest) sg)[j]'(txAccSpecs_length .. ▸ hj)).isDup = false) :
          ∀ x : UInt64, inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c (m :: rest) sg) j)
            (c.acctOrEmpty k).data.size x → (bump s (b.dataPtr 0)).mem x =
              (serializeTx c (m :: rest) sg ix pid).mem x := by
        intro x hx
        have hj0 : j ≠ 0 := fun hjEq => hne (by
          subst hjEq
          exact hkj.symm)
        have hD := serializeTx_nonDup_disj_slots c (m :: rest) sg ix pid bounds hj (Nat.zero_lt_succ _)
          hj0 hnd rfl
        have hI0 := serializeTx_slot_info c (m :: rest) sg ix pid bounds (Nat.zero_lt_succ _) rfl
        have hPD0 : (b.dataPtr 0).toNat = (accPtr ACC_MEM_LO (txAccSpecs c (m :: rest) sg) 0).toNat + 88 :=
          dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c (m :: rest) sg) 0)
            (by
              have := hI0.2.1
              omega)
        refine (mem_writeU8_ne s (b.dataPtr 0) x _ fun hEq => ?_).trans (congrFun hMem x)
        have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := by decide
        unfold inSlotFull inSpanNat at hx
        rw [hkj] at hD
        rw [hEq, hPD0] at hx
        rcases hD with h | h
        · omega
        · omega
      rcases hLive hWrtK with hNz | hEmpty
      · obtain ⟨a, ha⟩ : ∃ a, c.accts k = some a := by
          cases hC : c.accts k with
          | none => simp [Chain.acctOrEmpty, hC] at hNz
          | some a => exact ⟨a, rfl⟩
        have hEq := commitTx_acct_unchanged_of_mem_agree c (m :: rest) sg ix pid
          (bump s (b.dataPtr 0)) k a bounds ha (fun _ => by simpa [Chain.acctOrEmpty, ha] using hNz)
          fun j hj hkj hnd x hx => by
            have hIJ := serializeTx_slot_info c (m :: rest) sg ix pid bounds hj hnd
            have hOr : c.acctOrEmpty ((m :: rest)[j]'hj).key = a := by
              unfold Chain.acctOrEmpty
              rw [hkj, ha]
            have hNW : (accPtr ACC_MEM_LO (txAccSpecs c (m :: rest) sg) j).toNat + 88 + a.data.size +
                ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := by
              rw [← hOr]
              exact hIJ.2.1
            have hP40 : (accPtr ACC_MEM_LO (txAccSpecs c (m :: rest) sg) j + 40).toNat =
                (accPtr ACC_MEM_LO (txAccSpecs c (m :: rest) sg) j).toNat + 40 :=
              u64_add_toNat_noWrap (by
                have : (40 : UInt64).toNat = 40 := rfl
                omega)
            refine hDisjSlot j hj hkj hnd x ?_
            unfold inSpanNat at hx
            unfold inSlotFull inSpanNat
            rw [Chain.acctOrEmpty, ha]
            dsimp only
            rw [hP40] at hx
            omega
        unfold Chain.acctOrEmpty
        rw [hEq, ha]
      · obtain ⟨j, hj, hkj, hnd, _⟩ := commitTx_writable_slot c (m :: rest) sg
          (bump s (b.dataPtr 0)) hWrtK
        have hLam0 : (bump s (b.dataPtr 0)).readU64
            (accPtr ACC_MEM_LO (txAccSpecs c (m :: rest) sg) j + ABI.accLamportsOffset) = 0 := by
          have hIJ := serializeTx_slot_info c (m :: rest) sg ix pid bounds hj hnd
          have hLamEq := commitTx_slot_lamports_of_mem_agree c (m :: rest) sg ix pid
            (bump s (b.dataPtr 0)) bounds hj hnd fun x hLo hHi =>
              hDisjSlot j hj hkj hnd x (by
                unfold inSlotFull inSpanNat
                omega)
          rw [hLamEq, hkj, hEmpty]
          rfl
        have hReap := commitTx_slot_reaped c (m :: rest) sg (bump s (b.dataPtr 0)) hWrtK hj hkj hnd hLam0
        rw [hEmpty]
        unfold Chain.acctOrEmpty
        rw [hReap]
        rfl
private theorem counter_step (bounds : AgaveTxBounds c ms sg ix)
    (run : counter ACC_MEM_LO (serializeTxWithLinkedCpi c ms sg ix pid hCpi linked) = .ok () t) :
    ∃ m rest, ms = m :: rest ∧ AcctShape (c.acctOrEmpty m.key) ((commitTx c ms sg t).acctOrEmpty m.key) ∧
      count (commitTx c ms sg t) m.key = count c m.key + 1 ∧
      ((commitTx c ms sg t).acctOrEmpty m.key).lamports = (c.acctOrEmpty m.key).lamports ∧
      ∀ k ≠ m.key,
        (metaIsWritable ms k = true → (c.acctOrEmpty k).lamports ≠ 0 ∨ c.acctOrEmpty k = emptyChainAcct k) →
        (commitTx c ms sg t).acctOrEmpty k = c.acctOrEmpty k := by
  obtain ⟨⟨_, _, m, rest, rfl, wr, size, live⟩, rfl⟩ := (counter_run bounds (serializeTxWithLinkedCpi_mem ..)).mp run
  exact ⟨m, rest, rfl, counter_commit bounds wr size live (serializeTxWithLinkedCpi_mem _ _ _ _ pid hCpi linked)⟩
private def counterContract (pid : Pubkey) (op : UInt8) : OpContractFwd pid counter op where
  Enabled := fun c ms _ ix _ _ => op = 0 ∧ Ready c ms ix
  Foot := fun ms k => ms.head?.map TxAccMeta.key = some k
  Spec := fun c ms _ _ _ _ y => ∀ k, ms.head?.map TxAccMeta.key = some k →
    AcctShape (c.acctOrEmpty k) (y.acctOrEmpty k) ∧ count y k = count c k + 1 ∧
    (y.acctOrEmpty k).lamports = (c.acctOrEmpty k).lamports
  sound bounds _ run _ first := by
    obtain ⟨_, _, rfl, sp, cnt, lam, _⟩ := counter_step bounds run
    exact Option.some.inj first ▸ ⟨sp, cnt, lam⟩
  frame bounds _ run k out hLive := by
    obtain ⟨_, _, rfl, _, _, _, fr⟩ := counter_step bounds run
    exact fr k (fun eq => out (eq ▸ rfl)) hLive
  complete bounds hOp en :=
    ⟨_, (counter_run bounds (serializeTxWithLinkedCpi_mem ..)).mpr ⟨⟨hOp.trans en.1, en.2⟩, rfl⟩⟩
private theorem counter_fail_mut (bounds : AgaveTxBounds c ms sg ix) (ready : Ready c ms ix)
    (bad : byteArrayRead ix 0 ≠ 0) : ∃ t, counter ACC_MEM_LO
      (serializeTxWithLinkedCpi c ms sg ix pid hCpi linked) = .err 1 t ∧ t.readU8 (cell c ms sg) = 99 := by
  let s := serializeTxWithLinkedCpi c ms sg ix pid hCpi linked
  have hMem : s.mem = (serializeTx c ms sg ix pid).mem := serializeTxWithLinkedCpi_mem ..
  have hv := validSerializedInput_of_mem_eq hMem (serializeTx_valid_input_of_bounds c ms sg ix pid bounds)
  obtain ⟨pos, m, rest, rfl, wr, size, nz⟩ := ready
  have ⟨ixLen, fw, fl, fLam, fi⟩ := counter_facts bounds hMem rfl
  let p0 := accPtr ACC_MEM_LO (txAccSpecs c (m :: rest) sg) 0
  have hR1 := (require_ok_iff ((UInt64.ofNat ix.size) ≥ 1) 2 () s s).mpr
    ⟨decide_eq_true (UInt64.le_iff_toNat_le.mpr (ixLen.symm ▸ Nat.succ_le_of_lt pos)), rfl⟩
  have hWr := (requireWritable_ok_iff p0 Err.invalidAccountData s s).mpr ⟨fw.mpr wr, rfl⟩
  have hL := (rawLoadU64_ok_iff (p0 + ABI.accDataLenOffset) (s.readU64 (p0 + ABI.accDataLenOffset)) s s).mpr
    ⟨rfl, rfl⟩
  have hR2 := (require_ok_iff (s.readU64 (p0 + ABI.accDataLenOffset) ≥ 1) 3 () s s).mpr
    ⟨decide_eq_true (UInt64.le_iff_toNat_le.mpr (fl.symm ▸ Nat.succ_le_of_lt size)), rfl⟩
  have hLam := (rawLoadU64_ok_iff (p0 + ABI.accLamportsOffset) (s.readU64 (p0 + ABI.accLamportsOffset)) s s).mpr
    ⟨rfl, rfl⟩
  have hR3 := (require_ok_iff (s.readU64 (p0 + ABI.accLamportsOffset) ≠ 0) 4 () s s).mpr
    ⟨decide_eq_true (fLam ▸ nz), rfl⟩
  have hLd := (loadU8_ok_iff (afterAccsPtr ACC_MEM_LO (txAccSpecs c (m :: rest) sg) + 8) 0
    (s.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c (m :: rest) sg) + 8 + 0)) s s).mpr ⟨rfl, rfl⟩
  refine ⟨s.writeU8 (cell c (m :: rest) sg) 99, ?_, readU8_writeU8_same ..⟩
  change counter ACC_MEM_LO s = _
  simp only [counter, Bind.bind, SolanaM.bind, hv.parse1_valid (s := s) (by simp [txAccSpecs_length]), p0, hR1, hWr,
    AccountView.dataLen, hL, hR2, hLam, hR3, hLd, beq_false_of_ne fun h => bad ((fi pos).symm.trans h),
    Bool.false_eq_true, ↓reduceIte, storeU8, rawStoreU8, SolanaM.fail, cell]
private theorem counter_lifts {a k : Pubkey} (hne : k ≠ a)
    (live : ((c.acctOrEmpty k).lamports ≠ 0 ∨ c.acctOrEmpty k = emptyChainAcct k) ∨
      ∀ (_ : Chain) ms (_ : List Pubkey) (_ : ByteArray) (_ : VerifyCpiHandler) (_ : List (List UInt8)),
        ms.head?.map TxAccMeta.key = some a → metaIsWritable ms k = false)
    (trace : Star (TxStep pid counter fun _ ms _ _ _ _ => ms.head?.map TxAccMeta.key = some a) c c') :
    (c'.acctOrEmpty a).data.size = (c.acctOrEmpty a).data.size ∧ c'.acctOrEmpty k = c.acctOrEmpty k ∧
      Star (Stutter fun n n' : UInt8 => n' = n + 1) (count c a) (count c' a) := by
  let K : ∀ op, OpContract pid counter op := fun op => (counterContract pid op).toOpContract
  obtain ⟨_, rfl, path⟩ := OpContract.refines_stutter K (R := fun y n => count y a = n)
    (AStep := fun n n' => n' = n + 1)
    (fun _ _ _ ⟨_, _, _, _, _, adm, spec, _⟩ rel => ⟨_, rfl, .inr (rel ▸ (spec a adm).2.1)⟩) trace rfl
  exact ⟨OpContract.dispatch_inv K (Inv := fun y => (y.acctOrEmpty a).data.size = (c.acctOrEmpty a).data.size)
    (fun _ _ ⟨_, _, _, _, _, adm, spec, _⟩ inv => (spec a adm).1.size.trans inv) trace rfl,
    OpContract.dispatch_frame K trace (fun _ _ _ _ _ _ adm foot => hne (Option.some.inj (foot.symm.trans adm)))
      live, path⟩
private theorem counter_lifts_star_two_step {a : Pubkey}
    (trace : Star (TxStep pid counter fun _ ms _ _ _ _ => ms.head?.map TxAccMeta.key = some a) c c') :
    Star (fun p q : UInt8 × Bool => (p.2 = false ∧ q = (p.1, true)) ∨ (p.2 = true ∧ q = (p.1 + 1, false)))
      (count c a, false) (count c' a, false) := by
  let Half := fun p q : UInt8 × Bool => (p.2 = false ∧ q = (p.1, true)) ∨ (p.2 = true ∧ q = (p.1 + 1, false))
  obtain ⟨_, rfl, path⟩ := OpContract.refines_star (fun op => (counterContract pid op).toOpContract)
    (R := fun y p => p = (count y a, false)) (AStep := Half) (fun _ _ _ _ _ _ y _ adm rel sp _ => by
      subst rel
      exact ⟨(count y a, false), rfl, (Star.single (R := Half) (b := (count _ a, true)) (.inl ⟨rfl, rfl⟩)).trans
        (Star.single (R := Half) (.inr ⟨rfl, by rw [(sp a adm).2.1]⟩))⟩) trace rfl
  exact path
private abbrev dK0 : Pubkey := Pubkey.mk 1 0 0 0
private abbrev dK1 : Pubkey := Pubkey.mk 2 0 0 0
private abbrev dMs : List TxAccMeta := [⟨dK0, true⟩, ⟨dK1, true⟩]
private def chainOf (xs : List ChainAcct) : Chain where
  accts k := xs.find? (·.key == k)
  keysConsistent := fun _ _ h => beq_iff_eq.mp (List.find?_some (p := fun a : ChainAcct => a.key == _) h)
private def demoChain (pid : Pubkey) : Chain := chainOf [⟨dK0, pid, 1, ⟨#[0]⟩, false⟩, ⟨dK1, pid, 1, ⟨#[7]⟩, false⟩]
private theorem demoSetup (pid : Pubkey) (c : Chain) (ix : ByteArray) (s0 : (c.acctOrEmpty dK0).data.size = 1)
    (s1 : (c.acctOrEmpty dK1).data.size = 1) (pix : ix.size ≤ PACKET_DATA_SIZE) : LocalTxSetup c dMs [] ix pid :=
  ⟨fun m hm => (List.mem_cons.mp hm).elim (· ▸ s0 ▸ by decide) (List.mem_singleton.mp · ▸ s1 ▸ by decide),
    by decide, pix, by decide⟩
private theorem counter_trace_witness (pid : Pubkey) : let c0 := demoChain pid
    let c1 := executeChainTxnWithLinkedCpi c0 pid counter dMs [] ⟨#[0]⟩ defaultCpiHandler []
    let c2 := executeChainTxnWithLinkedCpi c1 pid counter dMs [] ⟨#[1]⟩ defaultCpiHandler []
    c2 = c1 ∧ count c2 dK0 = 1 ∧ c2.acctOrEmpty dK1 = c0.acctOrEmpty dK1 ∧
      Star (Stutter fun n n' : UInt8 => n' = n + 1) (count c0 dK0) (count c2 dK0) := by
  intro c0 c1 c2
  obtain ⟨t1, run1, hSt1, hSp1, hFr1⟩ := (counterContract pid 0).txStep (hCpi := defaultCpiHandler) (linked := [])
    (Adm := fun _ m _ _ _ _ => m.head?.map TxAccMeta.key = some dK0)
    (demoSetup pid c0 ⟨#[0]⟩ rfl rfl (by decide)).bounds rfl rfl
    ⟨rfl, ⟨by decide, ⟨dK0, true⟩, [⟨dK1, true⟩], rfl, rfl, Nat.zero_lt_one,
      by simp [c0, demoChain, chainOf, Chain.acctOrEmpty]⟩⟩
  have hEq1 : c1 = commitTx c0 dMs [] t1 := by simp only [c1, executeChainTxnWithLinkedCpi, run1]
  have hD1Live : (c0.acctOrEmpty dK1).lamports ≠ 0 := by simp [c0, demoChain, chainOf, Chain.acctOrEmpty]
  have hS1 := demoSetup pid c1 ⟨#[1]⟩ (hEq1 ▸ (hSp1 dK0 rfl).1.size)
    (hEq1 ▸ congrArg (·.data.size) (hFr1 dK1 (fun h => absurd (Option.some.inj h) (by decide))
      fun _ => .inl hD1Live)) (by decide)
  have ⟨_, hErr, _⟩ := counter_fail_mut (pid := pid) (hCpi := defaultCpiHandler) (linked := []) hS1.bounds
    ⟨by decide, ⟨dK0, true⟩, [⟨dK1, true⟩], rfl, rfl, (hEq1 ▸ (hSp1 dK0 rfl).1.size) ▸ Nat.zero_lt_one,
      hEq1 ▸ (hSp1 dK0 rfl).2.2 ▸ by simp [c0, demoChain, chainOf, Chain.acctOrEmpty]⟩ (by decide)
  have hEq2 : c2 = c1 := by simp only [c2, executeChainTxnWithLinkedCpi, hErr]
  have hL2 := counter_lifts (by decide : dK1 ≠ dK0) (.inl (.inl hD1Live))
    (((Star.refl c0).snoc (hEq1 ▸ hSt1)).snoc (.tx c1 dMs [] ⟨#[1]⟩ defaultCpiHandler [] hS1.bounds rfl))
  exact ⟨hEq2, (congrArg (count · dK0) hEq2).trans (hEq1 ▸ (hSp1 dK0 rfl).2.1), hL2.2.1, hL2.2.2⟩
private theorem counter_exit_chain (P : AgavePolicy) (pid : Pubkey) : let c0 := demoChain pid
    ∃ t1 t2, counter ACC_MEM_LO (serializeTx c0 dMs [] ⟨#[0]⟩ pid) = .ok () t1 ∧ let c1 := commitTx c0 dMs [] t1
      counter ACC_MEM_LO (serializeTx c1 dMs [] ⟨#[0]⟩ pid) = .ok () t2 ∧ let c2 := commitTx c1 dMs [] t2
      ExitTrace P pid counter [dK0, dK0] [dK0, dK1, dK0, dK1] c0 c2 ∧ count c2 dK0 = 2 := by
  intro c0
  let step (x : Chain) (h0 : (x.acctOrEmpty dK0).data.size = 1) (h1 : (x.acctOrEmpty dK1).data.size = 1)
      (hl0 : (x.acctOrEmpty dK0).lamports ≠ 0) (hl1 : (x.acctOrEmpty dK1).lamports ≠ 0) :=
    opContractFwd_exitTrace (P := P) (counterContract pid 0) (demoSetup pid x ⟨#[0]⟩ h0 h1 (by decide)) rfl
      ⟨rfl, ⟨by decide, ⟨dK0, true⟩, [⟨dK1, true⟩], rfl, rfl, h0 ▸ Nat.zero_lt_one, hl0⟩⟩ (.inl ⟨rfl, rfl⟩)
      (fun _ h => nomatch h) (fun k hk => List.mem_singleton.mpr (Option.some.inj hk).symm)
      (fun k hk _ => by
        have hK1 : k = dK1 := by
          have : metaIsWritable dMs k = true := by assumption
          simp only [dMs, metaIsWritable, List.any_cons, List.any_nil, Bool.or_false,
            Bool.and_true, Bool.or_eq_true, beq_iff_eq] at this
          exact this.elim (fun h => absurd h.symm (fun eq => hk (List.mem_singleton.mpr eq))) Eq.symm
        exact .inl (hK1 ▸ hl1))
      (fun _ sp k hk => (sp k (List.mem_singleton.mp hk ▸ rfl)).1)
  have hl1_0 : (c0.acctOrEmpty dK1).lamports ≠ 0 := by simp [c0, demoChain, chainOf, Chain.acctOrEmpty]
  obtain ⟨t1, run1, sp1, ex1⟩ := step c0 rfl rfl
    (by simp [c0, demoChain, chainOf, Chain.acctOrEmpty]) hl1_0
  have hl0_1 : ((commitTx c0 dMs [] t1).acctOrEmpty dK0).lamports ≠ 0 := by
    rw [(sp1 dK0 rfl).2.2]
    simp [c0, demoChain, chainOf, Chain.acctOrEmpty]
  have hl1_1 : ((commitTx c0 dMs [] t1).acctOrEmpty dK1).lamports ≠ 0 := by
    rw [ex1.untouched dK1 (by decide)]
    exact hl1_0
  obtain ⟨t2, run2, sp2, ex2⟩ := exitTrace_snoc ex1
    (step _ (sp1 dK0 rfl).1.size (ex1.toLocal.shape dK1).size hl0_1 hl1_1)
  exact ⟨t1, t2, run1, run2, ex2, (sp2 dK0 rfl).2.1.trans (congrArg (· + 1) (sp1 dK0 rfl).2.1)⟩
private structure CounterLayout (mem : Memory) (inv : CpiInvocation) (info : CpiAccountInfo) : Prop where
  ok : cpiMetasResolveOk mem inv = true ∧ cpiCalleeMarshalBoundsBool mem inv = true
  op : 0 < inv.dataLen.toNat ∧ mem inv.dataPtr = 0 ∧ 0 < info.dataLen.toNat ∧ memReadU64 mem info.lamportsPtr ≠ 0 ∧
    info.dataPtr.toNat + info.dataLen.toNat ≤ 2 ^ 64 ∧ ¬ inSpan info.lamportsPtr 8 info.dataPtr
  res : resolveCpiInfos mem inv = some [info]
  rw : cpiMetaAllowsWrite mem inv info = true ∧ memEq32 mem info.ownerPtr inv.progKeyPtr = true
  pool : ∀ other ∈ cpiInfoPool inv, cpiMetaAllowsWrite mem inv other = true → other = info
  spans : ∀ p, STACK_MEM_HI.toNat ≤ p.toNat → (inSpanNat info.ownerPtr 32 p ∨ inSpanNat (info.infoPtr + 16) 8 p ∨
    inSpanNat (info.lamportsPtr + 8) 8 p ∨ inSpanNat info.dataPtr info.dataLen.toNat p ∨ inSpan info.lamportsPtr 8 p) →
    inSlotFull (info.keyPtr - ABI.accKeyOffset) info.dataLen.toNat p
private theorem cpiMetaInfo0 {info : CpiAccountInfo} (h : resolveCpiInfos mem inv = some [info]) :
    cpiMetaInfo mem inv 0 = some info := by
  have hm : 0 < (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat).length :=
    (decodeCpiMetas_length ..).symm ▸ (resolveCpiInfos_length h).symm ▸ Nat.zero_lt_one
  rw [cpiMetaInfo, List.getElem?_eq_getElem hm]
  exact resolveCpiInfos_getElem h hm Nat.zero_lt_one
private def counterCallee (pid auth : Pubkey) : CalleeContract :=
  { programId := pid, authority := auth, authorityMeta := 0, dirtyMetas := [0],
    Pre := fun mem inv => ∃ info, CounterLayout mem inv info,
    Post := fun mem next inv => ∃ info, cpiMetaInfo mem inv 0 = some info ∧ next info.dataPtr = mem info.dataPtr + 1 }
private theorem counterLinkedSpec {pid auth : Pubkey} {Admit : Memory → CpiInvocation → Prop}
    (hAdm : ∀ {mem inv}, Admit mem inv → isProgInv pid mem inv ∧ (counterCallee pid auth).Pre mem inv) :
    LinkedCpiSpecFwd (counterCallee pid auth) Admit counter 0 (counterContract pid 0) where
  target a := (hAdm a).1
  opcode a := let ⟨_, L⟩ := (hAdm a).2
    (by rw [calleeViewIx, memBytes, byteArrayRead_readByteArray _ _ _ 0 L.op.1, show UInt64.ofNat 0 = 0 from rfl,
      u64_add_0] : byteArrayRead (calleeViewIx _ _) 0 = _).trans L.op.2.1
  sim {mem inv s t} frame run := by
    obtain ⟨_, _, _, marshal⟩ := frame.2
    have v := CalleeTxView.of_marshal marshal
    obtain ⟨pre, rfl⟩ := (counter_run v.bounds (v.mem (pid := pid))).mp run
    exact ⟨bump _ (cell _ _ _), by simp only [bump, SvmState.writeU8, SvmState.readU8, v.mem (pid := pid),
      serializeTxWithLinkedCpi_mem, counterCallee],
      (counter_run v.bounds (serializeTxWithLinkedCpi_mem ..)).mpr ⟨pre, rfl⟩⟩
  wire {mem inv s t sPost} frame same spec _ := by
    obtain ⟨info, L⟩ := (hAdm frame.1).2
    have hSp0 := spec (cpiInfoKey mem info) (by simp [calleeViewMetas, cpiResolved, L.res, L.rw.1])
    have hB := calleeView_writeback_slot0_byte same L.res L.rw.1 L.rw.2
      L.op.2.2.2.2.1 L.op.2.2.1 L.op.2.2.2.2.2 hSp0.1.size
    have hC0 : count (calleeViewChain mem inv) (cpiInfoKey mem info) = mem info.dataPtr := by
      simp [count, Chain.acctOrEmpty, calleeViewChain, cpiResolved, L.res, memBytes,
        byteArrayRead_readByteArray _ _ _ 0 L.op.2.2.1, show (UInt64.ofNat 0 : UInt64) = 0 from rfl]
    exact ⟨⟨info, cpiMetaInfo0 L.res, (hB.trans hSp0.2.1).trans (congrArg (· + 1) hC0)⟩, fun _ _ high _ clean =>
      commitCpiCalleeWritable_outside_single L.pool
        (fun p hp h => ⟨0, List.mem_cons_self, info, cpiMetaInfo0 L.res, L.spans p hp h⟩) high clean⟩
  live {mem inv} admitted := by
    obtain ⟨info, L⟩ := (hAdm admitted).2
    cases hMar : marshalCpiCalleeState pid mem inv with
    | none => simp [marshalCpiCalleeState, marshalCpiCalleeStateWith, L.ok.2] at hMar
    | some s =>
      have v := CalleeTxView.of_marshal hMar
      refine ⟨s, L.ok.1, hMar, ⟨rfl, ⟨by simpa [calleeViewIx, memBytes_size] using L.op.1,
        ⟨cpiInfoKey mem info, true⟩, [], by simp [calleeViewMetas, metaIsWritable, Chain.acctOrEmpty,
          calleeViewChain, cpiResolved, L.res, L.rw.1, memBytes_size, L.op.2.2.1, L.op.2.2.2.1]⟩⟩, fun sPost top => ?_⟩
      obtain ⟨pre, _⟩ := (counter_run v.bounds (serializeTxWithLinkedCpi_mem ..)).mp top
      refine ⟨bump s (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 0)),
        (counter_run v.bounds (v.mem (pid := pid))).mpr ⟨pre, ?_⟩,
        cpiDirectDiffValid_writeU8_slot0 L.res hMar L.rw.1 L.rw.2 (hAdm admitted).1 _⟩
      exact Eq.symm (by rw [cell, u64_add_0, ← canonSpec_accPtr, calleeView_canon L.res, canonSpec_accPtr])
private theorem counterLinkedAdmitted (pid auth caller : Pubkey) : LinkedCpiSpecFwd (counterCallee pid auth)
    ((counterCallee pid auth).Admitted caller) counter 0 (counterContract pid 0) :=
  counterLinkedSpec fun h => ⟨h.1, h.2.2.2⟩
private theorem counterLinkedUnsigned (pid auth caller : Pubkey) : LinkedCpiSpecFwd (counterCallee pid auth)
    (Unsigned (counterCallee pid auth) caller) counter 0 (counterContract pid 0) :=
  counterLinkedSpec fun h => ⟨h.1, h.2.2.2⟩
private abbrev mpCallee : Pubkey := Pubkey.mk 3 0 0 0
private abbrev mpCaller : Pubkey := Pubkey.mk 4 0 0 0
private def mpHCpi : VerifyCpiHandler := calleeLinkedProgramCpiHandler mpCallee counter defaultCpiHandler
private def uCaller : SvmProgram := fun input => do
  let (acct, _, prog, ix, _) ← Input.parse3 input
  SolanaM.require (ix.len ≥ 1) 2
  invokeSigned 112 prog ⟨ix.ptr, 1⟩ [(acct, 1, 0)] [acct] 0 0
private theorem unsigned_linked_witness : let ms := [⟨dK0, true⟩, ⟨dK1, true⟩, ⟨mpCallee, false⟩]
    let linked := [pubkeyToBytes mpCallee]
    let c0 := chainOf [⟨dK0, mpCallee, 1, ⟨#[0]⟩, false⟩, ⟨dK1, mpCaller, 1, ⟨#[7]⟩, false⟩,
      ⟨mpCallee, Pubkey.zero, 1, .empty, true⟩]
    let s0 := serializeTxWithLinkedCpi c0 ms [] ⟨#[0]⟩ mpCaller mpHCpi linked
    let p := accPtr ACC_MEM_LO (txAccSpecs c0 ms []) 0
    s0.linkedCalleeProgs = linked ∧ linked ≠ [] ∧ (match uCaller ACC_MEM_LO s0 with
      | .ok () t => (match t.cpiTrace with
          | [inv] => inv.seedsLen == 0 && cpiModeOf t inv == .committed | _ => false) &&
          ((t.readU64 (p + ABI.accDataLenOffset)).toNat == 1) && (t.mem (AccountView.dataPtr p + 0) == 1) &&
          (count (commitTx c0 ms [] t) dK0 == 1) | .err _ _ => false) = true := ⟨rfl, by decide, by decide +kernel⟩
private def uCallerContract (callerId : Pubkey) (op : UInt8) : OpContract callerId uCaller op where
  Enabled := fun _ _ _ ix _ _ => 0 < ix.size
  Foot := fun ms k => metaIsWritable ms k = true
  Spec := fun c ms sg ix hCpi linked y => y = executeChainTxnWithLinkedCpi c callerId uCaller ms sg ix hCpi linked
  sound _ _ run := by simp only [executeChainTxnWithLinkedCpi, run]
  frame _ _ _ k out _ := by
    simp only [Chain.acctOrEmpty, commitTx_not_writable_eq _ _ _ _ (Bool.eq_false_iff.mpr out)]
private def mpC0 : Chain := chainOf [⟨dK0, mpCallee, 1, ⟨#[0]⟩, false⟩,
  ⟨dK1, mpCaller, 1, ⟨#[7]⟩, false⟩, ⟨mpCallee, Pubkey.zero, 1, .empty, true⟩]
private abbrev mpMsU : List TxAccMeta := [⟨dK0, true⟩, ⟨dK1, false⟩, ⟨mpCallee, false⟩]
private def mpC1 : Chain :=
  executeChainTxnWithLinkedCpi mpC0 mpCaller uCaller mpMsU [] ⟨#[0]⟩ mpHCpi [pubkeyToBytes mpCallee]
private theorem multiProg_c1_eval : (count mpC1 dK0 == 1 && (mpC1.acctOrEmpty dK0).data.size == 1 &&
    (mpC1.acctOrEmpty dK1).data.size == 1 && (mpC1.acctOrEmpty dK0).lamports == 1) = true := by decide +kernel
private theorem multiProg_counter_caller_test :
    let progId : Bool → Pubkey := fun b => bif b then mpCaller else mpCallee
    let disp : Bool → SvmProgram := fun b => bif b then uCaller else counter
    let Adm : Bool → TxPred := fun b c ms sg ix hC l =>
      bif b then c = mpC0 ∧ ms = mpMsU ∧ sg = [] ∧ ix = ⟨#[0]⟩ ∧ hC = mpHCpi ∧ l = [pubkeyToBytes mpCallee]
      else ms.head?.map TxAccMeta.key = some dK0
    let c2 := executeChainTxnWithLinkedCpi mpC1 mpCallee counter dMs [] ⟨#[0]⟩ defaultCpiHandler []
    let c3 := executeChainTxnWithLinkedCpi c2 mpCallee counter dMs [] ⟨#[1]⟩ defaultCpiHandler []
    let AStep : ((UInt8 × UInt8) × Bool) → ((UInt8 × UInt8) × Bool) → Prop := fun p q =>
      (p.2 = false ∧ q = ((p.1.1 + 1, p.1.2), false)) ∨ (p.2 = false ∧ q = (p.1, true)) ∨
        (p.2 = true ∧ q = ((p.1.1 + 1, p.1.2), false))
    let R : Chain → ((UInt8 × UInt8) × Bool) → Prop := fun y p =>
      p = ((count y dK0, count y dK1), false) ∧ (y.acctOrEmpty dK1).lamports = 1
    let GlobalInv : ((UInt8 × UInt8) × Bool) → Prop := fun p => p.1.2 = 7
    TxStep (progId true) (disp true) (Adm true) mpC0 mpC1 ∧ TxStep (progId false) (disp false) (Adm false) mpC1 c2 ∧
      TxStep (progId false) (disp false) (Adm false) c2 c3 ∧
      c3 = c2 ∧ count mpC1 dK0 = 1 ∧ count c2 dK0 = 2 ∧ count c3 dK0 = 2 ∧ count c3 dK1 = 7 ∧
      (∃ tFail, counter ACC_MEM_LO (serializeTxWithLinkedCpi c2 dMs [] ⟨#[1]⟩ mpCallee defaultCpiHandler []) =
        .err 1 tFail ∧ tFail.readU8 (cell c2 dMs []) = 99) ∧
      Star (MultiProgTxStep progId disp Adm) mpC0 c3 ∧
      (∃ a', R c3 a' ∧ GlobalInv a' ∧ Star AStep ((0, 7), false) a') := by
  intro progId disp Adm c2 c3 AStep R GlobalInv
  let K : ∀ b op, OpContract (progId b) (disp b) op := fun b op =>
    match b with | false => (counterContract mpCallee op).toOpContract | true => uCallerContract mpCaller op
  have hB0 : AgaveTxBounds mpC0 mpMsU [] ⟨#[0]⟩ := ⟨by decide, fun m hm => (List.mem_cons.mp hm).elim
    (· ▸ by decide) fun hm => (List.mem_cons.mp hm).elim (· ▸ by decide) (List.mem_singleton.mp · ▸ by decide),
    by decide⟩
  have ⟨⟨⟨hCnt1, hSz10⟩, hSz11⟩, hLam10⟩ : ((count mpC1 dK0 = 1 ∧ (mpC1.acctOrEmpty dK0).data.size = 1) ∧
      (mpC1.acctOrEmpty dK1).data.size = 1) ∧ (mpC1.acctOrEmpty dK0).lamports = 1 := by
    simpa only [Bool.and_eq_true, beq_iff_eq] using multiProg_c1_eval
  have hLam11 : (mpC1.acctOrEmpty dK1).lamports = 1 := by
    have hRO : metaIsWritable mpMsU dK1 = false := by decide
    have hEq : mpC1.accts dK1 = mpC0.accts dK1 := by
      simpa only [mpC1, executeChainTxnWithLinkedCpi] using by
        cases h : uCaller ACC_MEM_LO (serializeTxWithLinkedCpi mpC0 mpMsU [] ⟨#[0]⟩ mpCaller mpHCpi
          [pubkeyToBytes mpCallee]) with
        | err => rfl
        | ok _ s => exact commitTx_readOnly_eq mpC0 mpMsU [] s hRO
    simp [Chain.acctOrEmpty, hEq, mpC0, chainOf]
  obtain ⟨t2, run2, hSt2, hSp2, hFr2⟩ := (counterContract mpCallee 0).txStep (hCpi := defaultCpiHandler)
    (linked := []) (Adm := Adm false) (demoSetup mpCallee mpC1 ⟨#[0]⟩ hSz10 hSz11 (by decide)).bounds rfl rfl
    ⟨rfl, ⟨by decide, ⟨dK0, true⟩, [⟨dK1, true⟩], rfl, rfl, hSz10 ▸ Nat.zero_lt_one, hLam10 ▸ by decide⟩⟩
  have hEq2 : c2 = commitTx mpC1 dMs [] t2 := by simp only [c2, executeChainTxnWithLinkedCpi, run2]
  have hSz20 : (c2.acctOrEmpty dK0).data.size = 1 := hEq2 ▸ (hSp2 dK0 rfl).1.size.trans hSz10
  have hK1Eq2 : c2.acctOrEmpty dK1 = mpC1.acctOrEmpty dK1 :=
    hEq2 ▸ hFr2 dK1 (by simp [counterContract]) fun _ => .inl (hLam11 ▸ by decide)
  have hS2 := demoSetup mpCallee c2 ⟨#[1]⟩ hSz20
    ((congrArg (·.data.size) hK1Eq2).trans hSz11) (by decide)
  have hFail := counter_fail_mut (pid := mpCallee) (hCpi := defaultCpiHandler) (linked := []) hS2.bounds
    ⟨by decide, ⟨dK0, true⟩, [⟨dK1, true⟩], rfl, rfl, hSz20 ▸ Nat.zero_lt_one,
      hEq2 ▸ (hSp2 dK0 rfl).2.2 ▸ hLam10 ▸ by decide⟩ (by decide)
  have ⟨_, hErr, _⟩ := hFail
  have hEq3 : c3 = c2 := by simp only [c3, executeChainTxnWithLinkedCpi, hErr]
  have hSt1 : TxStep (progId true) (disp true) (Adm true) mpC0 mpC1 :=
    .tx mpC0 mpMsU [] ⟨#[0]⟩ mpHCpi [pubkeyToBytes mpCallee] hB0 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hSt3 : TxStep (progId false) (disp false) (Adm false) c2 c3 :=
    .tx c2 dMs [] ⟨#[1]⟩ defaultCpiHandler [] hS2.bounds rfl
  have hTrace : Star (MultiProgTxStep progId disp Adm) mpC0 c3 :=
    (((Star.refl mpC0).snoc (.step true hSt1)).snoc (.step false (hEq2 ▸ hSt2))).snoc (.step false hSt3)
  have sim : MultiProgSim Adm K R AStep := fun b x ms sg ix hC l y a adm rel sp fr => match b with
    | false =>
      have hFrK1 : y.acctOrEmpty dK1 = x.acctOrEmpty dK1 :=
        fr dK1 (fun h => (by decide : dK0 ≠ dK1) (Option.some.inj
          ((adm : Option.map TxAccMeta.key ms.head? = some dK0).symm.trans h))) fun _ =>
          .inl (rel.2 ▸ by decide)
      ⟨((count y dK0, count y dK1), false), ⟨rfl, hFrK1 ▸ rel.2⟩, Star.single (.inl ⟨congrArg Prod.snd rel.1, by
        have hK1 : count y dK1 = count x dK1 := congrArg (fun z : ChainAcct => byteArrayRead z.data 0) hFrK1
        rw [rel.1, (sp dK0 adm).2.1, hK1]⟩)⟩
    | true => by
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := adm
      have hK1 : count y dK1 = count mpC0 dK1 := congrArg (fun z : ChainAcct => byteArrayRead z.data 0)
        (fr dK1 (fun h => absurd (by simpa only [K, uCallerContract, metaIsWritable] using h) (by decide))
          fun h => absurd h (by decide))
      have hY : y = mpC1 := sp
      exact ⟨((count y dK0, count y dK1), false), ⟨rfl, hY ▸ hLam11⟩,
        (Star.single (R := AStep) (b := ((count mpC0 dK0, count mpC0 dK1), true))
          (.inr (.inl ⟨congrArg Prod.snd rel.1, by rw [rel.1]⟩))).trans
          (Star.single (R := AStep) (.inr (.inr ⟨rfl, by
            rw [hK1, hY, hCnt1]
            rfl⟩)))⟩
  have hLam01 : (mpC0.acctOrEmpty dK1).lamports = 1 := by simp [mpC0, chainOf, Chain.acctOrEmpty]
  obtain ⟨a', hR3, hInv3, hPath3⟩ := multiProg_preserves_inv K sim (GlobalInv := GlobalInv)
    (fun _ _ hInv hSt => hSt.elim (·.2 ▸ hInv) (·.elim (·.2 ▸ hInv) (·.2 ▸ hInv)))
    hTrace ⟨rfl, hLam01⟩ rfl
  have hCnt2 : count c2 dK0 = 2 := hEq2 ▸ (hSp2 dK0 rfl).2.1.trans (congrArg (· + 1) hCnt1)
  exact ⟨hSt1, hEq2 ▸ hSt2, hSt3, hEq3, hCnt1, hCnt2, (congrArg (count · dK0) hEq3).trans hCnt2,
    (congrArg (Prod.snd ∘ Prod.fst) hR3.1).symm.trans hInv3, hFail, hTrace, ⟨a', hR3, hInv3, hPath3⟩⟩
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM (Hygiene.auditNamespace "LeanSVM.Verify.OpContractAuto.")
