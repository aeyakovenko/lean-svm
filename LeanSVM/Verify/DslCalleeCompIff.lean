import LeanSVM.Verify.DslCalleeComp
import LeanSVM.Verify.ProgramTrace
import LeanSVM.Verify.DslLiveness

/-!
# LeanSVM.Verify.DslCalleeCompIff

Deliverable for `lean-svm#170` (`lean-svm#128` Item `#3` forward + backward composition):
1. **`CalleeIffContract ι`**: callee contract as DATA (`programId`, `dispatch`, `Valid`,
   `Enabled`, `Eff`, `CpiOk`, `iff`) — built from a callee program's own Audit `iff` promise, with NO
   blanket `Nodup` restriction so repeated CPI accounts (e.g. `[vault, mint, dst, vault]`
   self-authority payout, `#34`) are natively supported!
2. **`CallerPhaseSpec` & Bidirectional `composedStep_iff`**:
   `(okA ↔ A.EnabledA xA ∧ K.Enabled (A.calleeInputs xA)) ∧`
   `(okA → post = K.Eff (A.calleeInputs xA) (A.commitA xA c)) ∧`
   `(¬ okA → post.accts = c.accts)`
   genuinely consuming `K.iff` in BOTH directions (forward AND backward).
3. **`twoProg_composeLiveness`**: composes `DslLiveness.LivenessStage` sequences over
   `twoProgLabeledStep CallerStep CalleeStep ExtStep` and lifts to
   `Star (ProgramTrace.TwoProgStep CalleeStep CallerStep ExtStep)`.
4. **`twoProg_trace`**: instantiates `ProgramTrace.linked_callee_joint_trace_preserves` with
   callee steps discharged by `CalleeIffContract.iff` and caller steps discharged by
   `composedStep_iff` — ZERO hand-written `CoreRely`!
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslCalleeCompIff

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query
open LeanSVM.Verify.DslCalleeComp LeanSVM.Verify.DslLiveness

/-! ### 1. Callee Contract as Data (`CalleeIffContract`) & Bidirectional `composedStep_iff` -/

/-- A callee program's own audited promise packaged as DATA so a caller can cite it without
    importing callee implementation internals or writing memory-level glue.
    `Valid` is per-op and does NOT require blanket `Nodup`, natively permitting repeated CPI
    accounts such as `[vault, mint, dst, vault]` self-authority payouts (`#34`).
    `CpiOk` names the CPI handlers the promise holds under (`#174`): a callee that pays through
    an SPL CPI fails under a handler that rejects it, so it restricts `CpiOk` accordingly. A callee
    that makes no CPI uses the default `fun _ => True`. -/
structure CalleeIffContract (ι : Type) where
  programId : Pubkey
  dispatch  : Ptr → SolanaM Unit
  Valid     : Chain → List TxAccMeta → List Pubkey → ByteArray → Query.Inputs ι → Prop
  Enabled   : Query.Inputs ι → Prop
  Eff       : Query.Inputs ι → Chain → Chain
  CpiOk     : VerifyCpiHandler → Prop := fun _ => True
  iff       : ∀ c metas signers ix hCpi x,
    CpiOk hCpi →
    Valid c metas signers ix x →
    let sPre := serializeTxWithCpi c metas signers ix programId hCpi
    let okB  := ∃ sPost, dispatch ACC_MEM_LO sPre = .ok () sPost
    let post := executeChainTxnWithCpi c programId dispatch metas signers ix hCpi
    (okB ↔ Enabled x) ∧
    (okB → post = Eff x c) ∧
    (¬ okB → post.accts = c.accts)

/-- Caller program phase spec pairing a caller's local commit (`EnabledA`, `commitA`) with a
    named `CalleeIffContract K` (including registered `.committed` `linkedProgs`).
    `calleeMetas` may legitimately contain repeated accounts (e.g. `[vault, mint, dst, vault]`
    for `#34` self-authority payouts) with zero blanket `Nodup` restriction! -/
structure CallerPhaseSpec (ιA ιB : Type) (K : CalleeIffContract ιB) where
  programId     : Pubkey
  dispatch      : Ptr → SolanaM Unit
  ValidA        : Chain → List TxAccMeta → List Pubkey → ByteArray → Query.Inputs ιA → Prop
  EnabledA      : Query.Inputs ιA → Prop
  commitA       : Query.Inputs ιA → Chain → Chain
  calleeInputs  : Query.Inputs ιA → Query.Inputs ιB
  calleeMetas   : List TxAccMeta → List TxAccMeta
  calleeSigners : List Pubkey → List Pubkey
  calleeIx      : ByteArray → ByteArray
  calleeCpi     : VerifyCpiHandler := defaultCpiHandler
  linkedProgs   : List (List UInt8) := [pubkeyToBytes K.programId]
  fallback      : VerifyCpiHandler := defaultCpiHandler
  calleeCpiOk   : K.CpiOk calleeCpi
  calleeValid   : ∀ c metas signers ix xA,
    ValidA c metas signers ix xA →
    K.Valid (commitA xA c) (calleeMetas metas) (calleeSigners signers) (calleeIx ix)
      (calleeInputs xA)
  stepRefines   : ∀ c metas signers ix xA,
    ValidA c metas signers ix xA →
    let hCpi := calleeLinkedProgramCpiHandler K.programId K.dispatch fallback
    let sPre := serializeTxWithLinkedCpi c metas signers ix programId hCpi linkedProgs
    let okA  := ∃ sPost, dispatch ACC_MEM_LO sPre = .ok () sPost
    let post := executeChainTxnWithLinkedCpi c programId dispatch metas signers ix hCpi linkedProgs
    let cMid := commitA xA c
    let sPreB := serializeTxWithCpi cMid (calleeMetas metas) (calleeSigners signers)
      (calleeIx ix) K.programId calleeCpi
    let okB   := ∃ sPostB, K.dispatch ACC_MEM_LO sPreB = .ok () sPostB
    let postB := executeChainTxnWithCpi cMid K.programId K.dispatch (calleeMetas metas)
      (calleeSigners signers) (calleeIx ix) calleeCpi
    (okA ↔ EnabledA xA ∧ okB) ∧
    (okA → post = postB) ∧
    (¬ okA → post.accts = c.accts)

/-- **Bidirectional Composed Step (`composedStep_iff`)**:
    Combines caller `A` with callee contract `K` (as DATA, not a hypothesis!) into ONE
    bidirectional step:
    - Forward & backward acceptance: `okA ↔ A.EnabledA xA ∧ K.Enabled (A.calleeInputs xA)`,
    - Exact composed post-state: `okA → post = K.Eff (A.calleeInputs xA) (A.commitA xA c)`,
    - Atomic revert frame: `¬ okA → post.accts = c.accts`. -/
theorem composedStep_iff {ιA ιB : Type} {K : CalleeIffContract ιB}
    (A : CallerPhaseSpec ιA ιB K) (c : Chain) (metas : List TxAccMeta)
    (signers : List Pubkey) (ix : ByteArray) (xA : Query.Inputs ιA)
    (hValidA : A.ValidA c metas signers ix xA) :
    let hCpi := calleeLinkedProgramCpiHandler K.programId K.dispatch A.fallback
    let sPre := serializeTxWithLinkedCpi c metas signers ix A.programId hCpi A.linkedProgs
    let okA  := ∃ sPost, A.dispatch ACC_MEM_LO sPre = .ok () sPost
    let post := executeChainTxnWithLinkedCpi c A.programId A.dispatch metas signers ix
      hCpi A.linkedProgs
    (okA ↔ A.EnabledA xA ∧ K.Enabled (A.calleeInputs xA)) ∧
    (okA → post = K.Eff (A.calleeInputs xA) (A.commitA xA c)) ∧
    (¬ okA → post.accts = c.accts) := by
  obtain ⟨hIffA, hPostA, hRevA⟩ := A.stepRefines c metas signers ix xA hValidA
  have hValidB := A.calleeValid c metas signers ix xA hValidA
  obtain ⟨hIffB, hPostB, _⟩ :=
    K.iff (A.commitA xA c) (A.calleeMetas metas) (A.calleeSigners signers) (A.calleeIx ix)
      A.calleeCpi (A.calleeInputs xA) A.calleeCpiOk hValidB
  refine ⟨?_, ?_, hRevA⟩
  · constructor
    · intro hOk
      obtain ⟨hEnA, hOkB⟩ := hIffA.mp hOk
      exact ⟨hEnA, hIffB.mp hOkB⟩
    · rintro ⟨hEnA, hEnB⟩
      exact hIffA.mpr ⟨hEnA, hIffB.mpr hEnB⟩
  · intro hOk
    have hOkB := (hIffA.mp hOk).2
    exact (hPostA hOk).trans (hPostB hOkB)

/-- Forward corollary of `composedStep_iff`: whenever both caller and callee preconditions hold,
    the composed transaction succeeds and reaches `K.Eff (A.calleeInputs xA) (A.commitA xA c)`! -/
theorem composedStep_forward {ιA ιB : Type} {K : CalleeIffContract ιB}
    (A : CallerPhaseSpec ιA ιB K) {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {xA : Query.Inputs ιA}
    (hValidA : A.ValidA c metas signers ix xA)
    (hEnA : A.EnabledA xA) (hEnB : K.Enabled (A.calleeInputs xA)) :
    let hCpi := calleeLinkedProgramCpiHandler K.programId K.dispatch A.fallback
    let sPre := serializeTxWithLinkedCpi c metas signers ix A.programId hCpi A.linkedProgs
    (∃ sPost, A.dispatch ACC_MEM_LO sPre = .ok () sPost) ∧
    executeChainTxnWithLinkedCpi c A.programId A.dispatch metas signers ix hCpi A.linkedProgs =
      K.Eff (A.calleeInputs xA) (A.commitA xA c) := by
  obtain ⟨hIff, hPost, _⟩ := composedStep_iff A c metas signers ix xA hValidA
  have hOk := hIff.mpr ⟨hEnA, hEnB⟩
  exact ⟨hOk, hPost hOk⟩

/-- **Verified CPI Handler Bridge (`callerPhaseSpec_of_verifiedCpi`)**:
    Connects a real `VerifiedCpiHandler2` + `BoundCpiSpecExt` caller (`dispatch = h.entry clock
    dupErr` with `h.after = spec.toAfter`) directly to `CallerPhaseSpec`, discharging
    `stepRefines` (including the atomic revert frame via `executeChainTxnWithLinkedCpi_err_eq`)
    from the real handler execution semantics! -/
def callerPhaseSpec_of_verifiedCpi
    {n : Nat} {len : UInt64} {α β ιB : Type}
    (h : LeanSVM.Verify.VerifiedCpiHandler.VerifiedCpiHandler2 (Fin n) len α β)
    (spec : LeanSVM.Verify.DslBoundCpiExt.BoundCpiSpecExt (Fin n) α β)
    (_hAfter : h.after = spec.toAfter)
    (programId : Pubkey) (dispatch : Ptr → SolanaM Unit)
    (clock : SolanaM UInt64) (dupErr : UInt64)
    (hEntryEq : dispatch = h.entry clock dupErr)
    (K : CalleeIffContract ιB)
    (ValidA : Chain → List TxAccMeta → List Pubkey → ByteArray → Query.Inputs (Fin n) → Prop)
    (EnabledA : Query.Inputs (Fin n) → Prop)
    (commitA : Query.Inputs (Fin n) → Chain → Chain)
    (calleeInputs : Query.Inputs (Fin n) → Query.Inputs ιB)
    (calleeMetas : List TxAccMeta → List TxAccMeta)
    (calleeSigners : List Pubkey → List Pubkey)
    (calleeIx : ByteArray → ByteArray)
    (calleeCpi : VerifyCpiHandler := defaultCpiHandler)
    (linkedProgs : List (List UInt8) := [pubkeyToBytes K.programId])
    (fallback : VerifyCpiHandler := defaultCpiHandler)
    (calleeCpiOk : K.CpiOk calleeCpi)
    (calleeValid : ∀ c metas signers ix xA,
      ValidA c metas signers ix xA →
      K.Valid (commitA xA c) (calleeMetas metas) (calleeSigners signers) (calleeIx ix)
        (calleeInputs xA))
    (hForward : ∀ c metas signers ix xA sPost,
      ValidA c metas signers ix xA →
      let hCpi := calleeLinkedProgramCpiHandler K.programId K.dispatch fallback
      let sPre := serializeTxWithLinkedCpi c metas signers ix programId hCpi linkedProgs
      h.entry clock dupErr ACC_MEM_LO sPre = .ok () sPost →
      let cMid := commitA xA c
      let sPreB := serializeTxWithCpi cMid (calleeMetas metas) (calleeSigners signers)
        (calleeIx ix) K.programId calleeCpi
      EnabledA xA ∧
      (∃ sPostB, K.dispatch ACC_MEM_LO sPreB = .ok () sPostB) ∧
      commitTx c metas signers sPost =
        executeChainTxnWithCpi cMid K.programId K.dispatch (calleeMetas metas)
          (calleeSigners signers) (calleeIx ix) calleeCpi)
    (hBackward : ∀ c metas signers ix xA,
      ValidA c metas signers ix xA →
      let hCpi := calleeLinkedProgramCpiHandler K.programId K.dispatch fallback
      let sPre := serializeTxWithLinkedCpi c metas signers ix programId hCpi linkedProgs
      let cMid := commitA xA c
      let sPreB := serializeTxWithCpi cMid (calleeMetas metas) (calleeSigners signers)
        (calleeIx ix) K.programId calleeCpi
      EnabledA xA →
      (∃ sPostB, K.dispatch ACC_MEM_LO sPreB = .ok () sPostB) →
      ∃ sPost, h.entry clock dupErr ACC_MEM_LO sPre = .ok () sPost) :
    CallerPhaseSpec (Fin n) ιB K where
  programId := programId
  dispatch := dispatch
  ValidA := ValidA
  EnabledA := EnabledA
  commitA := commitA
  calleeInputs := calleeInputs
  calleeMetas := calleeMetas
  calleeSigners := calleeSigners
  calleeIx := calleeIx
  calleeCpi := calleeCpi
  linkedProgs := linkedProgs
  fallback := fallback
  calleeCpiOk := calleeCpiOk
  calleeValid := calleeValid
  stepRefines := by
    intro c metas signers ix xA hVal
    let hCpi := calleeLinkedProgramCpiHandler K.programId K.dispatch fallback
    let sPre := serializeTxWithLinkedCpi c metas signers ix programId hCpi linkedProgs
    refine ⟨?_, ?_, ?_⟩
    · constructor
      · rintro ⟨sPost, hOk⟩
        rw [hEntryEq] at hOk
        obtain ⟨hEnA, hOkB, _⟩ := hForward c metas signers ix xA sPost hVal hOk
        exact ⟨hEnA, hOkB⟩
      · rintro ⟨hEnA, hOkB⟩
        obtain ⟨sPost, hOk⟩ := hBackward c metas signers ix xA hVal hEnA hOkB
        exact ⟨sPost, hEntryEq.symm ▸ hOk⟩
    · rintro ⟨sPost, hOk⟩
      have hOkE : h.entry clock dupErr ACC_MEM_LO sPre = .ok () sPost := by
        rw [← hEntryEq]
        exact hOk
      obtain ⟨_, _, hCommit⟩ := hForward c metas signers ix xA sPost hVal hOkE
      unfold executeChainTxnWithLinkedCpi
      dsimp only
      rw [hOk]
      exact hCommit
    · intro hNotOk
      cases hRun : dispatch ACC_MEM_LO sPre with
      | ok u sPost =>
        cases u
        exact absurd ⟨sPost, hRun⟩ hNotOk
      | err code sErr =>
        rw [executeChainTxnWithLinkedCpi_err_eq hRun]

/-! ### 2. Two-Program Liveness (`twoProg_composeLiveness`) -/

/-- Event tag for labeled two-program traces (`caller ∪ callee ∪ ext`). -/
inductive TwoProgTag where
  | caller
  | callee
  | ext
  deriving DecidableEq, Repr

/-- Labeled step relation lifting `(CallerStep, CalleeStep, ExtStep)` into `DslLiveness`. -/
def twoProgLabeledStep {C : Type} (CallerStep CalleeStep ExtStep : C → C → Prop) :
    C → TwoProgTag → C → Prop
  | c1, .caller, c2 => CallerStep c1 c2
  | c1, .callee, c2 => CalleeStep c1 c2
  | c1, .ext,    c2 => ExtStep c1 c2

/-- Every labeled `ReachChain (twoProgLabeledStep CallerStep CalleeStep ExtStep)` embeds directly
    into `ProgramTrace.Star (ProgramTrace.TwoProgStep CalleeStep CallerStep ExtStep)`! -/
theorem reachChain_to_star_twoProg {C : Type} {CallerStep CalleeStep ExtStep : C → C → Prop}
    {c0 cN : C} {tr : List TwoProgTag}
    (hR : ReachChain (twoProgLabeledStep CallerStep CalleeStep ExtStep) c0 cN tr) :
    Star (TwoProgStep CalleeStep CallerStep ExtStep) c0 cN := by
  induction hR with
  | nil c => exact .refl c
  | @cons s0 s1 s2 ev _ hStep _ ih =>
    have hOne : TwoProgStep CalleeStep CallerStep ExtStep s0 s1 := by
      cases ev with
      | caller => exact .mod hStep
      | callee => exact .core hStep
      | ext    => exact .ext hStep
    exact (Star.single hOne).trans ih

/-- **Two-Program Liveness Composition (`twoProg_composeLiveness`)**:
    Composes two `LivenessStage` stages over `twoProgLabeledStep CallerStep CalleeStep ExtStep`
    (e.g. request + wait → composed exit payout) and yields BOTH an explicit labeled `ReachChain`
    AND a `Star (ProgramTrace.TwoProgStep CalleeStep CallerStep ExtStep)` witness! -/
theorem twoProg_composeLiveness {C : Type}
    {CallerStep CalleeStep ExtStep : C → C → Prop}
    {P0 P1 P2 : C → Prop} {R1 R2 R : C → C → Prop}
    (st1 : LivenessStage (twoProgLabeledStep CallerStep CalleeStep ExtStep) P0 P1 R1)
    (st2 : LivenessStage (twoProgLabeledStep CallerStep CalleeStep ExtStep) P1 P2 R2)
    (hRel : ∀ c0 c1 c2, P0 c0 → P1 c1 → P2 c2 → R1 c0 c1 → R2 c1 c2 → R c0 c2) :
    ∀ c0, P0 c0 →
      ∃ cFinal tr,
        ReachChain (twoProgLabeledStep CallerStep CalleeStep ExtStep) c0 cFinal tr ∧
        Star (TwoProgStep CalleeStep CallerStep ExtStep) c0 cFinal ∧
        P2 cFinal ∧ R c0 cFinal := by
  intro c0 h0
  obtain ⟨c1, tr1, hR1, h1, hRel1⟩ := st1.run c0 h0
  obtain ⟨c2, tr2, hR2, h2, hRel2⟩ := st2.run c1 h1
  have hR := hR1.trans hR2
  exact ⟨c2, tr1 ++ tr2, hR, reachChain_to_star_twoProg hR, h2, hRel c0 c1 c2 h0 h1 h2 hRel1 hRel2⟩

/-- 3-stage two-program liveness composition (e.g. `request → slotAdvance → composedExit`). -/
theorem twoProg_composeLiveness3 {C : Type}
    {CallerStep CalleeStep ExtStep : C → C → Prop}
    {P0 P1 P2 P3 : C → Prop} {R1 R2 R3 R : C → C → Prop}
    (st1 : LivenessStage (twoProgLabeledStep CallerStep CalleeStep ExtStep) P0 P1 R1)
    (st2 : LivenessStage (twoProgLabeledStep CallerStep CalleeStep ExtStep) P1 P2 R2)
    (st3 : LivenessStage (twoProgLabeledStep CallerStep CalleeStep ExtStep) P2 P3 R3)
    (hRel : ∀ c0 c1 c2 c3, P0 c0 → P1 c1 → P2 c2 → P3 c3 →
      R1 c0 c1 → R2 c1 c2 → R3 c2 c3 → R c0 c3) :
    ∀ c0, P0 c0 →
      ∃ cFinal tr,
        ReachChain (twoProgLabeledStep CallerStep CalleeStep ExtStep) c0 cFinal tr ∧
        Star (TwoProgStep CalleeStep CallerStep ExtStep) c0 cFinal ∧
        P3 cFinal ∧ R c0 cFinal := by
  intro c0 h0
  obtain ⟨c1, tr1, hR1, h1, hRel1⟩ := st1.run c0 h0
  obtain ⟨c2, tr2, hR2, h2, hRel2⟩ := st2.run c1 h1
  obtain ⟨c3, tr3, hR3, h3, hRel3⟩ := st3.run c2 h2
  have hR := (hR1.trans hR2).trans hR3
  exact ⟨c3, tr1 ++ tr2 ++ tr3, hR, reachChain_to_star_twoProg hR, h3,
    hRel c0 c1 c2 c3 h0 h1 h2 h3 hRel1 hRel2 hRel3⟩

/-- Build a 1-step `LivenessStage` for a caller step directly from `composedStep_forward`! -/
theorem callerStage_of_composedStep {ιA ιB : Type} {K : CalleeIffContract ιB}
    (A : CallerPhaseSpec ιA ιB K) {CalleeStep ExtStep : Chain → Chain → Prop}
    {Pre Post : Chain → Prop} {Rel : Chain → Chain → Prop}
    (metas : Chain → List TxAccMeta) (signers : Chain → List Pubkey)
    (ix : Chain → ByteArray) (xA : Chain → Query.Inputs ιA)
    (hVal : ∀ c, Pre c → A.ValidA c (metas c) (signers c) (ix c) (xA c))
    (hEnA : ∀ c, Pre c → A.EnabledA (xA c))
    (hEnB : ∀ c, Pre c → K.Enabled (A.calleeInputs (xA c)))
    (hPost : ∀ c, Pre c → Post (K.Eff (A.calleeInputs (xA c)) (A.commitA (xA c) c)))
    (hRel : ∀ c, Pre c → Rel c (K.Eff (A.calleeInputs (xA c)) (A.commitA (xA c) c))) :
    let CallerStep : Chain → Chain → Prop := fun c c' =>
      ∃ ms sg d x,
        A.ValidA c ms sg d x ∧
        c' = executeChainTxnWithLinkedCpi c A.programId A.dispatch ms sg d
          (calleeLinkedProgramCpiHandler K.programId K.dispatch A.fallback) A.linkedProgs
    LivenessStage (twoProgLabeledStep CallerStep CalleeStep ExtStep) Pre Post Rel := by
  intro CallerStep
  refine ⟨fun c0 h0 => ?_⟩
  have hFwd := composedStep_forward A (hVal c0 h0) (hEnA c0 h0) (hEnB c0 h0)
  let c1 := K.Eff (A.calleeInputs (xA c0)) (A.commitA (xA c0) c0)
  have hStep : twoProgLabeledStep CallerStep CalleeStep ExtStep c0 .caller c1 :=
    ⟨metas c0, signers c0, ix c0, xA c0, hVal c0 h0, hFwd.2.symm⟩
  exact ⟨c1, [.caller], .single hStep, hPost c0 h0, hRel c0 h0⟩

/-! ### 3. Two-Program Trace (`twoProg_trace` via `linked_callee_joint_trace_preserves`) -/

/-- Direct callee step relation parameterized by a `CalleeIffContract K`, under a CPI handler
    the contract covers (`K.CpiOk`). -/
def CalleeStepOf {ιB : Type} (K : CalleeIffContract ιB) (c c' : Chain) : Prop :=
  ∃ metas signers ix hCpi xB,
    K.CpiOk hCpi ∧
    K.Valid c metas signers ix xB ∧
    c' = executeChainTxnWithCpi c K.programId K.dispatch metas signers ix hCpi

/-- Composed caller step relation parameterized by `CallerPhaseSpec A` × `CalleeIffContract K`. -/
def CallerStepOf {ιA ιB : Type} {K : CalleeIffContract ιB} (A : CallerPhaseSpec ιA ιB K)
    (c c' : Chain) : Prop :=
  ∃ metas signers ix xA,
    A.ValidA c metas signers ix xA ∧
    c' = executeChainTxnWithLinkedCpi c A.programId A.dispatch metas signers ix
      (calleeLinkedProgramCpiHandler K.programId K.dispatch A.fallback) A.linkedProgs

/-- **Two-Program Joint Trace Preservation (`twoProg_trace`)**:
    Instantiates `ProgramTrace.linked_callee_joint_trace_preserves` with:
    - Callee steps discharged directly by `K.iff` (`K.Eff` on success, `accts` unchanged on revert),
    - Caller steps discharged directly by `composedStep_iff` (`K.Eff ∘ A.commitA` on success,
      `accts` unchanged on revert),
    - External steps discharged by `hExtPres`.
    ZERO hand-written `CoreRely`! -/
theorem twoProg_trace {ιA ιB : Type} {K : CalleeIffContract ιB}
    (A : CallerPhaseSpec ιA ιB K) (ExtStep : Chain → Chain → Prop)
    (Genesis JointInv : Chain → Prop)
    (hGen : ∀ c0, Genesis c0 → JointInv c0)
    (hAcctsEq : ∀ c c', JointInv c → c'.accts = c.accts → JointInv c')
    (hCalleeEff : ∀ c xB, JointInv c → K.Enabled xB → JointInv (K.Eff xB c))
    (hCallerEff : ∀ c xA, JointInv c → A.EnabledA xA → K.Enabled (A.calleeInputs xA) →
      JointInv (K.Eff (A.calleeInputs xA) (A.commitA xA c)))
    (hExtPres : ∀ c1 c2, ExtStep c1 c2 → JointInv c1 → JointInv c2)
    {c0 cN : Chain} (hG0 : Genesis c0)
    (hTr : Star (TwoProgStep (CalleeStepOf K) (CallerStepOf A) ExtStep) c0 cN) :
    JointInv cN := by
  let CoreContract : Chain → Chain → Prop := fun c1 c2 =>
    c2.accts = c1.accts ∨ ∃ xB, K.Enabled xB ∧ c2 = K.Eff xB c1
  refine linked_callee_joint_trace_preserves (CalleeStepOf K) (CallerStepOf A) ExtStep
    CoreContract JointInv ?_ ?_ hExtPres hTr (hGen c0 hG0)
  · intro c1 c2 hStep
    obtain ⟨metas, signers, ix, hCpi, xB, hCpiOk, hValid, rfl⟩ := hStep
    obtain ⟨hIffB, hPostB, hRevB⟩ := K.iff c1 metas signers ix hCpi xB hCpiOk hValid
    by_cases hOk : ∃ sPost, K.dispatch ACC_MEM_LO
        (serializeTxWithCpi c1 metas signers ix K.programId hCpi) = .ok () sPost
    · have hEnB := hIffB.mp hOk
      have hEq := hPostB hOk
      exact ⟨Or.inr ⟨xB, hEnB, hEq⟩, fun hInv => hEq ▸ hCalleeEff c1 xB hInv hEnB⟩
    · have hRev := hRevB hOk
      exact ⟨Or.inl hRev, fun hInv => hAcctsEq c1 _ hInv hRev⟩
  · intro _ c1 c2 hStep hInv
    obtain ⟨metas, signers, ix, xA, hValA, rfl⟩ := hStep
    obtain ⟨hIffA, hPostA, hRevA⟩ := composedStep_iff A c1 metas signers ix xA hValA
    by_cases hOk : ∃ sPost, A.dispatch ACC_MEM_LO
        (serializeTxWithLinkedCpi c1 metas signers ix A.programId
          (calleeLinkedProgramCpiHandler K.programId K.dispatch A.fallback) A.linkedProgs) =
        .ok () sPost
    · obtain ⟨hEnA, hEnB⟩ := hIffA.mp hOk
      rw [hPostA hOk]
      exact hCallerEff c1 xA hInv hEnA hEnB
    · exact hAcctsEq c1 _ hInv (hRevA hOk)

end LeanSVM.Verify.DslCalleeCompIff

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslCalleeCompIff."
