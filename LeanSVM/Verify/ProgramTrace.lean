/-
  LeanSVM.Verify.ProgramTrace
  Generic Parameterized Multi-Transaction Agave Trace, Invariant Fold,
  Telescoping Ledger, and W1 `SanitizedTx` Lift:
    1. `SvmProgram`, `ProgramAgaveStep`, & `ProgramAgaveTrace` (W2 `CpiPolicyAgave` +
       W3 `AgaveExternalIxStep`), with `executeChainTxnWithCpi_slot`, `trace_nil`,
       `trace_single`, `trace_trans`, `toExtendedChainStep`, `toExtendedChainTrace`,
       `externalTx_preserves_progOwned`, `slot_mono`, and `KeyNeverSigns` / `signer_not_mem`.
    2. Generic Invariant Preservation Folds (`trace_preserves_inv`,
       `trace_preserves_inv_of_step`, `trace_preserves_inv_of_summary`).
    3. Generic Telescoping Ledger (`TraceLedger`, `trace_telescoping_sum`,
       `trace_telescoping_balance_le`, `trace_telescoping_nat_le`,
       `trace_telescoping_nat_ge`, `trace_telescoping_mono`, `trace_telescoping_antitone`,
       `programTrace_telescoping_sum`, `programTrace_telescoping_nat_le`).
    4. Generic W1 `SanitizedTx` / `execMultiIxTx` Lift (`execCompiledIxs_to_programTrace`,
       `multiIxTx_to_programTrace`, `singleIxTx_to_programTrace`,
       `multiIxTx_preserves_of_programTrace_inv`).

  Strictly pure Lean 4 kernel proofs (`[propext, Classical.choice, Quot.sound]` only):
  ZERO `sorry`, ZERO `axiom`, ZERO `bv_decide`, ZERO `native_decide`, ZERO heartbeat bumps.
-/
import LeanSVM.Verify.MessageLayer
import LeanSVM.Verify.CommitLift

namespace LeanSVM.Verify

open LeanSVM

/-! ===========================================================================
    SECTION 1: `SvmProgram`, `ProgramAgaveStep`, & `ProgramAgaveTrace`
    =========================================================================== -/

/-- Type alias for a compiled Lean 4 Solana program entrypoint (`Ptr → SolanaM Unit`). -/
abbrev SvmProgram := Ptr → SolanaM Unit

/-- Write a 32-byte `Pubkey` into raw memory at `dst`. -/
def memWritePubkey (mem : UInt64 → UInt8) (dst : UInt64) (pk : Pubkey) : UInt64 → UInt8 :=
  memWriteU64 (memWriteU64 (memWriteU64 (memWriteU64 mem dst pk.w0) (dst + 8) pk.w1)
    (dst + 16) pk.w2) (dst + 24) pk.w3

/-- `executeChainTxnWithCpi` never changes `c.slot`. -/
theorem executeChainTxnWithCpi_slot (c : Chain) (progId : Pubkey)
    (entrypoint : Ptr → SolanaM Unit) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (hCpi : VerifyCpiHandler) :
    (executeChainTxnWithCpi c progId entrypoint metas signers ix hCpi).slot = c.slot := by
  unfold executeChainTxnWithCpi
  dsimp only
  cases entrypoint ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) with
  | err _ _ => rfl
  | ok u sPost =>
    cases u
    rfl

/-- Helper: key `u` can never appear as a verified transaction or inbound-CPI signer when
    `¬ allowedSigners u` and `u` is either on-curve or excluded from `allowedInboundPdas`. -/
def KeyNeverSigns (isOffCurve : IsOffCurvePda)
    (allowedSigners allowedInboundPdas : Pubkey → Prop) (u : Pubkey) : Prop :=
  ¬ allowedSigners u ∧ (¬ isOffCurve u ∨ ¬ allowedInboundPdas u)

theorem keyNeverSigns_not_mem_extended
    {isOffCurve : IsOffCurvePda} {allowedSigners allowedInboundPdas : Pubkey → Prop}
    {u : Pubkey} {signers : List Pubkey}
    (hU : KeyNeverSigns isOffCurve allowedSigners allowedInboundPdas u)
    (hSign : ExtendedSignerOk isOffCurve allowedSigners allowedInboundPdas signers) :
    u ∉ signers := fun hMem => by
  rcases hSign u hMem with ⟨hAlw, _⟩ | ⟨hInb, hOff⟩
  · exact hU.1 hAlw
  · rcases hU.2 with hOn | hNotInb
    · exact hOn hOff
    · exact hNotInb hInb

/-- Helper: derive `AgaveExternalEffects` directly from `AgaveExternalIxStep` for any `extProgId ≠ progId`. -/
theorem agaveExternalIxStep_to_agaveExternalEffects
    {progId extProgId : Pubkey} {isOffCurve : IsOffCurvePda}
    {isProgPda allowedSigners : Pubkey → Prop} {c c' : Chain}
    (hNe : extProgId ≠ progId)
    (hExt : PlainExternalIxStep extProgId isOffCurve isProgPda allowedSigners c c') :
    AgaveExternalEffects progId isOffCurve isProgPda allowedSigners c c' := by
  refine ⟨fun k a hGet hOwn => hExt.ownerRule k a hGet (by rw [hOwn]; exact hNe.symm),
          fun k a' hNone hSome hOwn => hExt.assignZeroInit progId k a' hNe.symm (Or.inl hNone) hSome hOwn,
          fun k a hGet hInit hOwnNoSign hDelNoSign hCloseNoSign => ?_,
          hExt.slotMono⟩
  by_cases hSpl : extProgId = splTokenProgId
  · obtain ⟨signers, hValid, hRule⟩ := hExt.plainTokenRule hSpl
    rcases hRule k a hGet hInit with
      ⟨a', hPost, hInit', hM, hO, hDO, hD, hCO, hC, hAmt, _, _⟩ | hOwnIn | ⟨hDelNz, hDelIn⟩ | ⟨hClsNz, hClsIn⟩
    · exact ⟨a', hPost, hInit', hM, hO, hDO, hD, hCO, hC, hAmt⟩
    · exact absurd hOwnNoSign (hValid a.splOwner hOwnIn)
    · rcases hDelNoSign with hZ | hCannot
      · exact absurd hZ hDelNz
      · exact absurd hCannot (hValid a.splDelegate hDelIn)
    · rcases hCloseNoSign with hZ | hCannot
      · exact absurd hZ hClsNz
      · exact absurd hCannot (hValid a.splCloseAuth hClsIn)
  · obtain ⟨lam', _, hPost⟩ := hExt.ownerRule k a hGet (by rw [hInit.1]; exact Ne.symm hSpl)
    exact ⟨{ a with lamports := lam' }, hPost, hInit, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _⟩

/-- **Generic Agave Program Chain Step (`ProgramAgaveStep`)**:
    Covers all 5 real Solana runtime transitions for ANY program `(progId, prog)`:
    1. `tick`: slot advance with unchanged accounts,
    2. `externalTx` (**W3**): ANY external program `extProgId ≠ progId` obeying
       `MessageLayer.AgaveExternalIxStep` (automatically preserving `progId`-owned accounts),
    3. `targetTx`: top-level user transaction invoking `prog` under `AgaveTxBounds` and `defaultCpiHandler`,
    4. `inboundCpi`: authorized external program PDA invoking `prog` via CPI under `AgaveTxBounds`,
    5. `matcherTx` (**W2**): instruction satisfying `matcherIxGuard ix` invoking `prog` with ANY
       arbitrary external CPI callee obeying `CpiPolicyAgave progId hCpi`.

    ONE INSTRUCTION PER TRANSACTION. For new promises use `Transactions`
    (`LeanSVM.Verify.Transaction`, `#185`). -/
inductive ProgramAgaveStep (progId : Pubkey) (prog : SvmProgram)
    (isOffCurve : IsOffCurvePda)
    (isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop)
    (matcherIxGuard : ByteArray → Prop := fun _ => True) :
    Chain → Chain → List Pubkey → Prop where
  | tick {c c' : Chain}
      (hSlot : c.slot.toNat ≤ c'.slot.toNat)
      (hAccts : c'.accts = c.accts) :
      ProgramAgaveStep progId prog isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c c' []
  | externalTx {c c' : Chain} (extProgId : Pubkey)
      (hNe : extProgId ≠ progId)
      (hExt : PlainExternalIxStep extProgId isOffCurve isProgPda allowedSigners c c') :
      ProgramAgaveStep progId prog isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c c' []
  | targetTx (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
      (hB : AgaveTxBounds c metas signers ix)
      (hSign : ∀ k ∈ signers, allowedSigners k ∧ ¬ isOffCurve k) :
      ProgramAgaveStep progId prog isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c
        (executeChainTxnWithCpi c progId prog metas signers ix defaultCpiHandler)
        signers
  | inboundCpi (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
      (hB : AgaveTxBounds c metas signers ix)
      (hSign : ExtendedSignerOk isOffCurve allowedSigners allowedInboundPdas signers) :
      ProgramAgaveStep progId prog isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c
        (executeChainTxnWithCpi c progId prog metas signers ix defaultCpiHandler)
        signers
  | matcherTx (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
      (hCpi : VerifyCpiHandler)
      (hPol : CpiPolicyAgave progId hCpi)
      (hGuard : matcherIxGuard ix)
      (hB : AgaveTxBounds c metas signers ix)
      (hSign : ExtendedSignerOk isOffCurve allowedSigners allowedInboundPdas signers) :
      ProgramAgaveStep progId prog isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c
        (executeChainTxnWithCpi c progId prog metas signers ix hCpi)
        signers

/-- Every `ProgramAgaveStep.externalTx` automatically preserves all `progId`-owned accounts
    (`owner`, `data`, `executable` unchanged; `lamports` non-decreasing). -/
theorem ProgramAgaveStep.externalTx_preserves_progOwned
    {progId extProgId : Pubkey} {isOffCurve : IsOffCurvePda}
    {isProgPda allowedSigners : Pubkey → Prop} {c c' : Chain}
    (hNe : extProgId ≠ progId)
    (hExt : AgaveExternalIxStep extProgId isOffCurve isProgPda allowedSigners c c')
    {k : Pubkey} {a : ChainAcct} (hGet : c.accts k = some a) (hOwn : a.owner = progId) :
    ∃ lam', a.lamports.toNat ≤ lam'.toNat ∧ c'.accts k = some { a with lamports := lam' } :=
  hExt.ownerRule k a hGet (by rw [hOwn]; exact hNe.symm)

/-- Every `ProgramAgaveStep` embeds directly into `LeanSVM.Verify.ExtendedChainStep`. -/
theorem ProgramAgaveStep.toExtendedChainStep
    {progId : Pubkey} {prog : SvmProgram} {isOffCurve : IsOffCurvePda}
    {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {matcherIxGuard : ByteArray → Prop}
    {c1 c2 : Chain} {signers : List Pubkey}
    (hS : ProgramAgaveStep progId prog isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c1 c2 signers) :
    ExtendedChainStep progId prog isOffCurve isProgPda allowedSigners allowedInboundPdas c1 c2 := by
  cases hS with
  | tick hSlot hAccts => exact ExtendedChainStep.tick hSlot hAccts
  | externalTx _ hNe hExt => exact agaveExternalIxStep_implies_extendedChainStep hNe hExt
  | targetTx metas signers ix _ hSign =>
    exact ExtendedChainStep.targetTx c1 metas signers ix defaultCpiHandler
      (defaultCpiHandler_satisfies_cpiPolicyAgave progId) hSign
  | inboundCpi metas signers ix _ hSign =>
    exact ExtendedChainStep.inboundCpi c1 metas signers ix defaultCpiHandler
      (defaultCpiHandler_satisfies_cpiPolicyAgave progId) hSign
  | matcherTx metas signers ix hCpi hPol _ _ hSign =>
    exact ExtendedChainStep.inboundCpi c1 metas signers ix hCpi hPol hSign

/-- Slot monotonicity across every `ProgramAgaveStep`. -/
theorem ProgramAgaveStep.slot_mono
    {progId : Pubkey} {prog : SvmProgram} {isOffCurve : IsOffCurvePda}
    {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {matcherIxGuard : ByteArray → Prop}
    {c1 c2 : Chain} {signers : List Pubkey}
    (hS : ProgramAgaveStep progId prog isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c1 c2 signers) :
    c1.slot.toNat ≤ c2.slot.toNat := by
  cases hS with
  | tick hSlot _ => exact hSlot
  | externalTx _ _ hExt => exact hExt.slotMono
  | targetTx _ _ _ _ _ => rw [executeChainTxnWithCpi_slot]; exact Nat.le_refl _
  | inboundCpi _ _ _ _ _ => rw [executeChainTxnWithCpi_slot]; exact Nat.le_refl _
  | matcherTx _ _ _ _ _ _ _ _ => rw [executeChainTxnWithCpi_slot]; exact Nat.le_refl _

/-- Any key satisfying `KeyNeverSigns` is never in `signers` on any `ProgramAgaveStep`. -/
theorem ProgramAgaveStep.signer_not_mem
    {progId : Pubkey} {prog : SvmProgram} {isOffCurve : IsOffCurvePda}
    {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {matcherIxGuard : ByteArray → Prop}
    {c1 c2 : Chain} {signers : List Pubkey} {u : Pubkey}
    (hU : KeyNeverSigns isOffCurve allowedSigners allowedInboundPdas u)
    (hS : ProgramAgaveStep progId prog isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c1 c2 signers) :
    u ∉ signers := by
  cases hS with
  | tick _ _ => simp
  | externalTx _ _ _ => simp
  | targetTx _ _ _ _ hSign => intro hMem; exact hU.1 (hSign u hMem).1
  | inboundCpi _ _ _ _ hSign => exact keyNeverSigns_not_mem_extended hU hSign
  | matcherTx _ _ _ _ _ _ _ hSign => exact keyNeverSigns_not_mem_extended hU hSign

/-- **Generic Multi-Transaction Agave Trace (`ProgramAgaveTrace`)**:
    Reflexive-transitive closure of `ProgramAgaveStep`.

    ONE INSTRUCTION PER TRANSACTION. For new promises use `Transactions`
    (`LeanSVM.Verify.Transaction`, `#185`). -/
inductive ProgramAgaveTrace (progId : Pubkey) (prog : SvmProgram)
    (isOffCurve : IsOffCurvePda)
    (isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop)
    (matcherIxGuard : ByteArray → Prop := fun _ => True) :
    Chain → Chain → Prop where
  | refl (c : Chain) :
      ProgramAgaveTrace progId prog isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c c
  | step {c0 c1 c2 : Chain} {signers : List Pubkey}
      (hTr : ProgramAgaveTrace progId prog isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c0 c1)
      (hS : ProgramAgaveStep progId prog isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c1 c2 signers) :
      ProgramAgaveTrace progId prog isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c0 c2

theorem trace_nil {progId : Pubkey} {prog : SvmProgram} {isOffCurve : IsOffCurvePda}
    {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {matcherIxGuard : ByteArray → Prop} (c : Chain) :
    ProgramAgaveTrace progId prog isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c c :=
  ProgramAgaveTrace.refl c

theorem trace_single {progId : Pubkey} {prog : SvmProgram} {isOffCurve : IsOffCurvePda}
    {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {matcherIxGuard : ByteArray → Prop} {c0 c1 : Chain} {signers : List Pubkey}
    (hS : ProgramAgaveStep progId prog isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c0 c1 signers) :
    ProgramAgaveTrace progId prog isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c0 c1 :=
  ProgramAgaveTrace.step (ProgramAgaveTrace.refl c0) hS

theorem trace_trans {progId : Pubkey} {prog : SvmProgram} {isOffCurve : IsOffCurvePda}
    {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {matcherIxGuard : ByteArray → Prop} {c0 c1 c2 : Chain}
    (h1 : ProgramAgaveTrace progId prog isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c0 c1)
    (h2 : ProgramAgaveTrace progId prog isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c1 c2) :
    ProgramAgaveTrace progId prog isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c0 c2 := by
  induction h2 with
  | refl => exact h1
  | step _ hS ih => exact ProgramAgaveTrace.step ih hS

theorem ProgramAgaveTrace.single {progId : Pubkey} {prog : SvmProgram} {isOffCurve : IsOffCurvePda}
    {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {matcherIxGuard : ByteArray → Prop} {c0 c1 : Chain} {signers : List Pubkey}
    (hS : ProgramAgaveStep progId prog isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c0 c1 signers) :
    ProgramAgaveTrace progId prog isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c0 c1 :=
  trace_single hS

theorem ProgramAgaveTrace.trans {progId : Pubkey} {prog : SvmProgram} {isOffCurve : IsOffCurvePda}
    {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {matcherIxGuard : ByteArray → Prop} {c0 c1 c2 : Chain}
    (h1 : ProgramAgaveTrace progId prog isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c0 c1)
    (h2 : ProgramAgaveTrace progId prog isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c1 c2) :
    ProgramAgaveTrace progId prog isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c0 c2 :=
  trace_trans h1 h2

/-- Every `ProgramAgaveTrace` embeds directly into `LeanSVM.Verify.ExtendedChainTrace`. -/
theorem ProgramAgaveTrace.toExtendedChainTrace
    {progId : Pubkey} {prog : SvmProgram} {isOffCurve : IsOffCurvePda}
    {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {matcherIxGuard : ByteArray → Prop} {c0 cN : Chain}
    (hTr : ProgramAgaveTrace progId prog isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c0 cN) :
    ExtendedChainTrace progId prog isOffCurve isProgPda allowedSigners allowedInboundPdas c0 cN := by
  induction hTr with
  | refl => exact ExtendedChainTrace.refl _
  | step _ hS ih => exact ExtendedChainTrace.step ih hS.toExtendedChainStep

/-- Slot monotonicity across any `ProgramAgaveTrace`. -/
theorem ProgramAgaveTrace.slot_mono
    {progId : Pubkey} {prog : SvmProgram} {isOffCurve : IsOffCurvePda}
    {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {matcherIxGuard : ByteArray → Prop} {c0 cN : Chain}
    (hTr : ProgramAgaveTrace progId prog isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c0 cN) :
    c0.slot.toNat ≤ cN.slot.toNat := by
  induction hTr with
  | refl => exact Nat.le_refl _
  | step _ hS ih => exact Nat.le_trans ih hS.slot_mono

/-! ===========================================================================
    SECTION 2: GENERIC INVARIANT PRESERVATION FOLDS
    =========================================================================== -/

/-- **Generic Invariant Fold (`trace_preserves_inv`)**:
    If `Inv : Chain → Prop` is preserved by every single `ProgramAgaveStep`, then
    `Inv c0 → ProgramAgaveTrace ... c0 cN → Inv cN`. -/
theorem trace_preserves_inv
    {progId : Pubkey} {prog : SvmProgram} {isOffCurve : IsOffCurvePda}
    {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {matcherIxGuard : ByteArray → Prop}
    {Inv : Chain → Prop}
    (hStep : ∀ c1 c2 signers, Inv c1 →
      ProgramAgaveStep progId prog isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c1 c2 signers →
      Inv c2)
    {c0 cN : Chain}
    (hInit : Inv c0)
    (hTr : ProgramAgaveTrace progId prog isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c0 cN) :
    Inv cN := by
  induction hTr with
  | refl => exact hInit
  | step _ hS ih => exact hStep _ _ _ ih hS

/-- **Constructor-Split Invariant Fold (`trace_preserves_inv_of_step`)**:
    Separates `tick`, `externalTx`, and unified program execution (`targetTx`/`inboundCpi`/`matcherTx`). -/
theorem trace_preserves_inv_of_step
    {progId : Pubkey} {prog : SvmProgram} {isOffCurve : IsOffCurvePda}
    {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {matcherIxGuard : ByteArray → Prop}
    {Inv : Chain → Prop}
    (hTick : ∀ c1 c2, Inv c1 → c1.slot.toNat ≤ c2.slot.toNat → c2.accts = c1.accts → Inv c2)
    (hExt : ∀ extProgId c1 c2, Inv c1 → extProgId ≠ progId →
      PlainExternalIxStep extProgId isOffCurve isProgPda allowedSigners c1 c2 → Inv c2)
    (hProg : ∀ c metas signers ix hCpi, Inv c →
      AgaveTxBounds c metas signers ix →
      CpiPolicyAgave progId hCpi →
      (hCpi = defaultCpiHandler ∨ matcherIxGuard ix) →
      ExtendedSignerOk isOffCurve allowedSigners allowedInboundPdas signers →
      Inv (executeChainTxnWithCpi c progId prog metas signers ix hCpi))
    {c0 cN : Chain}
    (hInit : Inv c0)
    (hTr : ProgramAgaveTrace progId prog isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c0 cN) :
    Inv cN := by
  refine trace_preserves_inv (fun c1 c2 signers hInv hS => ?_) hInit hTr
  cases hS with
  | tick hSlot hAccts => exact hTick c1 c2 hInv hSlot hAccts
  | externalTx extProgId hNe hE => exact hExt extProgId c1 c2 hInv hNe hE
  | targetTx metas signers ix hB hSign =>
    exact hProg c1 metas signers ix defaultCpiHandler hInv hB
      (defaultCpiHandler_satisfies_cpiPolicyAgave progId) (Or.inl rfl)
      (fun k hk => Or.inl (hSign k hk))
  | inboundCpi metas signers ix hB hSign =>
    exact hProg c1 metas signers ix defaultCpiHandler hInv hB
      (defaultCpiHandler_satisfies_cpiPolicyAgave progId) (Or.inl rfl) hSign
  | matcherTx metas signers ix hCpi hPol hG hB hSign =>
    exact hProg c1 metas signers ix hCpi hInv hB hPol (Or.inr hG) hSign

/-- **Summary-Factored Invariant Fold (`trace_preserves_inv_of_summary`)**:
    Factors all 5 `ProgramAgaveStep` constructors through a single `Summary : Chain → Chain → List Pubkey → Prop`
    (e.g. `ChainStepSummary` / `PercolatorStepSummary`). -/
theorem trace_preserves_inv_of_summary
    {progId : Pubkey} {prog : SvmProgram} {isOffCurve : IsOffCurvePda}
    {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {matcherIxGuard : ByteArray → Prop}
    {Summary : Chain → Chain → List Pubkey → Prop}
    {Inv : Chain → Prop}
    (hToSummary : ∀ c1 c2 signers, Inv c1 →
      ProgramAgaveStep progId prog isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c1 c2 signers →
      Summary c1 c2 signers)
    (hPres : ∀ c1 c2 signers, Inv c1 → Summary c1 c2 signers → Inv c2)
    {c0 cN : Chain}
    (hInit : Inv c0)
    (hTr : ProgramAgaveTrace progId prog isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c0 cN) :
    Inv cN :=
  trace_preserves_inv (fun c1 c2 signers hInv hS => hPres c1 c2 signers hInv (hToSummary c1 c2 signers hInv hS)) hInit hTr

/-! ===========================================================================
    SECTION 3: GENERIC TELESCOPING LEDGER (`TraceLedger`)
    =========================================================================== -/

/-- **Generic Event-Carrying Trace Ledger (`TraceLedger`)**:
    Records an explicit list of per-step events `evs : List E` along a chain trace
    where each transition `c1 → c2` satisfies `Rel c1 c2 e`. -/
inductive TraceLedger {E : Type} (Rel : Chain → Chain → E → Prop) :
    Chain → Chain → List E → Prop where
  | nil (c : Chain) : TraceLedger Rel c c []
  | snoc {c0 c1 c2 : Chain} {evs : List E} {e : E}
      (hL : TraceLedger Rel c0 c1 evs)
      (hStep : Rel c1 c2 e) :
      TraceLedger Rel c0 c2 (evs ++ [e])

theorem TraceLedger.single {E : Type} {Rel : Chain → Chain → E → Prop}
    {c0 c1 : Chain} {e : E} (h : Rel c0 c1 e) :
    TraceLedger Rel c0 c1 [e] := by
  simpa using TraceLedger.snoc (TraceLedger.nil c0) h

theorem TraceLedger.trans {E : Type} {Rel : Chain → Chain → E → Prop}
    {c0 c1 c2 : Chain} {evs1 evs2 : List E}
    (h1 : TraceLedger Rel c0 c1 evs1) (h2 : TraceLedger Rel c1 c2 evs2) :
    TraceLedger Rel c0 c2 (evs1 ++ evs2) := by
  induction h2 with
  | nil => simpa using h1
  | snoc _ hStep ih =>
    rw [← List.append_assoc]
    exact TraceLedger.snoc ih hStep

/-- Sum of a `Nat` projection across a list of ledger events. -/
def ledgerSum {E : Type} (f : E → Nat) (evs : List E) : Nat :=
  (evs.map f).sum

theorem ledgerSum_nil {E : Type} (f : E → Nat) : ledgerSum f [] = 0 := rfl

theorem ledgerSum_snoc {E : Type} (f : E → Nat) (evs : List E) (e : E) :
    ledgerSum f (evs ++ [e]) = ledgerSum f evs + f e := by
  unfold ledgerSum
  simp [List.map_append, List.sum_append]

theorem ledgerSum_append {E : Type} (f : E → Nat) (evs1 evs2 : List E) :
    ledgerSum f (evs1 ++ evs2) = ledgerSum f evs1 + ledgerSum f evs2 := by
  unfold ledgerSum
  simp [List.map_append, List.sum_append]

/-- **Exact Pure-`Nat` Telescoping Balance-Sheet Conservation (`trace_telescoping_sum`)**:
    If every event `e` on `c1 → c2` satisfies `measure c2 + debit e = measure c1 + credit e`
    (zero `Int` casts!), then over ANY `TraceLedger Rel c0 cN evs`:
      `measure cN + ledgerSum debit evs = measure c0 + ledgerSum credit evs`. -/
theorem trace_telescoping_sum {E : Type} {Rel : Chain → Chain → E → Prop}
    (measure : Chain → Nat) (credit debit : E → Nat)
    (hStep : ∀ c1 c2 e, Rel c1 c2 e → measure c2 + debit e = measure c1 + credit e)
    {c0 cN : Chain} {evs : List E} (hL : TraceLedger Rel c0 cN evs) :
    measure cN + ledgerSum debit evs = measure c0 + ledgerSum credit evs := by
  induction hL with
  | nil => simp [ledgerSum]
  | snoc _ hS ih =>
    have hs := hStep _ _ _ hS
    rw [ledgerSum_snoc, ledgerSum_snoc]
    omega

/-- **Pure-`Nat` Telescoping Upper-Bound Conservation (`trace_telescoping_balance_le`)**:
    If every step satisfies `measure c2 + debit e ≤ measure c1 + credit e`, then:
      `measure cN + ledgerSum debit evs ≤ measure c0 + ledgerSum credit evs`. -/
theorem trace_telescoping_balance_le {E : Type} {Rel : Chain → Chain → E → Prop}
    (measure : Chain → Nat) (credit debit : E → Nat)
    (hStep : ∀ c1 c2 e, Rel c1 c2 e → measure c2 + debit e ≤ measure c1 + credit e)
    {c0 cN : Chain} {evs : List E} (hL : TraceLedger Rel c0 cN evs) :
    measure cN + ledgerSum debit evs ≤ measure c0 + ledgerSum credit evs := by
  induction hL with
  | nil => simp [ledgerSum]
  | snoc _ hS ih =>
    have hs := hStep _ _ _ hS
    rw [ledgerSum_snoc, ledgerSum_snoc]
    omega

/-- **Pure-`Nat` Telescoping Growth Bound (`trace_telescoping_nat_le`)**:
    If every step satisfies `measure c2 ≤ measure c1 + stepBound e`, then:
      `measure cN ≤ measure c0 + ledgerSum stepBound evs`. -/
theorem trace_telescoping_nat_le {E : Type} {Rel : Chain → Chain → E → Prop}
    (measure : Chain → Nat) (stepBound : E → Nat)
    (hStep : ∀ c1 c2 e, Rel c1 c2 e → measure c2 ≤ measure c1 + stepBound e)
    {c0 cN : Chain} {evs : List E} (hL : TraceLedger Rel c0 cN evs) :
    measure cN ≤ measure c0 + ledgerSum stepBound evs := by
  induction hL with
  | nil => simp [ledgerSum]
  | snoc _ hS ih =>
    have hs := hStep _ _ _ hS
    rw [ledgerSum_snoc]
    omega

/-- **Pure-`Nat` Telescoping Floor / Drop Bound (`trace_telescoping_nat_ge`)**:
    If every step satisfies `measure c1 ≤ measure c2 + stepDrop e`, then:
      `measure c0 ≤ measure cN + ledgerSum stepDrop evs`. -/
theorem trace_telescoping_nat_ge {E : Type} {Rel : Chain → Chain → E → Prop}
    (measure : Chain → Nat) (stepDrop : E → Nat)
    (hStep : ∀ c1 c2 e, Rel c1 c2 e → measure c1 ≤ measure c2 + stepDrop e)
    {c0 cN : Chain} {evs : List E} (hL : TraceLedger Rel c0 cN evs) :
    measure c0 ≤ measure cN + ledgerSum stepDrop evs := by
  induction hL with
  | nil => simp [ledgerSum]
  | snoc _ hS ih =>
    have hs := hStep _ _ _ hS
    rw [ledgerSum_snoc]
    omega

/-- Lift any `ProgramAgaveTrace` with invariant `Inv` into a `TraceLedger` whenever each step emits a valid event `e : E`. -/
theorem programTrace_to_ledger
    {progId : Pubkey} {prog : SvmProgram} {isOffCurve : IsOffCurvePda}
    {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {matcherIxGuard : ByteArray → Prop}
    {E : Type} {Inv : Chain → Prop} {Rel : Chain → Chain → E → Prop}
    (hStep : ∀ c1 c2 signers, Inv c1 →
      ProgramAgaveStep progId prog isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c1 c2 signers →
      Inv c2 ∧ ∃ e : E, Rel c1 c2 e)
    {c0 cN : Chain} (hInit : Inv c0)
    (hTr : ProgramAgaveTrace progId prog isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c0 cN) :
    Inv cN ∧ ∃ evs : List E, TraceLedger Rel c0 cN evs := by
  induction hTr with
  | refl => exact ⟨hInit, [], TraceLedger.nil c0⟩
  | step _ hS ih =>
    obtain ⟨hInv1, evs, hL⟩ := ih
    obtain ⟨hInv2, e, hRel⟩ := hStep _ _ _ hInv1 hS
    exact ⟨hInv2, evs ++ [e], TraceLedger.snoc hL hRel⟩

/-- Direct `ProgramAgaveTrace` telescoping conservation sum combining `programTrace_to_ledger`
    and `trace_telescoping_sum` in one call. -/
theorem programTrace_telescoping_sum
    {progId : Pubkey} {prog : SvmProgram} {isOffCurve : IsOffCurvePda}
    {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {matcherIxGuard : ByteArray → Prop}
    {E : Type} {Inv : Chain → Prop} {Rel : Chain → Chain → E → Prop}
    (measure : Chain → Nat) (credit debit : E → Nat)
    (hStep : ∀ c1 c2 signers, Inv c1 →
      ProgramAgaveStep progId prog isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c1 c2 signers →
      Inv c2 ∧ ∃ e : E, Rel c1 c2 e)
    (hEq : ∀ c1 c2 e, Rel c1 c2 e → measure c2 + debit e = measure c1 + credit e)
    {c0 cN : Chain} (hInit : Inv c0)
    (hTr : ProgramAgaveTrace progId prog isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c0 cN) :
    Inv cN ∧ ∃ evs : List E, TraceLedger Rel c0 cN evs ∧
      measure cN + ledgerSum debit evs = measure c0 + ledgerSum credit evs := by
  obtain ⟨hInvN, evs, hL⟩ := programTrace_to_ledger hStep hInit hTr
  exact ⟨hInvN, evs, hL, trace_telescoping_sum measure credit debit hEq hL⟩

/-- Direct `ProgramAgaveTrace` telescoping growth bound (`measure cN ≤ measure c0 + ledgerSum stepBound evs`). -/
theorem programTrace_telescoping_nat_le
    {progId : Pubkey} {prog : SvmProgram} {isOffCurve : IsOffCurvePda}
    {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {matcherIxGuard : ByteArray → Prop}
    {E : Type} {Inv : Chain → Prop} {Rel : Chain → Chain → E → Prop}
    (measure : Chain → Nat) (stepBound : E → Nat)
    (hStep : ∀ c1 c2 signers, Inv c1 →
      ProgramAgaveStep progId prog isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c1 c2 signers →
      Inv c2 ∧ ∃ e : E, Rel c1 c2 e)
    (hLe : ∀ c1 c2 e, Rel c1 c2 e → measure c2 ≤ measure c1 + stepBound e)
    {c0 cN : Chain} (hInit : Inv c0)
    (hTr : ProgramAgaveTrace progId prog isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c0 cN) :
    Inv cN ∧ ∃ evs : List E, TraceLedger Rel c0 cN evs ∧
      measure cN ≤ measure c0 + ledgerSum stepBound evs := by
  obtain ⟨hInvN, evs, hL⟩ := programTrace_to_ledger hStep hInit hTr
  exact ⟨hInvN, evs, hL, trace_telescoping_nat_le measure stepBound hLe hL⟩

/-- Direct `ProgramAgaveTrace` monotonicity fold (`measure c1 ≤ measure c2 → measure c0 ≤ measure cN`). -/
theorem trace_telescoping_mono
    {progId : Pubkey} {prog : SvmProgram} {isOffCurve : IsOffCurvePda}
    {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {matcherIxGuard : ByteArray → Prop}
    {Inv : Chain → Prop} (measure : Chain → Nat)
    (hStep : ∀ c1 c2 signers, Inv c1 →
      ProgramAgaveStep progId prog isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c1 c2 signers →
      Inv c2 ∧ measure c1 ≤ measure c2)
    {c0 cN : Chain} (hInit : Inv c0)
    (hTr : ProgramAgaveTrace progId prog isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c0 cN) :
    Inv cN ∧ measure c0 ≤ measure cN := by
  induction hTr with
  | refl => exact ⟨hInit, Nat.le_refl _⟩
  | step _ hS ih =>
    obtain ⟨hInv1, hLe1⟩ := ih
    obtain ⟨hInv2, hLe12⟩ := hStep _ _ _ hInv1 hS
    exact ⟨hInv2, Nat.le_trans hLe1 hLe12⟩

/-- Direct `ProgramAgaveTrace` antitonicity fold (`measure c2 ≤ measure c1 → measure cN ≤ measure c0`). -/
theorem trace_telescoping_antitone
    {progId : Pubkey} {prog : SvmProgram} {isOffCurve : IsOffCurvePda}
    {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {matcherIxGuard : ByteArray → Prop}
    {Inv : Chain → Prop} (measure : Chain → Nat)
    (hStep : ∀ c1 c2 signers, Inv c1 →
      ProgramAgaveStep progId prog isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c1 c2 signers →
      Inv c2 ∧ measure c2 ≤ measure c1)
    {c0 cN : Chain} (hInit : Inv c0)
    (hTr : ProgramAgaveTrace progId prog isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c0 cN) :
    Inv cN ∧ measure cN ≤ measure c0 := by
  induction hTr with
  | refl => exact ⟨hInit, Nat.le_refl _⟩
  | step _ hS ih =>
    obtain ⟨hInv1, hLe1⟩ := ih
    obtain ⟨hInv2, hLe21⟩ := hStep _ _ _ hInv1 hS
    exact ⟨hInv2, Nat.le_trans hLe21 hLe1⟩

/-! ===========================================================================
    SECTION 4: GENERIC W1 `SanitizedTx` / `execMultiIxTx` LIFT
    =========================================================================== -/

/-- Lift sequential `execCompiledIxs` execution of a `SanitizedTx` into `ProgramAgaveTrace`
    when intermediate instructions preserve `LiveChain` (no mid-transaction 0-lamport accounts). -/
theorem execCompiledIxs_to_programTrace
    {progId : Pubkey} {prog : SvmProgram} {isOffCurve : IsOffCurvePda}
    {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {matcherIxGuard : ByteArray → Prop}
    {hCpi : VerifyCpiHandler}
    {extExec : Pubkey → Chain → List TxAccMeta → List Pubkey → ByteArray → Option Chain}
    {verifySig : Ed25519Verifier} {msgBytes : ByteArray}
    {msg : SolanaMessage} {sigs : List ByteArray}
    (hPol : CpiPolicyAgave progId hCpi)
    (hCrypto : Ed25519CryptoAssumptions verifySig isOffCurve allowedSigners)
    (hCpiMode : hCpi = defaultCpiHandler ∨
      ∀ ix ∈ msg.instructions, ixProgramId msg ix = progId → matcherIxGuard ix.data)
    (hExtSound : ∀ extPid c1 metas signers ixData c2,
      extPid ≠ progId → (∀ k ∈ signers, allowedSigners k ∧ ¬ isOffCurve k) →
      extExec extPid c1 metas signers ixData = some c2 →
      PlainExternalIxStep extPid isOffCurve isProgPda allowedSigners c1 c2)
    (hDataBoundStep : ∀ ix ∈ msg.instructions, ∀ c1 c2,
      ChainDataBounded c1 →
      execCompiledIx progId prog hCpi extExec msg c1 ix = some c2 →
      ChainDataBounded c2)
    (hLiveStep : ∀ ix ∈ msg.instructions, ∀ c1 c2,
      LiveChain c1 →
      execCompiledIx progId prog hCpi extExec msg c1 ix = some c2 →
      LiveChain c2) :
    ∀ (ixs : List CompiledIx) (c cFinal : Chain),
      (∀ ix ∈ ixs, ix ∈ msg.instructions) →
      SanitizedTx verifySig msgBytes c msg sigs →
      LiveChain c →
      execCompiledIxs progId prog hCpi extExec msg c ixs = some cFinal →
      ProgramAgaveTrace progId prog isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c cFinal ∧
        LiveChain cFinal := by
  intro ixs
  induction ixs with
  | nil =>
    intro c cFinal _ _ hLive hEq
    cases hEq
    exact ⟨ProgramAgaveTrace.refl c, hLive⟩
  | cons ix rest ih =>
    intro c cFinal hSub hSan hLive hEq
    unfold execCompiledIxs at hEq
    cases hOne : execCompiledIx progId prog hCpi extExec msg c ix with
    | none =>
      rw [hOne] at hEq
      cases hEq
    | some c1 =>
      rw [hOne] at hEq
      have hIxIn : ix ∈ msg.instructions := hSub ix List.mem_cons_self
      have hLive1 : LiveChain c1 := hLiveStep ix hIxIn c c1 hLive hOne
      have hSan1 : SanitizedTx verifySig msgBytes c1 msg sigs :=
        { hSan with chainDataBound := hDataBoundStep ix hIxIn c c1 hSan.chainDataBound hOne }
      obtain ⟨hRest, hLiveFinal⟩ := ih c1 cFinal (fun x hx => hSub x (List.mem_cons_of_mem ix hx)) hSan1 hLive1 hEq
      have hSign := sanitizedTx_signers_authorized_and_onCurve hSan hCrypto
      have hB : AgaveTxBounds c (toTxAccMetas msg ix) (msgSigners msg) ix.data :=
        sanitizedTx_implies_serializeBounds hSan hIxIn
      have hStep : ∃ signers,
          ProgramAgaveStep progId prog isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c c1 signers := by
        unfold execCompiledIx at hOne
        dsimp only at hOne
        by_cases hPid : (ixProgramId msg ix == progId) = true
        · simp only [hPid, ↓reduceIte] at hOne
          have hPidEq : ixProgramId msg ix = progId := beq_iff_eq.mp hPid
          cases hRun : prog ACC_MEM_LO
              (serializeTxWithCpi c (toTxAccMetas msg ix) (msgSigners msg) ix.data progId hCpi) with
          | err _ _ =>
            rw [hRun] at hOne
            cases hOne
          | ok u sPost =>
            cases u
            rw [hRun] at hOne
            cases hOne
            have hCommitEq : commitIx c (toTxAccMetas msg ix) (msgSigners msg) sPost =
                commitTx c (toTxAccMetas msg ix) (msgSigners msg) sPost :=
              commitIx_eq_commitTx_of_live c (toTxAccMetas msg ix) (msgSigners msg) sPost hLive hLive1
            have hExec : executeChainTxnWithCpi c progId prog
                (toTxAccMetas msg ix) (msgSigners msg) ix.data hCpi =
                commitIx c (toTxAccMetas msg ix) (msgSigners msg) sPost := by
              unfold executeChainTxnWithCpi
              dsimp only
              rw [hRun, hCommitEq]
            rw [← hExec]
            rcases hCpiMode with rfl | hGuardAll
            · exact ⟨msgSigners msg,
                ProgramAgaveStep.targetTx c (toTxAccMetas msg ix) (msgSigners msg) ix.data hB hSign⟩
            · exact ⟨msgSigners msg,
                ProgramAgaveStep.matcherTx c (toTxAccMetas msg ix) (msgSigners msg) ix.data
                  hCpi hPol (hGuardAll ix hIxIn hPidEq) hB (fun k hk => Or.inl (hSign k hk))⟩
        · simp only [hPid, Bool.false_eq_true, ↓reduceIte] at hOne
          have hNe : ixProgramId msg ix ≠ progId := fun heq => hPid (beq_iff_eq.mpr heq)
          exact ⟨[], ProgramAgaveStep.externalTx (ixProgramId msg ix) hNe
            (hExtSound (ixProgramId msg ix) c (toTxAccMetas msg ix) (msgSigners msg) ix.data c1 hNe hSign hOne)⟩
      rcases hStep with ⟨_, hS⟩
      exact ⟨trace_trans (trace_single hS) hRest, hLiveFinal⟩

/-- **GENERIC W1 `SanitizedTx` / `execMultiIxTx` LIFT (`multiIxTx_to_programTrace`)**:
    ANY multi-instruction `SanitizedTx` under `Ed25519CryptoAssumptions`, `CpiPolicyAgave`, and
    `LiveChain` preservation across intermediate instructions — whether every instruction commits
    sequentially OR any instruction fails and rolls back atomically — lifts into `ProgramAgaveTrace`! -/
theorem multiIxTx_to_programTrace
    {progId : Pubkey} {prog : SvmProgram} {isOffCurve : IsOffCurvePda}
    {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {matcherIxGuard : ByteArray → Prop}
    {hCpi : VerifyCpiHandler}
    {extExec : Pubkey → Chain → List TxAccMeta → List Pubkey → ByteArray → Option Chain}
    {verifySig : Ed25519Verifier} {msgBytes : ByteArray}
    {c : Chain} {msg : SolanaMessage} {sigs : List ByteArray}
    (hSan : SanitizedTx verifySig msgBytes c msg sigs)
    (hCrypto : Ed25519CryptoAssumptions verifySig isOffCurve allowedSigners)
    (hPol : CpiPolicyAgave progId hCpi)
    (hCpiMode : hCpi = defaultCpiHandler ∨
      ∀ ix ∈ msg.instructions, ixProgramId msg ix = progId → matcherIxGuard ix.data)
    (hExtSound : ∀ extPid c1 metas signers ixData c2,
      extPid ≠ progId → (∀ k ∈ signers, allowedSigners k ∧ ¬ isOffCurve k) →
      extExec extPid c1 metas signers ixData = some c2 →
      PlainExternalIxStep extPid isOffCurve isProgPda allowedSigners c1 c2)
    (hDataBoundStep : ∀ ix ∈ msg.instructions, ∀ c1 c2,
      ChainDataBounded c1 →
      execCompiledIx progId prog hCpi extExec msg c1 ix = some c2 →
      ChainDataBounded c2)
    (hLive : LiveChain c)
    (hLiveStep : ∀ ix ∈ msg.instructions, ∀ c1 c2,
      LiveChain c1 →
      execCompiledIx progId prog hCpi extExec msg c1 ix = some c2 →
      LiveChain c2) :
    ProgramAgaveTrace progId prog isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard
      c (execMultiIxTx progId prog hCpi extExec msg c) := by
  unfold execMultiIxTx
  cases hRun : execCompiledIxs progId prog hCpi extExec msg c msg.instructions with
  | none => exact ProgramAgaveTrace.refl c
  | some cFinal =>
    dsimp only
    obtain ⟨hTr, hLiveFinal⟩ :=
      execCompiledIxs_to_programTrace hPol hCrypto hCpiMode hExtSound hDataBoundStep hLiveStep
        msg.instructions c cFinal (fun _ h => h) hSan hLive hRun
    rw [reapZeroLamportAccounts_eq_self_of_live hLiveFinal]
    exact hTr

/-- **Zero-Extra-DataBound Single-Instruction W1 Lift (`singleIxTx_to_programTrace`)**:
    For a single-instruction `SanitizedTx` (`msg.instructions = [cix]`) on a live chain
    (`LiveChain c`), `hSan.chainDataBound` alone suffices (no `hDataBoundStep` or `hLiveStep`
    required — single-instruction closes are reaped immediately at end-of-transaction!). -/
theorem singleIxTx_to_programTrace
    {progId : Pubkey} {prog : SvmProgram} {isOffCurve : IsOffCurvePda}
    {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {matcherIxGuard : ByteArray → Prop}
    {hCpi : VerifyCpiHandler}
    {extExec : Pubkey → Chain → List TxAccMeta → List Pubkey → ByteArray → Option Chain}
    {verifySig : Ed25519Verifier} {msgBytes : ByteArray}
    {c : Chain} {msg : SolanaMessage} {sigs : List ByteArray} {cix : CompiledIx}
    (hSingle : msg.instructions = [cix])
    (hLive : LiveChain c)
    (hSan : SanitizedTx verifySig msgBytes c msg sigs)
    (hCrypto : Ed25519CryptoAssumptions verifySig isOffCurve allowedSigners)
    (hPol : CpiPolicyAgave progId hCpi)
    (hCpiMode : hCpi = defaultCpiHandler ∨ (ixProgramId msg cix = progId → matcherIxGuard cix.data))
    (hExtSound : ∀ extPid c1 metas signers ixData c2,
      extPid ≠ progId → (∀ k ∈ signers, allowedSigners k ∧ ¬ isOffCurve k) →
      extExec extPid c1 metas signers ixData = some c2 →
      PlainExternalIxStep extPid isOffCurve isProgPda allowedSigners c1 (reapZeroLamportAccounts c2)) :
    ProgramAgaveTrace progId prog isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard
      c (execMultiIxTx progId prog hCpi extExec msg c) := by
  unfold execMultiIxTx
  rw [hSingle]
  unfold execCompiledIxs
  cases hOne : execCompiledIx progId prog hCpi extExec msg c cix with
  | none => exact ProgramAgaveTrace.refl c
  | some c1 =>
    dsimp only [execCompiledIxs]
    have hIxIn : cix ∈ msg.instructions := by
      rw [hSingle]
      exact List.mem_cons_self
    have hSign := sanitizedTx_signers_authorized_and_onCurve hSan hCrypto
    have hB : AgaveTxBounds c (toTxAccMetas msg cix) (msgSigners msg) cix.data :=
      sanitizedTx_implies_serializeBounds hSan hIxIn
    unfold execCompiledIx at hOne
    dsimp only at hOne
    by_cases hPid : (ixProgramId msg cix == progId) = true
    · simp only [hPid, ↓reduceIte] at hOne
      have hPidEq : ixProgramId msg cix = progId := beq_iff_eq.mp hPid
      cases hRun : prog ACC_MEM_LO
          (serializeTxWithCpi c (toTxAccMetas msg cix) (msgSigners msg) cix.data progId hCpi) with
      | err _ _ =>
        rw [hRun] at hOne
        cases hOne
      | ok u sPost =>
        cases u
        rw [hRun] at hOne
        cases hOne
        rw [reapZeroLamportAccounts_commitIx_eq_commitTx c (toTxAccMetas msg cix) (msgSigners msg) sPost hLive]
        have hExec : executeChainTxnWithCpi c progId prog
            (toTxAccMetas msg cix) (msgSigners msg) cix.data hCpi =
            commitTx c (toTxAccMetas msg cix) (msgSigners msg) sPost := by
          unfold executeChainTxnWithCpi
          dsimp only
          rw [hRun]
        rw [← hExec]
        rcases hCpiMode with rfl | hGuard
        · exact trace_single (ProgramAgaveStep.targetTx c (toTxAccMetas msg cix) (msgSigners msg) cix.data hB hSign)
        · exact trace_single (ProgramAgaveStep.matcherTx c (toTxAccMetas msg cix) (msgSigners msg) cix.data
            hCpi hPol (hGuard hPidEq) hB (fun k hk => Or.inl (hSign k hk)))
    · simp only [hPid, Bool.false_eq_true, ↓reduceIte] at hOne
      have hNe : ixProgramId msg cix ≠ progId := fun heq => hPid (beq_iff_eq.mpr heq)
      exact trace_single (ProgramAgaveStep.externalTx (ixProgramId msg cix) hNe
        (hExtSound (ixProgramId msg cix) c (toTxAccMetas msg cix) (msgSigners msg) cix.data c1 hNe hSign hOne))

/-- One-line invariant transfer from `ProgramAgaveTrace` to atomic multi-instruction `execMultiIxTx`
    when intermediate instructions preserve `LiveChain`. -/
theorem multiIxTx_preserves_of_programTrace_inv
    {progId : Pubkey} {prog : SvmProgram} {isOffCurve : IsOffCurvePda}
    {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {matcherIxGuard : ByteArray → Prop}
    {hCpi : VerifyCpiHandler}
    {extExec : Pubkey → Chain → List TxAccMeta → List Pubkey → ByteArray → Option Chain}
    {verifySig : Ed25519Verifier} {msgBytes : ByteArray}
    {Inv : Chain → Prop} {c : Chain} {msg : SolanaMessage} {sigs : List ByteArray}
    (hInvTrace : ∀ c0 cN, Inv c0 →
      ProgramAgaveTrace progId prog isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c0 cN →
      Inv cN)
    (hSan : SanitizedTx verifySig msgBytes c msg sigs)
    (hCrypto : Ed25519CryptoAssumptions verifySig isOffCurve allowedSigners)
    (hPol : CpiPolicyAgave progId hCpi)
    (hCpiMode : hCpi = defaultCpiHandler ∨
      ∀ ix ∈ msg.instructions, ixProgramId msg ix = progId → matcherIxGuard ix.data)
    (hExtSound : ∀ extPid c1 metas signers ixData c2,
      extPid ≠ progId → (∀ k ∈ signers, allowedSigners k ∧ ¬ isOffCurve k) →
      extExec extPid c1 metas signers ixData = some c2 →
      PlainExternalIxStep extPid isOffCurve isProgPda allowedSigners c1 c2)
    (hDataBoundStep : ∀ ix ∈ msg.instructions, ∀ c1 c2,
      ChainDataBounded c1 →
      execCompiledIx progId prog hCpi extExec msg c1 ix = some c2 →
      ChainDataBounded c2)
    (hLive : LiveChain c)
    (hLiveStep : ∀ ix ∈ msg.instructions, ∀ c1 c2,
      LiveChain c1 →
      execCompiledIx progId prog hCpi extExec msg c1 ix = some c2 →
      LiveChain c2)
    (hInit : Inv c) :
    Inv (execMultiIxTx progId prog hCpi extExec msg c) :=
  hInvTrace c _ hInit
    (multiIxTx_to_programTrace hSan hCrypto hPol hCpiMode hExtSound hDataBoundStep hLive hLiveStep)

/-! ===========================================================================
    SECTION 5: GENERIC TRACE COMPOSITION COMBINATORS (PROOFS A, B, D)
    =========================================================================== -/

/-- Labeled multi-step reflexive-transitive trace (`RelTrace`). -/
inductive RelTrace {S L : Type} (Step : S → S → L → Prop) : S → S → Prop where
  | nil (s : S) : RelTrace Step s s
  | snoc {s0 s1 s2 : S} {l : L} : RelTrace Step s0 s1 → Step s1 s2 l → RelTrace Step s0 s2

/-- **Multi-Step Refinement Lift (Proof A)**:
    Lifts a single-step simulation `CStep c1 c2 l → AStep (abs c1) (abs c2) l`
    across arbitrary-length `RelTrace` executions. -/
theorem refinement_lift_multi_step {C A L : Type}
    (CStep : C → C → L → Prop) (AStep : A → A → L → Prop)
    (abs : C → A)
    (hRef : ∀ c1 c2 l, CStep c1 c2 l → AStep (abs c1) (abs c2) l)
    {c0 cN : C} (hTr : RelTrace CStep c0 cN) :
    RelTrace AStep (abs c0) (abs cN) := by
  induction hTr with
  | nil => exact RelTrace.nil _
  | snoc _ hl ih => exact RelTrace.snoc ih (hRef _ _ _ hl)

/-- **Disjoint-Market Frame Lift (Proof B)**:
    Any step that either leaves `projG` unchanged or takes a `GStep` preserving `InvG`
    preserves `InvG (projG c)` across arbitrary-length `RelTrace` executions. -/
theorem disjoint_market_frame_lift {C G L : Type}
    (CStep : C → C → L → Prop) (projG : C → G) (GStep : G → G → Prop)
    (InvG : G → Prop)
    (hFrame : ∀ c1 c2 l, CStep c1 c2 l → projG c2 = projG c1 ∨ GStep (projG c1) (projG c2))
    (hGPres : ∀ g1 g2, GStep g1 g2 → InvG g1 → InvG g2)
    {c0 cN : C} (hTr : RelTrace CStep c0 cN) (hInv0 : InvG (projG c0)) :
    InvG (projG cN) := by
  induction hTr with
  | nil => exact hInv0
  | snoc _ hStep ih =>
    have h := hFrame _ _ _ hStep
    cases h with
    | inl heq => rw [heq]; exact ih
    | inr hg => exact hGPres _ _ hg ih

/-- Joint three-way step relation for two interacting programs (`CoreStep`, `ModStep`) plus
    arbitrary external transactions (`ExtStep`). -/
inductive TwoProgStep {C : Type} (CoreStep ModStep ExtStep : C → C → Prop) : C → C → Prop where
  | core {c1 c2} : CoreStep c1 c2 → TwoProgStep CoreStep ModStep ExtStep c1 c2
  | mod  {c1 c2} : ModStep c1 c2 → TwoProgStep CoreStep ModStep ExtStep c1 c2
  | ext  {c1 c2} : ExtStep c1 c2 → TwoProgStep CoreStep ModStep ExtStep c1 c2

/-- Unlabeled reflexive-transitive closure (`Star`) over a step relation `R`. -/
inductive Star {C : Type} (R : C → C → Prop) : C → C → Prop where
  | refl (c : C) : Star R c c
  | snoc {a b c : C} : Star R a b → R b c → Star R a c

/-- Single-step embedding into `Star`. -/
theorem Star.single {C : Type} {R : C → C → Prop} {a b : C} (h : R a b) : Star R a b :=
  (Star.refl a).snoc h

/-- Transitivity of `Star`. -/
theorem Star.trans {C : Type} {R : C → C → Prop} {a b c : C}
    (h₁ : Star R a b) (h₂ : Star R b c) : Star R a c := by
  induction h₂ with
  | refl => exact h₁
  | snoc _ s ih => exact ih.snoc s

/-- **Linked-Callee Joint Trace Invariant Preservation (Proof D)**:
    Combines core soundness (`CoreContract` + `JointInv` preservation), modular caller preservation
    assuming `CoreContract`, and external-step preservation over any `Star (TwoProgStep ...)`. -/
theorem linked_callee_joint_trace_preserves {C : Type}
    (CoreStep ModStep ExtStep : C → C → Prop)
    (CoreContract : C → C → Prop)
    (JointInv : C → Prop)
    (hCoreSound : ∀ c1 c2, CoreStep c1 c2 → CoreContract c1 c2 ∧ (JointInv c1 → JointInv c2))
    (hModGivenCore : (∀ c1 c2, CoreStep c1 c2 → CoreContract c1 c2) → ∀ c1 c2, ModStep c1 c2 → JointInv c1 → JointInv c2)
    (hExtPres : ∀ c1 c2, ExtStep c1 c2 → JointInv c1 → JointInv c2)
    {c0 cN : C} (hTr : Star (TwoProgStep CoreStep ModStep ExtStep) c0 cN) (hInv0 : JointInv c0) :
    JointInv cN := by
  induction hTr with
  | refl => exact hInv0
  | snoc _ hStep ih =>
    cases hStep with
    | core h => exact (hCoreSound _ _ h).2 ih
    | mod h => exact hModGivenCore (fun c1 c2 h => (hCoreSound c1 c2 h).1) _ _ h ih
    | ext h => exact hExtPres _ _ h ih

end LeanSVM.Verify
