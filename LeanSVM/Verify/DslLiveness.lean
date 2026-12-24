import LeanSVM.Svm.Spec
import LeanSVM.Verify.ChainExt
import LeanSVM.Verify.ChainLiveness
import LeanSVM.Verify.DslLedger
import LeanSVM.Verify.DslCpiEffect
import LeanSVM.Verify.DslGenericEntry

/-!
# LeanSVM.Verify.DslLiveness
Multi-transaction liveness composition over the LeanSVM declarative DSL (`lean-svm#128` Item `#17`).

Composes heterogeneous multi-tx workflows (e.g. `request -> slotAdvance -> keeperCrank -> withdraw`)
into a single unified liveness theorem `∀ s0, Pre s0 → ∃ sFinal tr, ReachChain Step s0 sFinal tr ∧
Post sFinal ∧ Rel s0 sFinal` over:
- Generic labeled transition systems (`ReachChain`, `LivenessStage`, `TxStepSpec`,
  `composeLiveness`, `composeLiveness4`),
- Persistent Solana `Chain` traces with CPI support (`DslChainStep`, `DslChainReach`),
  slot advances (`slotAdvanceStep`) and transactions of the program (`dslStep`),
- steps of `LeanSVM.Svm.Reach` (`SvmStep`).
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslLiveness

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslLedger LeanSVM.Verify.DslCpiEffect LeanSVM.Verify.DslGenericEntry

/-! ### 1. Generic Labeled Multi-Step Reachability & Composable Liveness Stages -/

/-- Labeled finite multi-step trace recording every transition event in execution order. -/
inductive ReachChain {S E : Type} (Step : S → E → S → Prop) : S → S → List E → Prop where
  | nil (s : S) : ReachChain Step s s []
  | cons {s0 s1 s2 : S} {ev : E} {rest : List E}
      (hStep : Step s0 ev s1) (hRest : ReachChain Step s1 s2 rest) :
      ReachChain Step s0 s2 (ev :: rest)

namespace ReachChain
variable {S E : Type} {Step : S → E → S → Prop}

theorem single {s0 s1 : S} {ev : E} (h : Step s0 ev s1) : ReachChain Step s0 s1 [ev] :=
  .cons h (.nil s1)

theorem trans {s0 s1 s2 : S} {tr1 tr2 : List E}
    (h1 : ReachChain Step s0 s1 tr1) (h2 : ReachChain Step s1 s2 tr2) :
    ReachChain Step s0 s2 (tr1 ++ tr2) := by
  induction h1 with
  | nil => exact h2
  | cons hs _ ih => exact .cons hs (ih h2)

theorem snoc {s0 s1 s2 : S} {tr : List E} {ev : E}
    (h1 : ReachChain Step s0 s1 tr) (h2 : Step s1 ev s2) :
    ReachChain Step s0 s2 (tr ++ [ev]) :=
  h1.trans (.single h2)

/-- Lift any per-step invariant `Inv` across an entire `ReachChain` trace. -/
theorem preserves {Inv : S → Prop} (hInv : ∀ s0 ev s1, Inv s0 → Step s0 ev s1 → Inv s1)
    {s0 sN : S} {tr : List E} (hR : ReachChain Step s0 sN tr) (h0 : Inv s0) : Inv sN := by
  induction hR with
  | nil => exact h0
  | cons hs _ ih => exact ih (hInv _ _ _ h0 hs)

/-- Map events / refine step relations along a `ReachChain`. -/
theorem map {E' : Type} {Step' : S → E' → S → Prop} (f : E → E')
    (hSim : ∀ s0 ev s1, Step s0 ev s1 → Step' s0 (f ev) s1)
    {s0 sN : S} {tr : List E} (hR : ReachChain Step s0 sN tr) :
    ReachChain Step' s0 sN (tr.map f) := by
  induction hR with
  | nil => exact .nil _
  | cons hs _ ih => exact .cons (hSim _ _ _ hs) ih

end ReachChain

/-- Composable liveness specification for a multi-tx stage from `Pre` to `Post` establishing
    input-output relation `Rel s0 s1` along an explicit `ReachChain Step` trace. -/
structure LivenessStage {S E : Type} (Step : S → E → S → Prop)
    (Pre Post : S → Prop) (Rel : S → S → Prop) : Prop where
  run : ∀ s0, Pre s0 → ∃ s1 tr, ReachChain Step s0 s1 tr ∧ Post s1 ∧ Rel s0 s1

/-- Single-step constructive witness bundle turning one deterministic step into a `LivenessStage`. -/
structure TxStepSpec {S E : Type} (Step : S → E → S → Prop)
    (Pre Post : S → Prop) (Rel : S → S → Prop) where
  event : S → E
  next  : S → S
  step  : ∀ s, Pre s → Step s (event s) (next s)
  post  : ∀ s, Pre s → Post (next s)
  rel   : ∀ s, Pre s → Rel s (next s)

/-- Build a 1-step `LivenessStage` from a constructive `TxStepSpec`. -/
theorem TxStepSpec.toStage {S E : Type} {Step : S → E → S → Prop}
    {Pre Post : S → Prop} {Rel : S → S → Prop} (spec : TxStepSpec Step Pre Post Rel) :
    LivenessStage Step Pre Post Rel :=
  ⟨fun s0 h0 => ⟨spec.next s0, [spec.event s0], .single (spec.step s0 h0), spec.post s0 h0, spec.rel s0 h0⟩⟩

/-- Identity (0-step) liveness stage. -/
theorem LivenessStage.id {S E : Type} (Step : S → E → S → Prop) (P : S → Prop) :
    LivenessStage Step P P Eq :=
  ⟨fun s0 h0 => ⟨s0, [], .nil s0, h0, rfl⟩⟩

/-- Frame a safety invariant `Inv` preserved by `Step` onto any `LivenessStage`. -/
theorem LivenessStage.withInvariant {S E : Type} {Step : S → E → S → Prop}
    {P Q Inv : S → Prop} {R : S → S → Prop}
    (st : LivenessStage Step P Q R)
    (hInv : ∀ s0 ev s1, Inv s0 → Step s0 ev s1 → Inv s1) :
    LivenessStage Step (fun s => P s ∧ Inv s) (fun s => Q s ∧ Inv s) R :=
  ⟨fun s0 ⟨hP, hI⟩ => by
    obtain ⟨s1, tr, hR, hQ, hRel⟩ := st.run s0 hP
    exact ⟨s1, tr, hR, ⟨hQ, hR.preserves hInv hI⟩, hRel⟩⟩

/-! ### 2. Multi-Stage Composition (`composeLiveness`, `composeLiveness4`) -/

/-- Binary sequential composition of two `LivenessStage`s with relational composition. -/
theorem composeLiveness {S E : Type} {Step : S → E → S → Prop}
    {P0 P1 P2 : S → Prop} {R1 R2 R12 : S → S → Prop}
    (st1 : LivenessStage Step P0 P1 R1)
    (st2 : LivenessStage Step P1 P2 R2)
    (hRel : ∀ s0 s1 s2, P0 s0 → P1 s1 → P2 s2 → R1 s0 s1 → R2 s1 s2 → R12 s0 s2) :
    LivenessStage Step P0 P2 R12 :=
  ⟨fun s0 h0 => by
    obtain ⟨s1, tr1, hR1, hP1, hRel1⟩ := st1.run s0 h0
    obtain ⟨s2, tr2, hR2, hP2, hRel2⟩ := st2.run s1 hP1
    exact ⟨s2, tr1 ++ tr2, hR1.trans hR2, hP2, hRel s0 s1 s2 h0 hP1 hP2 hRel1 hRel2⟩⟩

/-- 4-stage sequential liveness composition (Anatoly's canonical delayed-exit workflow:
    `request -> slotAdvance -> keeperCrank -> withdraw`). -/
theorem composeLiveness4 {S E : Type} {Step : S → E → S → Prop}
    {P0 P1 P2 P3 P4 : S → Prop} {R1 R2 R3 R4 RAll : S → S → Prop}
    (st1 : LivenessStage Step P0 P1 R1)
    (st2 : LivenessStage Step P1 P2 R2)
    (st3 : LivenessStage Step P2 P3 R3)
    (st4 : LivenessStage Step P3 P4 R4)
    (hRel : ∀ s0 s1 s2 s3 s4, P0 s0 → P1 s1 → P2 s2 → P3 s3 → P4 s4 →
      R1 s0 s1 → R2 s1 s2 → R3 s2 s3 → R4 s3 s4 → RAll s0 s4) :
    LivenessStage Step P0 P4 RAll :=
  ⟨fun s0 h0 => by
    obtain ⟨s1, tr1, hR1, hP1, hRel1⟩ := st1.run s0 h0
    obtain ⟨s2, tr2, hR2, hP2, hRel2⟩ := st2.run s1 hP1
    obtain ⟨s3, tr3, hR3, hP3, hRel3⟩ := st3.run s2 hP2
    obtain ⟨s4, tr4, hR4, hP4, hRel4⟩ := st4.run s3 hP3
    exact ⟨s4, ((tr1 ++ tr2) ++ tr3) ++ tr4, ((hR1.trans hR2).trans hR3).trans hR4, hP4,
      hRel s0 s1 s2 s3 s4 h0 hP1 hP2 hP3 hP4 hRel1 hRel2 hRel3 hRel4⟩⟩

/-! ### 3. Persistent Solana `Chain` Multi-Tx Transitions (`DslChainStep` & `DslChainReach`) -/

/-- Labeled chain event in a multi-transaction Solana liveness trace. -/
inductive LivenessEvent where
  /-- A succeeding protocol transaction (local or CPI) with explicit account metas, signers, and ix bytes. -/
  | tx (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
  /-- A validator slot-clock advance to `newSlot ≥ c.slot` leaving all accounts unchanged. -/
  | slotAdvance (newSlot : UInt64)
  /-- An arbitrary external non-interfering transaction obeying Agave ownership & SPL authority rules. -/
  | externalBenign

/-- One-step chain transition for a compiled DSL program `entrypoint` with CPI environment `cpi`
    and Agave external-world rules (`isOffCurve`, `isProgPda`, `allowedSigners`).
    Supports both local DSL ops and CPI ops (`serializeTxWithCpi` + `commitTx`), clock advances,
    and external non-interfering transactions.

    ONE INSTRUCTION PER TRANSACTION. For new promises use `Transactions`
    (`LeanSVM.Verify.Transaction`, `#185`). -/
inductive DslChainStep (progId : Pubkey) (entrypoint : Ptr → SolanaM Unit)
    (cpi : VerifyCpiHandler) (isOffCurve : IsOffCurvePda)
    (isProgPda allowedSigners : Pubkey → Prop) :
    Chain → LivenessEvent → Chain → Prop where
  | dslTx (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
      (sPost : SvmState)
      (hSign : ∀ k ∈ signers, allowedSigners k ∧ ¬ isOffCurve k)
      (hOk : entrypoint ACC_MEM_LO
        { serializeTxWithCpi c metas signers ix progId cpi with stackSp := STACK_MEM_HI } = .ok () sPost) :
      DslChainStep progId entrypoint cpi isOffCurve isProgPda allowedSigners
        c (.tx metas signers ix) (commitTx c metas signers sPost)
  | slotAdvance (c : Chain) (newSlot : UInt64) (hGe : c.slot.toNat ≤ newSlot.toNat) :
      DslChainStep progId entrypoint cpi isOffCurve isProgPda allowedSigners
        c (.slotAdvance newSlot) { c with slot := newSlot }
  | externalBenign {c c' : Chain}
      (hProgOwned : ∀ k a, c.accts k = some a → a.owner = progId →
        ∃ lam', a.lamports.toNat ≤ lam'.toNat ∧ c'.accts k = some { a with lamports := lam' })
      (hNoFakeProgAcct : ∀ k a', c.accts k = none → c'.accts k = some a' → a'.owner = progId →
        ∀ i, i < a'.data.size → byteArrayRead a'.data i = 0)
      (hSplAuth : ∀ k a, c.accts k = some a →
        a.isInitSplTokenV1 →
        ExternalCannotSign isOffCurve isProgPda allowedSigners a.splOwner →
        (a.splDelegateOpt = 0 ∨ ExternalCannotSign isOffCurve isProgPda allowedSigners a.splDelegate) →
        (a.splCloseAuthOpt = 0 ∨ ExternalCannotSign isOffCurve isProgPda allowedSigners a.splCloseAuth) →
        ∃ a', c'.accts k = some a' ∧
          a'.isInitSplTokenV1 ∧
          a'.splMint = a.splMint ∧ a'.splOwner = a.splOwner ∧
          a'.splDelegateOpt = a.splDelegateOpt ∧ a'.splDelegate = a.splDelegate ∧
          a'.splCloseAuthOpt = a.splCloseAuthOpt ∧ a'.splCloseAuth = a.splCloseAuth ∧
          a.splAmount.toNat ≤ a'.splAmount.toNat)
      (hSlot : c.slot.toNat ≤ c'.slot.toNat) :
      DslChainStep progId entrypoint cpi isOffCurve isProgPda allowedSigners
        c .externalBenign c'

/-- Multi-transaction reachability over `DslChainStep` with explicit event trace.

    ONE INSTRUCTION PER TRANSACTION. For new promises use `Transactions`
    (`LeanSVM.Verify.Transaction`, `#185`). -/
abbrev DslChainReach (progId : Pubkey) (entrypoint : Ptr → SolanaM Unit)
    (cpi : VerifyCpiHandler) (isOffCurve : IsOffCurvePda)
    (isProgPda allowedSigners : Pubkey → Prop) :
    Chain → Chain → List LivenessEvent → Prop :=
  ReachChain (DslChainStep progId entrypoint cpi isOffCurve isProgPda allowedSigners)

/-! ### 4. Building-Block Stage Constructors (`slotAdvanceStep`, `dslStep`) -/

section StageBuilders
variable {progId : Pubkey} {entrypoint : Ptr → SolanaM Unit} {cpi : VerifyCpiHandler}
  {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners : Pubkey → Prop}

/-- Clock/slot-advance liveness stage: advances `c.slot` to `targetSlot c ≥ c.slot` while keeping
    ALL accounts identical (`c'.accts = c.accts`), so any account-only invariant carries through! -/
theorem slotAdvanceStep {Pre Post : Chain → Prop} {Rel : Chain → Chain → Prop}
    (targetSlot : Chain → UInt64)
    (hGe : ∀ c, Pre c → c.slot.toNat ≤ (targetSlot c).toNat)
    (hPost : ∀ c, Pre c → Post { c with slot := targetSlot c })
    (hRel : ∀ c, Pre c → Rel c { c with slot := targetSlot c }) :
    LivenessStage (DslChainStep progId entrypoint cpi isOffCurve isProgPda allowedSigners) Pre Post Rel :=
  (TxStepSpec.mk (fun c => .slotAdvance (targetSlot c)) (fun c => { c with slot := targetSlot c })
    (fun c h => .slotAdvance c (targetSlot c) (hGe c h)) hPost hRel).toStage

/-- Constructive DSL transaction stage: lifts a succeeding `entrypoint` execution (local or CPI)
    directly into a 1-step `LivenessStage` over `DslChainStep`. -/
theorem dslStep {Pre Post : Chain → Prop} {Rel : Chain → Chain → Prop}
    (metas : Chain → List TxAccMeta) (signers : Chain → List Pubkey) (ix : Chain → ByteArray)
    (hRun : ∀ c, Pre c →
      (∀ k ∈ signers c, allowedSigners k ∧ ¬ isOffCurve k) ∧
      ∃ sPost,
        entrypoint ACC_MEM_LO
          { serializeTxWithCpi c (metas c) (signers c) (ix c) progId cpi with stackSp := STACK_MEM_HI } =
            .ok () sPost ∧
        Post (commitTx c (metas c) (signers c) sPost) ∧
        Rel c (commitTx c (metas c) (signers c) sPost)) :
    LivenessStage (DslChainStep progId entrypoint cpi isOffCurve isProgPda allowedSigners) Pre Post Rel :=
  ⟨fun c hPre => by
    obtain ⟨hSign, sPost, hOk, hPost, hRel⟩ := hRun c hPre
    exact ⟨commitTx c (metas c) (signers c) sPost, [.tx (metas c) (signers c) (ix c)],
      .single (.dslTx c (metas c) (signers c) (ix c) sPost hSign hOk), hPost, hRel⟩⟩

/-- **Delayed-Exit 4-Stage Liveness Combinator (`delayedExitLiveness`)**:
    Composes Anatoly's exact delayed-exit workflow (`request -> wait -> keeper crank -> withdraw`)
    into ONE unified multi-tx liveness theorem over `DslChainReach`!
    - Stage 1 (`hReq`): Request tx transitions `Pre` to `Queued` with queued-claim relation `ReqRel`.
    - Stage 2 (`targetSlot`): Clock advances `slot' ≥ slot` preserving `Queued` accounts until maturity.
    - Stage 3 (`hCrank`): Keeper crank tx transitions `Matured` to `Ready` with relation `CrankRel`.
    - Stage 4 (`hWithdraw`): Withdraw CPI tx transitions `Ready` to `Claimed` with `PayoutSpec`. -/
theorem delayedExitLiveness
    {Pre Queued Matured Ready Claimed : Chain → Prop}
    {ReqRel CrankRel WithdrawRel PayoutSpec : Chain → Chain → Prop}
    (hReq : LivenessStage (DslChainStep progId entrypoint cpi isOffCurve isProgPda allowedSigners)
      Pre Queued ReqRel)
    (targetSlot : Chain → UInt64)
    (hWaitGe : ∀ c, Queued c → c.slot.toNat ≤ (targetSlot c).toNat)
    (hWaitMatured : ∀ c, Queued c → Matured { c with slot := targetSlot c })
    (hCrank : LivenessStage (DslChainStep progId entrypoint cpi isOffCurve isProgPda allowedSigners)
      Matured Ready CrankRel)
    (hWithdraw : LivenessStage (DslChainStep progId entrypoint cpi isOffCurve isProgPda allowedSigners)
      Ready Claimed WithdrawRel)
    (hPayout : ∀ c0 c1 c2 c3 c4, Pre c0 → Queued c1 → Matured c2 → Ready c3 → Claimed c4 →
      ReqRel c0 c1 → (c2.accts = c1.accts ∧ c2.slot = targetSlot c1) →
      CrankRel c2 c3 → WithdrawRel c3 c4 → PayoutSpec c0 c4) :
    ∀ c0, Pre c0 →
      ∃ cFinal tr,
        DslChainReach progId entrypoint cpi isOffCurve isProgPda allowedSigners c0 cFinal tr ∧
        Claimed cFinal ∧ PayoutSpec c0 cFinal :=
  (composeLiveness4 hReq
    (slotAdvanceStep targetSlot hWaitGe hWaitMatured (fun _ _ => ⟨rfl, rfl⟩))
    hCrank hWithdraw hPayout).run

end StageBuilders

/-! ### 5. Steps of `LeanSVM.Svm.Reach` -/

/-- One-step `Svm.Reach` wrapper for `ReachChain` over `LeanSVM.Svm.Db`. -/
inductive SvmStep (Wd : LeanSVM.Svm.World) (pid : LeanSVM.Svm.Key)
    (prg : LeanSVM.Svm.Ix → LeanSVM.Svm.Db → Except Nat LeanSVM.Svm.Db) :
    LeanSVM.Svm.Db → LeanSVM.Svm.Ix → LeanSVM.Svm.Db → Prop where
  | own {db db' : LeanSVM.Svm.Db} {ix : LeanSVM.Svm.Ix}
      (hProg : ix.prog = pid) (hOk : prg ix db = .ok db') : SvmStep Wd pid prg db ix db'
  | foreign {db db' : LeanSVM.Svm.Db} {ix : LeanSVM.Svm.Ix} {q : LeanSVM.Svm.Key}
      (hNe : q ≠ pid) (hOk : (Wd q).1 ix db = .ok db') : SvmStep Wd pid prg db ix db'

end LeanSVM.Verify.DslLiveness
