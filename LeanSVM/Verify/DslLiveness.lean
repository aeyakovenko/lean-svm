import LeanSVM.Svm.Spec
import LeanSVM.Verify.ChainExt
import LeanSVM.Verify.ChainLiveness
import LeanSVM.Verify.DslLedger
import LeanSVM.Verify.DslCpiEffect
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.DslCpiTraceErr

/-!
# LeanSVM.Verify.DslLiveness
Multi-transaction liveness composition over the LeanSVM declarative DSL (`lean-svm#128` Item `#17`).

Composes heterogeneous multi-tx workflows (e.g. `request -> slotAdvance -> keeperCrank -> withdraw`)
into a single unified liveness theorem `∀ s0, Pre s0 → ∃ sFinal tr, ReachChain Step s0 sFinal tr ∧
Post sFinal ∧ Rel s0 sFinal` over:
- Generic labeled transition systems (`ReachChain`, `LivenessStage`, `TxStepSpec`,
  `composeLiveness`, `composeLiveness2`, `composeLiveness3`, `composeLiveness4`, `composeLivenessN`),
- Persistent Solana `Chain` traces with CPI support (`DslChainStep`, `DslChainReach`),
  slot advances (`slotAdvanceStep`), external non-interfering txs (`externalBenignStep`),
  local DSL handlers (`dslTxStep`), CPI DSL handlers (`dslCpiTxStep`), and `DslLedger` footprint
  framing,
- `LeanSVM.Svm.Reach` traces (`SvmReachLiveness`) and `ChainTrace` bridges.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslLiveness

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslLedger LeanSVM.Verify.DslCpiEffect LeanSVM.Verify.DslGenericEntry
open LeanSVM.Verify.DslCpiTraceErr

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

/-- Consequence rule: strengthen precondition, weaken postcondition and relation. -/
theorem LivenessStage.conseq {S E : Type} {Step : S → E → S → Prop}
    {P P' Q Q' : S → Prop} {R R' : S → S → Prop}
    (st : LivenessStage Step P Q R)
    (hPre : ∀ s, P' s → P s) (hPost : ∀ s0 s1, P' s0 → Q s1 → R s0 s1 → Q' s1)
    (hRel : ∀ s0 s1, P' s0 → Q s1 → R s0 s1 → R' s0 s1) :
    LivenessStage Step P' Q' R' :=
  ⟨fun s0 h0 => by
    obtain ⟨s1, tr, hR, hQ, hR01⟩ := st.run s0 (hPre s0 h0)
    exact ⟨s1, tr, hR, hPost s0 s1 h0 hQ hR01, hRel s0 s1 h0 hQ hR01⟩⟩

/-- Frame a safety invariant `Inv` preserved by `Step` onto any `LivenessStage`. -/
theorem LivenessStage.withInvariant {S E : Type} {Step : S → E → S → Prop}
    {P Q Inv : S → Prop} {R : S → S → Prop}
    (st : LivenessStage Step P Q R)
    (hInv : ∀ s0 ev s1, Inv s0 → Step s0 ev s1 → Inv s1) :
    LivenessStage Step (fun s => P s ∧ Inv s) (fun s => Q s ∧ Inv s) R :=
  ⟨fun s0 ⟨hP, hI⟩ => by
    obtain ⟨s1, tr, hR, hQ, hRel⟩ := st.run s0 hP
    exact ⟨s1, tr, hR, ⟨hQ, hR.preserves hInv hI⟩, hRel⟩⟩

/-! ### 2. Multi-Stage Composition (`composeLiveness2`, `composeLiveness3`, `composeLiveness4`, `composeLivenessN`) -/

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

abbrev composeLiveness2 := @composeLiveness

/-- 3-stage sequential liveness composition (e.g. `request -> wait -> withdraw` or
    `request -> crank -> withdraw`). -/
theorem composeLiveness3 {S E : Type} {Step : S → E → S → Prop}
    {P0 P1 P2 P3 : S → Prop} {R1 R2 R3 R123 : S → S → Prop}
    (st1 : LivenessStage Step P0 P1 R1)
    (st2 : LivenessStage Step P1 P2 R2)
    (st3 : LivenessStage Step P2 P3 R3)
    (hRel : ∀ s0 s1 s2 s3, P0 s0 → P1 s1 → P2 s2 → P3 s3 →
      R1 s0 s1 → R2 s1 s2 → R3 s2 s3 → R123 s0 s3) :
    LivenessStage Step P0 P3 R123 :=
  ⟨fun s0 h0 => by
    obtain ⟨s1, tr1, hR1, hP1, hRel1⟩ := st1.run s0 h0
    obtain ⟨s2, tr2, hR2, hP2, hRel2⟩ := st2.run s1 hP1
    obtain ⟨s3, tr3, hR3, hP3, hRel3⟩ := st3.run s2 hP2
    exact ⟨s3, (tr1 ++ tr2) ++ tr3, (hR1.trans hR2).trans hR3, hP3,
      hRel s0 s1 s2 s3 h0 hP1 hP2 hP3 hRel1 hRel2 hRel3⟩⟩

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

/-- Arbitrary `k`-stage liveness composition for an indexed family of stage predicates
    `P : Fin (k + 1) → S → Prop` with transitive relational summary `Rel`. -/
theorem composeLivenessN {S E : Type} {Step : S → E → S → Prop} :
    ∀ (k : Nat) (P : Fin (k + 1) → S → Prop) (Rel : S → S → Prop),
      (∀ s, Rel s s) →
      (∀ a b c, Rel a b → Rel b c → Rel a c) →
      (∀ i : Fin k, LivenessStage Step (P i.castSucc) (P i.succ) Rel) →
      LivenessStage Step (P ⟨0, Nat.zero_lt_succ k⟩) (P ⟨k, Nat.lt_succ_self k⟩) Rel
  | 0, _, _, hRefl, _, _ =>
      ⟨fun s0 h0 => ⟨s0, [], .nil s0, h0, hRefl s0⟩⟩
  | k + 1, P, Rel, hRefl, hTrans, hStages =>
      let ih := composeLivenessN k (fun j => P j.castSucc) Rel hRefl hTrans
        (fun i => hStages i.castSucc)
      composeLiveness ih (hStages ⟨k, Nat.lt_succ_self k⟩)
        (fun _ _ _ _ _ _ r1 r2 => hTrans _ _ _ r1 r2)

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
    and external non-interfering transactions. -/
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

/-- Multi-transaction reachability over `DslChainStep` with explicit event trace. -/
abbrev DslChainReach (progId : Pubkey) (entrypoint : Ptr → SolanaM Unit)
    (cpi : VerifyCpiHandler) (isOffCurve : IsOffCurvePda)
    (isProgPda allowedSigners : Pubkey → Prop) :
    Chain → Chain → List LivenessEvent → Prop :=
  ReachChain (DslChainStep progId entrypoint cpi isOffCurve isProgPda allowedSigners)

/-- Every `DslChainStep` preserves monotonic slot progression (`c.slot.toNat ≤ c'.slot.toNat`). -/
theorem dslChainStep_slot_mono {progId : Pubkey} {entrypoint : Ptr → SolanaM Unit}
    {cpi : VerifyCpiHandler} {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners : Pubkey → Prop}
    {c c' : Chain} {ev : LivenessEvent}
    (h : DslChainStep progId entrypoint cpi isOffCurve isProgPda allowedSigners c ev c') :
    c.slot.toNat ≤ c'.slot.toNat := by
  cases h with
  | dslTx _ _ _ _ _ _ => exact Nat.le_refl _
  | slotAdvance _ hGe => exact hGe
  | externalBenign _ _ _ hSlot => exact hSlot

theorem dslChainReach_slot_mono {progId : Pubkey} {entrypoint : Ptr → SolanaM Unit}
    {cpi : VerifyCpiHandler} {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners : Pubkey → Prop}
    {c0 cN : Chain} {tr : List LivenessEvent}
    (h : DslChainReach progId entrypoint cpi isOffCurve isProgPda allowedSigners c0 cN tr) :
    c0.slot.toNat ≤ cN.slot.toNat := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons hs _ ih => exact Nat.le_trans (dslChainStep_slot_mono hs) ih

/-! ### 4. Building-Block Stage Constructors (`slotAdvanceStep`, `externalBenignStep`, `dslStep`, `dslCpiStep`) -/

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

/-- Account-invariant specialization of `slotAdvanceStep` advancing to `targetSlot c` while keeping
    `AcctInv c.accts` unchanged and establishing `c'.slot = targetSlot c`. -/
theorem slotAdvanceStep_acctInv {AcctInv : (Pubkey → Option ChainAcct) → Prop}
    {SlotPre : UInt64 → Prop} (targetSlot : Chain → UInt64)
    (hGe : ∀ c, AcctInv c.accts ∧ SlotPre c.slot → c.slot.toNat ≤ (targetSlot c).toNat) :
    LivenessStage (DslChainStep progId entrypoint cpi isOffCurve isProgPda allowedSigners)
      (fun c => AcctInv c.accts ∧ SlotPre c.slot)
      (fun c => AcctInv c.accts)
      (fun c0 c1 => c1.accts = c0.accts ∧ c1.slot = targetSlot c0) :=
  slotAdvanceStep targetSlot hGe (fun _ h => h.1) (fun _ _ => ⟨rfl, rfl⟩)

/-- Single external benign step preserving program-owned account data (`owner = progId`) and
    PDA-guarded SPL vaults via `externalTx_pda_vault_non_debit`. -/
theorem externalBenign_preserves_progData {c c' : Chain}
    (hExt : DslChainStep progId entrypoint cpi isOffCurve isProgPda allowedSigners c .externalBenign c')
    {k : Pubkey} {a : ChainAcct} (hGet : c.accts k = some a) (hOwn : a.owner = progId) :
    ∃ a', c'.accts k = some a' ∧ a'.owner = progId ∧ a'.data = a.data ∧
      a.lamports.toNat ≤ a'.lamports.toNat := by
  cases hExt with
  | externalBenign hProg _ _ _ =>
    obtain ⟨lam', hLam, hEq⟩ := hProg k a hGet hOwn
    exact ⟨{ a with lamports := lam' }, hEq, hOwn, rfl, hLam⟩

/-- Single external benign step preserves `DslLedger.MultiOpLedger.ChainLedgerInv` automatically! -/
theorem externalBenign_preserves_chainLedgerInv {L : LedgerSpec} {vaultKey vaultMint vaultPdaAuth : Pubkey}
    (hLamIndep : ∀ k ∈ L.keys, ∀ a : ChainAcct, ∀ lam : UInt64,
      L.contrib k (some { a with lamports := lam }) = L.contrib k (some a))
    {c c' : Chain}
    (hExt : DslChainStep progId entrypoint cpi isOffCurve isProgPda allowedSigners c .externalBenign c')
    (hInv : MultiOpLedger.ChainLedgerInv progId L vaultKey vaultMint vaultPdaAuth isOffCurve isProgPda c) :
    MultiOpLedger.ChainLedgerInv progId L vaultKey vaultMint vaultPdaAuth isOffCurve isProgPda c' := by
  cases hExt with
  | externalBenign hProg _ hSpl _ =>
    have hKeyStep : ∀ k ∈ L.keys, L.contrib k (c'.accts k) = L.contrib k (c.accts k) ∧
        match c'.accts k with | none => False | some a => a.owner = progId := fun k hk => by
      have hOw := hInv.2.1 k hk
      cases hc : c.accts k with
      | none => simp [hc] at hOw
      | some a =>
        have ha : a.owner = progId := by simpa [hc] using hOw
        obtain ⟨lam', _, hEq'⟩ := hProg k a hc ha
        rw [hEq']
        exact ⟨hLamIndep k hk a lam', ha⟩
    have hV := hInv.2.2
    unfold MultiOpLedger.VaultPdaGuarded at hV
    cases hcv : c.accts vaultKey with
    | none => simp [hcv] at hV
    | some v =>
      rw [hcv] at hV
      obtain ⟨hInitV, hMintV, hOwnV, hOffV, hPdaV, hDelV, hClsV⟩ := hV
      obtain ⟨v', hcv', hInit', hMint', hOwn', hDel', hCls', hBal⟩ :=
        externalTx_pda_vault_non_debit hSpl hcv hInitV (hOwnV.symm ▸ hOffV)
          (hOwnV.symm ▸ hPdaV) hDelV hClsV
      refine ⟨?_, fun k hk => (hKeyStep k hk).2, by
        simpa [MultiOpLedger.VaultPdaGuarded, hcv'] using
          ⟨hInit', hMint'.trans hMintV, hOwn'.trans hOwnV, hOffV, hPdaV, hDel', hCls'⟩⟩
      have hSolv : L.total c.accts ≤ v.splAmount.toNat := by
        simpa [LedgerSpec.Solvent, vaultSplBalance, hcv] using hInv.1
      have hSum : L.total c'.accts = L.total c.accts := by
        unfold KeyedLedger.total
        suffices ∀ ks, (∀ k ∈ ks, L.contrib k (c'.accts k) = L.contrib k (c.accts k)) →
            sumKeys L.contrib ks c'.accts = sumKeys L.contrib ks c.accts from
          this L.keys (fun k hk => (hKeyStep k hk).1)
        intro ks
        induction ks with
        | nil =>
          intro _
          rfl
        | cons x xs ih =>
          intro hEq
          simp only [sumKeys]
          rw [hEq x List.mem_cons_self, ih (fun y hy => hEq y (List.mem_cons_of_mem x hy))]
      simpa [LedgerSpec.Solvent, vaultSplBalance, hcv', hSum] using Nat.le_trans hSolv hBal

/-- Slot advance preserves `DslLedger.MultiOpLedger.ChainLedgerInv` unconditionally. -/
theorem slotAdvance_preserves_chainLedgerInv {L : LedgerSpec} {vaultKey vaultMint vaultPdaAuth : Pubkey}
    {c : Chain} (newSlot : UInt64)
    (hInv : MultiOpLedger.ChainLedgerInv progId L vaultKey vaultMint vaultPdaAuth isOffCurve isProgPda c) :
    MultiOpLedger.ChainLedgerInv progId L vaultKey vaultMint vaultPdaAuth isOffCurve isProgPda
      { c with slot := newSlot } := hInv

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

/-- CPI-specialized DSL stage that ALSO records an explicit `cpiTrace` postcondition (e.g.
    `sPost.cpiTrace.length = 1`) alongside committed-chain `Post` and `Rel`! -/
theorem dslCpiStep {Pre Post : Chain → Prop} {Rel : Chain → Chain → Prop}
    (metas : Chain → List TxAccMeta) (signers : Chain → List Pubkey) (ix : Chain → ByteArray)
    (TraceProp : SvmState → Prop)
    (hRun : ∀ c, Pre c →
      (∀ k ∈ signers c, allowedSigners k ∧ ¬ isOffCurve k) ∧
      ∃ sPost,
        entrypoint ACC_MEM_LO
          { serializeTxWithCpi c (metas c) (signers c) (ix c) progId cpi with stackSp := STACK_MEM_HI } =
            .ok () sPost ∧
        TraceProp sPost ∧
        Post (commitTx c (metas c) (signers c) sPost) ∧
        Rel c (commitTx c (metas c) (signers c) sPost)) :
    LivenessStage (DslChainStep progId entrypoint cpi isOffCurve isProgPda allowedSigners) Pre Post Rel :=
  dslStep metas signers ix fun c hPre => by
    obtain ⟨hSign, sPost, hOk, _, hPost, hRel⟩ := hRun c hPre
    exact ⟨hSign, sPost, hOk, hPost, hRel⟩

/-- Lift a `Contract.Validates` proof for a routed `VerifiedHandler`/`VerifiedHandler2`/
    `VerifiedCpiEffectHandler` directly into a `DslChainStep` liveness stage!
    Whenever `a c` is enabled (`Enabled`) and validated by `entrypoint` on `serializeTxWithCpi`,
    `commitTx` equals `(a c).commit` and the stage transitions cleanly to `Post` + `Rel`. -/
theorem dslContractStep {Pre Post : Chain → Prop} {Rel : Chain → Chain → Prop}
    {pda : Pubkey → Pubkey → Prop}
    (metas : Chain → List TxAccMeta) (signers : Chain → List Pubkey) (ix : Chain → ByteArray)
    (contract : Chain → Contract)
    (hSign : ∀ c, Pre c → ∀ k ∈ signers c, allowedSigners k ∧ ¬ isOffCurve k)
    (hVal : ∀ c, Pre c →
      (contract c).Validates pda ⟨progId, metas c, signers c⟩ c
        (entrypoint ACC_MEM_LO
          { serializeTxWithCpi c (metas c) (signers c) (ix c) progId cpi with stackSp := STACK_MEM_HI }))
    (hEn : ∀ c, Pre c → (contract c).Enabled pda ⟨progId, metas c, signers c⟩ c.acctOrEmpty)
    (hPost : ∀ c c', Pre c → c'.slot = c.slot →
      c'.accts = (contract c).commit ⟨progId, metas c, signers c⟩ c → Post c' ∧ Rel c c') :
    LivenessStage (DslChainStep progId entrypoint cpi isOffCurve isProgPda allowedSigners) Pre Post Rel :=
  dslStep metas signers ix fun c hPre => by
    refine ⟨hSign c hPre, ?_⟩
    have hv := hVal c hPre
    cases hRun : entrypoint ACC_MEM_LO
        { serializeTxWithCpi c (metas c) (signers c) (ix c) progId cpi with stackSp := STACK_MEM_HI } with
    | err _ _ =>
      rw [hRun] at hv
      cases hv with
      | err hNotEn => exact absurd (hEn c hPre) hNotEn
    | ok u sPost =>
      cases u
      rw [hRun] at hv
      have hOut := VerifiedCpiHandler.outcome_of_validates hv
      have hAccts : (commitTx c (metas c) (signers c) sPost).accts =
          (contract c).commit ⟨progId, metas c, signers c⟩ c := by
        simpa [VerifiedCpiHandler.commitStep, Contract.succeeded] using hOut.2
      have ⟨hP, hR⟩ := hPost c (commitTx c (metas c) (signers c) sPost) hPre rfl hAccts
      exact ⟨sPost, rfl, hP, hR⟩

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

/-- Interleave an arbitrary finite sequence of external non-interfering steps between Stage 1
    (`Queued`) and maturity: as long as `Queued` survives `externalBenign` (e.g. via
    `externalBenign_preserves_progData` + `externalBenign_preserves_chainLedgerInv`), ANY external
    interference before the wait/crank/withdraw STILL preserves end-to-end exit liveness! -/
theorem delayedExitLiveness_after_external
    {Pre Queued Matured Ready Claimed : Chain → Prop}
    {ReqRel CrankRel WithdrawRel PayoutSpec : Chain → Chain → Prop}
    (hExtPres : ∀ c c', Queued c →
      DslChainStep progId entrypoint cpi isOffCurve isProgPda allowedSigners c .externalBenign c' →
      Queued c' ∧ (∀ c0, ReqRel c0 c → ReqRel c0 c'))
    (targetSlot : Chain → UInt64)
    (hWaitGe : ∀ c, Queued c → c.slot.toNat ≤ (targetSlot c).toNat)
    (hWaitMatured : ∀ c, Queued c → Matured { c with slot := targetSlot c })
    (hCrank : LivenessStage (DslChainStep progId entrypoint cpi isOffCurve isProgPda allowedSigners)
      Matured Ready CrankRel)
    (hWithdraw : LivenessStage (DslChainStep progId entrypoint cpi isOffCurve isProgPda allowedSigners)
      Ready Claimed WithdrawRel)
    (hPayout : ∀ c0 c1 c2 c3 c4, Pre c0 → Queued c1 → Matured c2 → Ready c3 → Claimed c4 →
      ReqRel c0 c1 → (c2.accts = c1.accts ∧ c2.slot = targetSlot c1) →
      CrankRel c2 c3 → WithdrawRel c3 c4 → PayoutSpec c0 c4)
    {c0 c1 c1' : Chain} {trReq trExt : List LivenessEvent}
    (hPre : Pre c0)
    (hR1 : DslChainReach progId entrypoint cpi isOffCurve isProgPda allowedSigners c0 c1 trReq)
    (hQ1 : Queued c1) (hRel1 : ReqRel c0 c1)
    (hExt : ReachChain
      (fun a _ b => DslChainStep progId entrypoint cpi isOffCurve isProgPda allowedSigners a .externalBenign b)
      c1 c1' trExt) :
    ∃ cFinal tr,
      DslChainReach progId entrypoint cpi isOffCurve isProgPda allowedSigners c0 cFinal tr ∧
      Claimed cFinal ∧ PayoutSpec c0 cFinal := by
  have hQ1' : Queued c1' ∧ ReqRel c0 c1' :=
    hExt.preserves (Inv := fun c => Queued c ∧ ReqRel c0 c) (fun _ _ _ h hs => by
      obtain ⟨hq, hr⟩ := h
      obtain ⟨hq', hImp⟩ := hExtPres _ _ hq hs
      exact ⟨hq', hImp c0 hr⟩) ⟨hQ1, hRel1⟩
  have hExtDsl : DslChainReach progId entrypoint cpi isOffCurve isProgPda allowedSigners
      c1 c1' (trExt.map fun _ => LivenessEvent.externalBenign) :=
    hExt.map (fun _ => LivenessEvent.externalBenign) (fun _ _ _ hs => hs)
  have hWait : LivenessStage (DslChainStep progId entrypoint cpi isOffCurve isProgPda allowedSigners)
      (fun c => Queued c ∧ ReqRel c0 c) Matured (fun s1 s2 => s2.accts = s1.accts ∧ s2.slot = targetSlot s1) :=
    slotAdvanceStep targetSlot (fun c h => hWaitGe c h.1) (fun c h => hWaitMatured c h.1) (fun _ _ => ⟨rfl, rfl⟩)
  obtain ⟨cFinal, trTail, hRTail, hClaimed, hPay⟩ :=
    (composeLiveness3 hWait hCrank hWithdraw
      (fun s1 s2 s3 s4 hq hm hr hc rWait rCr rW =>
        hPayout c0 s1 s2 s3 s4 hPre hq.1 hm hr hc hq.2 rWait rCr rW)).run c1' hQ1'
  exact ⟨cFinal, (trReq ++ trExt.map fun _ => LivenessEvent.externalBenign) ++ trTail,
    (hR1.trans hExtDsl).trans hRTail, hClaimed, hPay⟩

end StageBuilders

/-! ### 5. Bridges to `LeanSVM.Svm.Reach` & `ChainTrace` -/

/-- One-step `Svm.Reach` wrapper for `ReachChain` over `LeanSVM.Svm.Db`. -/
inductive SvmStep (Wd : LeanSVM.Svm.World) (pid : LeanSVM.Svm.Key)
    (prg : LeanSVM.Svm.Ix → LeanSVM.Svm.Db → Except Nat LeanSVM.Svm.Db) :
    LeanSVM.Svm.Db → LeanSVM.Svm.Ix → LeanSVM.Svm.Db → Prop where
  | own {db db' : LeanSVM.Svm.Db} {ix : LeanSVM.Svm.Ix}
      (hProg : ix.prog = pid) (hOk : prg ix db = .ok db') : SvmStep Wd pid prg db ix db'
  | foreign {db db' : LeanSVM.Svm.Db} {ix : LeanSVM.Svm.Ix} {q : LeanSVM.Svm.Key}
      (hNe : q ≠ pid) (hOk : (Wd q).1 ix db = .ok db') : SvmStep Wd pid prg db ix db'

/-- Any `ReachChain (SvmStep Wd pid prg)` lifts directly to `LeanSVM.Svm.Reach Wd pid prg`. -/
theorem svmReach_of_reachChain {Wd : LeanSVM.Svm.World} {pid : LeanSVM.Svm.Key}
    {prg : LeanSVM.Svm.Ix → LeanSVM.Svm.Db → Except Nat LeanSVM.Svm.Db}
    {db0 dbN : LeanSVM.Svm.Db} {tr : List LeanSVM.Svm.Ix}
    (hR : ReachChain (SvmStep Wd pid prg) db0 dbN tr) :
    LeanSVM.Svm.Reach Wd pid prg db0 dbN := by
  suffices h : ∀ d0 d1 tr0, ReachChain (SvmStep Wd pid prg) d0 d1 tr0 →
      ∀ dStart, LeanSVM.Svm.Reach Wd pid prg dStart d0 → LeanSVM.Svm.Reach Wd pid prg dStart d1 from
    h db0 dbN tr hR db0 (.refl db0)
  intro d0 d1 tr0 hChain
  induction hChain with
  | nil => exact fun _ hS => hS
  | cons hs _ ih =>
    intro dStart hS
    cases hs with
    | own hProg hOk => exact ih dStart (.step hS (.own _ hProg hOk))
    | foreign hNe hOk => exact ih dStart (.step hS (.other _ _ hNe hOk))

/-- Any `LivenessStage` over `SvmStep` directly yields a `LeanSVM.Svm.Reach` liveness theorem! -/
theorem svmReach_liveness_of_stage {Wd : LeanSVM.Svm.World} {pid : LeanSVM.Svm.Key}
    {prg : LeanSVM.Svm.Ix → LeanSVM.Svm.Db → Except Nat LeanSVM.Svm.Db}
    {Pre Post : LeanSVM.Svm.Db → Prop} {Rel : LeanSVM.Svm.Db → LeanSVM.Svm.Db → Prop}
    (st : LivenessStage (SvmStep Wd pid prg) Pre Post Rel) :
    ∀ db0, Pre db0 → ∃ dbN, LeanSVM.Svm.Reach Wd pid prg db0 dbN ∧ Post dbN ∧ Rel db0 dbN := fun db0 h0 => by
  obtain ⟨dbN, _, hR, hPost, hRel⟩ := st.run db0 h0
  exact ⟨dbN, svmReach_of_reachChain hR, hPost, hRel⟩

end LeanSVM.Verify.DslLiveness
