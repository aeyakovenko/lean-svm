/-
  LeanSVM.Verify.ChainInvTactic
  Tier-2 generic chain-trace invariant, owner-scoped non-interference, PDA vault solvency,
  multi-program trace composition, and `ChainStep`/`ChainTrace` automation tactics:
  `ChainInvBundle`, `VaultSolvencyCfg`, `VaultSolvencyInv`, `TraceInvCert`,
  `twoProg_trace_preserves`, `svm_trace_step`, `svm_chain_inv`.
  Strictly pure Lean 4 kernel proofs (`[propext, Classical.choice, Quot.sound]` only).
-/
import LeanSVM.Verify.World
import LeanSVM.Verify.OwnerNiAuto
import LeanSVM.Verify.ExactTrace
import LeanSVM.Verify.MultiAccountFrameAuto
import LeanSVM.Verify.DispatchFrameTactic
import LeanSVM.Verify.Hygiene

set_option autoImplicit false

namespace LeanSVM.Verify.ChainInvTactic

open LeanSVM LeanSVM.Verify LeanSVM.Verify.OwnerNiAuto
open LeanSVM.Verify.ExactTrace LeanSVM.Verify.DispatchFrameTactic

/-! ### 1. External-Rule Abbreviations, Monotonicity, Tick, External NI & Commit Readback -/

abbrev ExtProgOwnedRule (progId : Pubkey) (c c' : Chain) : Prop :=
  ∀ k a, c.accts k = some a → a.owner = progId →
    ∃ lam', a.lamports.toNat ≤ lam'.toNat ∧ c'.accts k = some { a with lamports := lam' }
abbrev ExtNoFakeProgRule (progId : Pubkey) (c c' : Chain) : Prop :=
  ∀ k a', c.accts k = none → c'.accts k = some a' → a'.owner = progId →
    ∀ i, i < a'.data.size → byteArrayRead a'.data i = 0
abbrev ExtSplAuthRule (isOffCurve : IsOffCurvePda) (isProgPda allowedSigners : Pubkey → Prop)
    (c c' : Chain) : Prop :=
  ∀ k a, c.accts k = some a → a.isInitSplTokenV1 →
    ExternalCannotSign isOffCurve isProgPda allowedSigners a.splOwner →
    (a.splDelegateOpt = 0 ∨ ExternalCannotSign isOffCurve isProgPda allowedSigners a.splDelegate) →
    (a.splCloseAuthOpt = 0 ∨ ExternalCannotSign isOffCurve isProgPda allowedSigners a.splCloseAuth) →
    ∃ a', c'.accts k = some a' ∧ a'.isInitSplTokenV1 ∧
      a'.splMint = a.splMint ∧ a'.splOwner = a.splOwner ∧
      a'.splDelegateOpt = a.splDelegateOpt ∧ a'.splDelegate = a.splDelegate ∧
      a'.splCloseAuthOpt = a.splCloseAuthOpt ∧ a'.splCloseAuth = a.splCloseAuth ∧
      a.splAmount.toNat ≤ a'.splAmount.toNat
abbrev TargetTxPres (progId : Pubkey) (entrypoint : Ptr → SolanaM Unit)
    (isOffCurve : IsOffCurvePda) (allowedSigners : Pubkey → Prop) (Inv : Chain → Prop) : Prop :=
  ∀ c metas signers ix sPost, Inv c →
    (∀ k ∈ signers, allowedSigners k ∧ ¬ isOffCurve k) →
    entrypoint ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () sPost →
    Inv (commitTx c metas signers sPost)
abbrev SlotAvoids (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (k : Pubkey) (dataSize : Nat) (R : UInt64 → Prop) : Prop :=
  ∀ (j : Nat) (hj : j < metas.length), (metas[j]'hj).key = k →
    ((txAccSpecs c metas signers)[j]'(txAccSpecs_length .. ▸ hj)).isDup = false →
    ∀ x : UInt64,
      inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) (48 + dataSize) x → ¬ R x

section BasicLemmas
variable {progId : Pubkey} {entrypoint : Ptr → SolanaM Unit}
variable {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners : Pubkey → Prop}

theorem ChainStep.slot_mono {c c' : Chain}
    (hStep : ChainStep progId entrypoint isOffCurve isProgPda allowedSigners c c') :
    c.slot.toNat ≤ c'.slot.toNat := by
  cases hStep with
  | targetTx metas signers ix _ =>
    unfold executeChainTxn
    dsimp only
    cases entrypoint ACC_MEM_LO (serializeTx c metas signers ix progId) with
    | err _ _ => exact Nat.le_refl _
    | ok u _ =>
      cases u
      exact Nat.le_refl _
  | tick hSlot _ => exact hSlot
  | externalTx _ _ _ hSlot => exact hSlot

theorem ChainTrace.slot_mono {c0 cN : Chain}
    (hTr : ChainTrace progId entrypoint isOffCurve isProgPda allowedSigners c0 cN) :
    c0.slot.toNat ≤ cN.slot.toNat := by
  induction hTr with
  | refl => exact Nat.le_refl _
  | step _ hStep ih => exact Nat.le_trans ih (ChainStep.slot_mono hStep)

theorem tick_acct_eq {c c' : Chain} (hAccts : c'.accts = c.accts) (k : Pubkey) :
    c'.accts k = c.accts k := congrFun hAccts k
theorem tick_acctOrEmpty_eq {c c' : Chain} (hAccts : c'.accts = c.accts) (k : Pubkey) :
    c'.acctOrEmpty k = c.acctOrEmpty k := acctOrEmpty_eq_of_accts_eq (tick_acct_eq hAccts k)
theorem tick_preserves_acctAt {P : ChainAcct → Prop} {c c' : Chain} {k : Pubkey}
    (hAccts : c'.accts = c.accts) (hAt : AcctAt P c k) : AcctAt P c' k := hAt.of_accts_eq hAccts
theorem externalTx_progOwned_dataOwnerEq {c c' : Chain}
    (hProgOwned : ExtProgOwnedRule progId c c')
    {k : Pubkey} {a : ChainAcct} (hLk : c.accts k = some a) (hOwn : a.owner = progId) :
    ∃ a', c'.accts k = some a' ∧ DataOwnerEq a a' ∧ a.lamports.toNat ≤ a'.lamports.toNat := by
  obtain ⟨lam', hMono, hPost⟩ := hProgOwned k a hLk hOwn
  exact ⟨{ a with lamports := lam' }, hPost, ⟨rfl, rfl⟩, hMono⟩
theorem externalTx_preserves_acctAt_chain {P : ChainAcct → Prop}
    (hOwn : ∀ a, P a → a.owner = progId) (hData : ∀ {a b}, DataOwnerEq a b → P a → P b)
    {c c' : Chain} (hProgOwned : ExtProgOwnedRule progId c c')
    {k : Pubkey} (hAt : AcctAt P c k) : AcctAt P c' k := by
  obtain ⟨a, hLk, hP⟩ := hAt
  obtain ⟨a', hPost, hDE, _⟩ := externalTx_progOwned_dataOwnerEq hProgOwned hLk (hOwn a hP)
  exact ⟨a', hPost, hData hDE hP⟩

section CommitReadback
variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
variable {m : SolanaM Unit} {R : UInt64 → Prop} {sPost : SvmState} {k : Pubkey} {oldAcct : ChainAcct}

theorem commitTx_dataOwnerEq_of_writesWithin (hB : AgaveTxBounds c metas signers ix)
    (hOld : c.accts k = some oldAcct) (hLive : metaIsWritable metas k = true → oldAcct.lamports ≠ 0)
    (hW : WritesWithin R m)
    (hRun : m (serializeTx c metas signers ix progId) = .ok () sPost)
    (hAvoid : SlotAvoids c metas signers k oldAcct.data.size R) :
    ∃ postAcct, (commitTx c metas signers sPost).accts k = some postAcct ∧
      DataOwnerEq oldAcct postAcct :=
  ⟨oldAcct, commitTx_slot_readback_of_writesWithin hB hOld hLive hW hRun hAvoid, DataOwnerEq.refl oldAcct⟩

theorem commitTx_readU64_eq_of_writesWithin (off : Nat) (hB : AgaveTxBounds c metas signers ix)
    (hOld : c.accts k = some oldAcct) (hLive : metaIsWritable metas k = true → oldAcct.lamports ≠ 0)
    (hW : WritesWithin R m)
    (hRun : m (serializeTx c metas signers ix progId) = .ok () sPost)
    (hAvoid : SlotAvoids c metas signers k oldAcct.data.size R) :
    byteArrayReadU64 ((commitTx c metas signers sPost).acctOrEmpty k).data off =
      byteArrayReadU64 oldAcct.data off := by
  have hEq := commitTx_slot_readback_of_writesWithin hB hOld hLive hW hRun hAvoid
  simp [Chain.acctOrEmpty, hEq]

theorem commitTx_readPubkey_eq_of_writesWithin (off : Nat) (hB : AgaveTxBounds c metas signers ix)
    (hOld : c.accts k = some oldAcct) (hLive : metaIsWritable metas k = true → oldAcct.lamports ≠ 0)
    (hW : WritesWithin R m)
    (hRun : m (serializeTx c metas signers ix progId) = .ok () sPost)
    (hAvoid : SlotAvoids c metas signers k oldAcct.data.size R) :
    byteArrayReadPubkey ((commitTx c metas signers sPost).acctOrEmpty k).data off =
      byteArrayReadPubkey oldAcct.data off := by
  have hEq := commitTx_slot_readback_of_writesWithin hB hOld hLive hW hRun hAvoid
  simp [Chain.acctOrEmpty, hEq]
end CommitReadback
end BasicLemmas

/-! ### 2. `ChainInvBundle`, `VaultSolvencyInv` & `TraceInvCert` Combinators -/

/-- Single-step `ChainStep` preservation dispatcher (discharges atomic `.err` revert). -/
theorem chainStep_preserves {progId : Pubkey} {entrypoint : Ptr → SolanaM Unit}
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners : Pubkey → Prop}
    {Inv : Chain → Prop} {c c' : Chain}
    (hTarget : TargetTxPres progId entrypoint isOffCurve allowedSigners Inv)
    (hTick : ∀ c c', Inv c → c.slot.toNat ≤ c'.slot.toNat → c'.accts = c.accts → Inv c')
    (hExt : ∀ c c', Inv c → ExtProgOwnedRule progId c c' → ExtNoFakeProgRule progId c c' →
      ExtSplAuthRule isOffCurve isProgPda allowedSigners c c' → c.slot.toNat ≤ c'.slot.toNat → Inv c')
    (hStep : ChainStep progId entrypoint isOffCurve isProgPda allowedSigners c c')
    (hInv : Inv c) : Inv c' := by
  cases hStep with
  | targetTx metas signers ix hSign =>
    exact executeChainTxn_preserves hInv (fun sPost hOk => hTarget _ metas signers ix sPost hInv hSign hOk)
  | tick hSlot hAccts => exact hTick _ _ hInv hSlot hAccts
  | externalTx hOwn hNoFake hSpl hSlot => exact hExt _ _ hInv hOwn hNoFake hSpl hSlot

/-- Reusable preservation bundle packaging `targetTx`, `tick`, and `externalTx` obligations. -/
structure ChainInvBundle (progId : Pubkey) (entrypoint : Ptr → SolanaM Unit)
    (isOffCurve : IsOffCurvePda) (isProgPda allowedSigners : Pubkey → Prop)
    (Inv : Chain → Prop) : Prop where
  hTarget : TargetTxPres progId entrypoint isOffCurve allowedSigners Inv
  hTick : ∀ c c', Inv c → c.slot.toNat ≤ c'.slot.toNat → c'.accts = c.accts → Inv c'
  hExt : ∀ c c', Inv c → ExtProgOwnedRule progId c c' → ExtNoFakeProgRule progId c c' →
    ExtSplAuthRule isOffCurve isProgPda allowedSigners c c' → c.slot.toNat ≤ c'.slot.toNat → Inv c'

namespace ChainInvBundle
variable {progId : Pubkey} {entrypoint : Ptr → SolanaM Unit}
variable {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners : Pubkey → Prop}
variable {Inv Inv1 Inv2 : Chain → Prop}
theorem preserves_step (b : ChainInvBundle progId entrypoint isOffCurve isProgPda allowedSigners Inv)
    {c c' : Chain} (hStep : ChainStep progId entrypoint isOffCurve isProgPda allowedSigners c c')
    (hInv : Inv c) : Inv c' := chainStep_preserves b.hTarget b.hTick b.hExt hStep hInv
theorem preserves_trace (b : ChainInvBundle progId entrypoint isOffCurve isProgPda allowedSigners Inv)
    {c0 cN : Chain} (hTr : ChainTrace progId entrypoint isOffCurve isProgPda allowedSigners c0 cN)
    (hInit : Inv c0) : Inv cN := chainTrace_preserves b.hTarget b.hTick b.hExt hTr hInit
theorem and (b1 : ChainInvBundle progId entrypoint isOffCurve isProgPda allowedSigners Inv1)
    (b2 : ChainInvBundle progId entrypoint isOffCurve isProgPda allowedSigners Inv2) :
    ChainInvBundle progId entrypoint isOffCurve isProgPda allowedSigners (fun c => Inv1 c ∧ Inv2 c) :=
  ⟨fun c metas signers ix sPost ⟨h1, h2⟩ hSign hOk =>
      ⟨b1.hTarget c metas signers ix sPost h1 hSign hOk,
       b2.hTarget c metas signers ix sPost h2 hSign hOk⟩,
   fun c c' ⟨h1, h2⟩ hSlot hAccts => ⟨b1.hTick c c' h1 hSlot hAccts, b2.hTick c c' h2 hSlot hAccts⟩,
   fun c c' ⟨h1, h2⟩ hOwn hNoFake hSpl hSlot =>
      ⟨b1.hExt c c' h1 hOwn hNoFake hSpl hSlot, b2.hExt c c' h2 hOwn hNoFake hSpl hSlot⟩⟩
theorem preserves_compiledTxSeq
    (b : ChainInvBundle progId entrypoint isOffCurve isProgPda allowedSigners Inv)
    {steps : List CompiledTxEntry} {c0 cN : Chain}
    (hSeq : CompiledTxSeq progId entrypoint defaultCpiHandler steps c0 cN)
    (hSignAll : ∀ e ∈ steps, ∀ k ∈ e.2.1, allowedSigners k ∧ ¬ isOffCurve k)
    (hInit : Inv c0) : Inv cN := by
  induction hSeq with
  | nil => exact hInit
  | cons hStep _ ih =>
    obtain ⟨t, hRun, hComm⟩ := hStep.dispatched
    rw [serializeTxWithCpi_default] at hRun
    have hNext := b.hTarget _ _ _ _ t hInit (hSignAll _ (List.mem_cons_self ..)) hRun
    rw [← hComm] at hNext
    exact ih (fun e he => hSignAll e (List.mem_cons_of_mem _ he)) hNext
end ChainInvBundle

/-- Configuration for a PDA-backed SPL Token v1 vault solvency invariant. -/
structure VaultSolvencyCfg where
  progId : Pubkey
  stateKey : Pubkey
  vaultKey : Pubkey
  vaultAuth : Pubkey
  isOffCurve : IsOffCurvePda
  isProgPda : Pubkey → Prop
  hOff : isOffCurve vaultAuth
  hPda : isProgPda vaultAuth
  statePred : ChainAcct → Prop
  liability : ChainAcct → Nat
  hOwn : ∀ a, statePred a → a.owner = progId
  hData : ∀ {a b}, DataOwnerEq a b → statePred a → statePred b
  hLiab : ∀ {a b}, DataOwnerEq a b → liability a = liability b
/-- PDA-backed vault solvency invariant over a persistent `Chain`. -/
def VaultSolvencyInv (cfg : VaultSolvencyCfg) (c : Chain) : Prop :=
  ∃ st v, c.accts cfg.stateKey = some st ∧ cfg.statePred st ∧
    c.accts cfg.vaultKey = some v ∧ v.isInitSplTokenV1 ∧
    v.splOwner = cfg.vaultAuth ∧ v.splDelegateOpt = 0 ∧ v.splCloseAuthOpt = 0 ∧
    cfg.liability st ≤ v.splAmount.toNat
theorem VaultSolvencyInv.of_accts_eq {cfg : VaultSolvencyCfg} {c c' : Chain}
    (hAccts : c'.accts = c.accts) (hInv : VaultSolvencyInv cfg c) :
    VaultSolvencyInv cfg c' := by
  obtain ⟨st, v, hSt, hP, hV, hInit, hOwn, hDel, hCls, hSolv⟩ := hInv
  exact ⟨st, v, (tick_acct_eq hAccts _).trans hSt, hP, (tick_acct_eq hAccts _).trans hV,
    hInit, hOwn, hDel, hCls, hSolv⟩
theorem VaultSolvencyInv.of_externalTx {cfg : VaultSolvencyCfg}
    {allowedSigners : Pubkey → Prop} {c c' : Chain}
    (hProgOwned : ExtProgOwnedRule cfg.progId c c')
    (hSplAuth : ExtSplAuthRule cfg.isOffCurve cfg.isProgPda allowedSigners c c')
    (hInv : VaultSolvencyInv cfg c) : VaultSolvencyInv cfg c' := by
  obtain ⟨st, v, hSt, hP, hV, hInit, hVaultOwn, hDel, hCls, hSolv⟩ := hInv
  obtain ⟨st', hSt', hDE, _⟩ := externalTx_progOwned_dataOwnerEq hProgOwned hSt (cfg.hOwn st hP)
  obtain ⟨v', hV', hInit', _, hOwn', hDel', hCls', hBal⟩ :=
    externalTx_pda_vault_non_debit hSplAuth hV hInit (hVaultOwn ▸ cfg.hOff)
      (hVaultOwn ▸ cfg.hPda) hDel hCls
  refine ⟨st', v', hSt', cfg.hData hDE hP, hV', hInit', hOwn'.trans hVaultOwn, hDel', hCls', ?_⟩
  rw [← cfg.hLiab hDE]
  exact Nat.le_trans hSolv hBal

/-- Single-obligation trace invariant certificate over `ChainStep` / `ChainTrace`. -/
structure TraceInvCert (progId : Pubkey) (entrypoint : Ptr → SolanaM Unit)
    (isOffCurve : IsOffCurvePda) (isProgPda allowedSigners : Pubkey → Prop)
    (Inv : Chain → Prop) : Prop where
  step : ∀ {c c'},
    ChainStep progId entrypoint isOffCurve isProgPda allowedSigners c c' → Inv c → Inv c'

namespace TraceInvCert
variable {progId : Pubkey} {entrypoint : Ptr → SolanaM Unit}
variable {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners : Pubkey → Prop}
variable {Inv Inv1 Inv2 : Chain → Prop}
theorem ofBundle (b : ChainInvBundle progId entrypoint isOffCurve isProgPda allowedSigners Inv) :
    TraceInvCert progId entrypoint isOffCurve isProgPda allowedSigners Inv :=
  ⟨fun hStep hInv => b.preserves_step hStep hInv⟩
theorem preserves_trace (cert : TraceInvCert progId entrypoint isOffCurve isProgPda allowedSigners Inv)
    {c0 cN : Chain} (hTr : ChainTrace progId entrypoint isOffCurve isProgPda allowedSigners c0 cN)
    (hInit : Inv c0) : Inv cN := by
  induction hTr with
  | refl => exact hInit
  | step _ hStep ih => exact cert.step hStep ih
theorem and (c1 : TraceInvCert progId entrypoint isOffCurve isProgPda allowedSigners Inv1)
    (c2 : TraceInvCert progId entrypoint isOffCurve isProgPda allowedSigners Inv2) :
    TraceInvCert progId entrypoint isOffCurve isProgPda allowedSigners (fun c => Inv1 c ∧ Inv2 c) :=
  ⟨fun hStep ⟨h1, h2⟩ => ⟨c1.step hStep h1, c2.step hStep h2⟩⟩
theorem ofOwnerScoped {P : ChainAcct → Prop} {k : Pubkey}
    (hOwn : ∀ a, P a → a.owner = progId) (hData : ∀ {a b}, DataOwnerEq a b → P a → P b)
    (hTarget : TargetTxPres progId entrypoint isOffCurve allowedSigners (fun c => AcctAt P c k)) :
    TraceInvCert progId entrypoint isOffCurve isProgPda allowedSigners (fun c => AcctAt P c k) :=
  ofBundle ⟨hTarget, fun _ _ hAt _ hAccts => tick_preserves_acctAt hAccts hAt,
    fun _ _ hAt hProgOwned _ _ _ => externalTx_preserves_acctAt_chain hOwn hData hProgOwned hAt⟩
theorem ofVaultSolvency {cfg : VaultSolvencyCfg}
    (hTarget : TargetTxPres cfg.progId entrypoint cfg.isOffCurve allowedSigners
      (VaultSolvencyInv cfg)) :
    TraceInvCert cfg.progId entrypoint cfg.isOffCurve cfg.isProgPda allowedSigners
      (VaultSolvencyInv cfg) :=
  ofBundle ⟨hTarget, fun _ _ hInv _ hAccts => VaultSolvencyInv.of_accts_eq hAccts hInv,
    fun _ _ hInv hProgOwned _ hSplAuth _ =>
      VaultSolvencyInv.of_externalTx hProgOwned hSplAuth hInv⟩
end TraceInvCert

section SingleObligationLifts
variable {progId : Pubkey} {entrypoint : Ptr → SolanaM Unit}
variable {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners : Pubkey → Prop}
theorem chainStep_preserves_acctAt {P : ChainAcct → Prop} {k : Pubkey} {c c' : Chain}
    (hOwn : ∀ a, P a → a.owner = progId) (hData : ∀ {a b}, DataOwnerEq a b → P a → P b)
    (hTarget : TargetTxPres progId entrypoint isOffCurve allowedSigners (fun c => AcctAt P c k))
    (hStep : ChainStep progId entrypoint isOffCurve isProgPda allowedSigners c c')
    (hAt : AcctAt P c k) : AcctAt P c' k :=
  (TraceInvCert.ofOwnerScoped hOwn hData hTarget).step hStep hAt
theorem chainTrace_preserves_acctAt {P : ChainAcct → Prop} {k : Pubkey} {c0 cN : Chain}
    (hOwn : ∀ a, P a → a.owner = progId) (hData : ∀ {a b}, DataOwnerEq a b → P a → P b)
    (hTarget : TargetTxPres progId entrypoint isOffCurve allowedSigners (fun c => AcctAt P c k))
    (hTr : ChainTrace progId entrypoint isOffCurve isProgPda allowedSigners c0 cN)
    (hInit : AcctAt P c0 k) : AcctAt P cN k :=
  (TraceInvCert.ofOwnerScoped hOwn hData hTarget).preserves_trace hTr hInit
theorem chainStep_preserves_vaultSolvency {cfg : VaultSolvencyCfg} {c c' : Chain}
    (hTarget : TargetTxPres cfg.progId entrypoint cfg.isOffCurve allowedSigners
      (VaultSolvencyInv cfg))
    (hStep : ChainStep cfg.progId entrypoint cfg.isOffCurve cfg.isProgPda allowedSigners c c')
    (hInv : VaultSolvencyInv cfg c) : VaultSolvencyInv cfg c' :=
  (TraceInvCert.ofVaultSolvency hTarget).step hStep hInv
theorem chainTrace_preserves_vaultSolvency {cfg : VaultSolvencyCfg} {c0 cN : Chain}
    (hTarget : TargetTxPres cfg.progId entrypoint cfg.isOffCurve allowedSigners
      (VaultSolvencyInv cfg))
    (hTr : ChainTrace cfg.progId entrypoint cfg.isOffCurve cfg.isProgPda allowedSigners c0 cN)
    (hInit : VaultSolvencyInv cfg c0) : VaultSolvencyInv cfg cN :=
  (TraceInvCert.ofVaultSolvency hTarget).preserves_trace hTr hInit
end SingleObligationLifts

/-! ### 3. Multi-Program Trace Composition (`twoProg_trace_preserves`) -/

section TwoProg
variable {C : Type} {CoreStep ModStep ExtStep : C → C → Prop} {Inv : C → Prop}
theorem twoProgStep_preserves (hCore : ∀ c1 c2, CoreStep c1 c2 → Inv c1 → Inv c2)
    (hMod : ∀ c1 c2, ModStep c1 c2 → Inv c1 → Inv c2)
    (hExt : ∀ c1 c2, ExtStep c1 c2 → Inv c1 → Inv c2)
    {c1 c2 : C} (hStep : TwoProgStep CoreStep ModStep ExtStep c1 c2) (hInv : Inv c1) : Inv c2 := by
  cases hStep with
  | core h => exact hCore _ _ h hInv
  | mod h => exact hMod _ _ h hInv
  | ext h => exact hExt _ _ h hInv
/-- Multi-program interleaved trace invariant composition over `Star (TwoProgStep ...)`. -/
theorem twoProg_trace_preserves (hCore : ∀ c1 c2, CoreStep c1 c2 → Inv c1 → Inv c2)
    (hMod : ∀ c1 c2, ModStep c1 c2 → Inv c1 → Inv c2)
    (hExt : ∀ c1 c2, ExtStep c1 c2 → Inv c1 → Inv c2)
    {c0 cN : C} (hTr : Star (TwoProgStep CoreStep ModStep ExtStep) c0 cN) (hInit : Inv c0) :
    Inv cN := by
  induction hTr with
  | refl => exact hInit
  | snoc _ hStep ih => exact twoProgStep_preserves hCore hMod hExt hStep ih
/-- Contract-coupled multi-program trace composition (caller assumes core step contract). -/
theorem twoProg_trace_preserves_with_contract {CoreContract : C → C → Prop}
    (hCoreSound : ∀ c1 c2, CoreStep c1 c2 → CoreContract c1 c2 ∧ (Inv c1 → Inv c2))
    (hModGivenCore : (∀ c1 c2, CoreStep c1 c2 → CoreContract c1 c2) →
      ∀ c1 c2, ModStep c1 c2 → Inv c1 → Inv c2)
    (hExt : ∀ c1 c2, ExtStep c1 c2 → Inv c1 → Inv c2)
    {c0 cN : C} (hTr : Star (TwoProgStep CoreStep ModStep ExtStep) c0 cN) (hInit : Inv c0) :
    Inv cN :=
  linked_callee_joint_trace_preserves CoreStep ModStep ExtStep CoreContract Inv
    hCoreSound hModGivenCore hExt hTr hInit
end TwoProg

/-! ### 4. `svm_trace_step` & `svm_chain_inv` Tactics -/

section Tactics
open Lean Elab Tactic Meta

private def tryApplyClose (e : Expr) : TacticM Bool := do
  let saved ← saveState
  try
    let subgoals ← (← getMainGoal).apply e
    for pass in #[true, false] do
      for g in subgoals do
        if !(← g.isAssigned) then
          if !pass || (← g.withContext (isProp (← g.getType))) then
            unless ← g.assumptionCore do
              restoreState saved
              return false
    replaceMainGoal []
    return true
  catch _ =>
    restoreState saved
    return false

private def exprsWithHead (headName : Name) : TacticM (Array Expr) := do
  let mut res : Array Expr := #[]
  for ldecl in ← getLCtx do
    if !ldecl.isImplementationDetail then
      if (← instantiateMVars ldecl.type).getAppFn.constName? == some headName then
        res := res.push ldecl.toExpr
  return res

private def runTraceStepCore : TacticM Bool := do
  withMainContext do
    for hCert in ← exprsWithHead ``TraceInvCert do
      if ← tryApplyClose (← mkAppM ``TraceInvCert.step #[hCert]) then return true
      if ← tryApplyClose (← mkAppM ``TraceInvCert.preserves_trace #[hCert]) then return true
    for hBund in ← exprsWithHead ``ChainInvBundle do
      if ← tryApplyClose (← mkAppM ``ChainInvBundle.preserves_step #[hBund]) then return true
      if ← tryApplyClose (← mkAppM ``ChainInvBundle.preserves_trace #[hBund]) then return true
    for nm in #[``ChainStep.slot_mono, ``ChainTrace.slot_mono,
        ``OwnerScopedAgaveStep.slot_mono, ``OwnerScopedAgaveHistory.slot_mono,
        ``tick_acct_eq, ``tick_acctOrEmpty_eq, ``tick_preserves_acctAt,
        ``VaultSolvencyInv.of_accts_eq, ``VaultSolvencyInv.of_externalTx,
        ``externalTx_preserves_acctAt_chain, ``externalTx_progOwned_dataOwnerEq,
        ``externalTx_pda_vault_non_debit, ``twoProgStep_preserves,
        ``twoProg_trace_preserves, ``ChainTrace.step, ``Star.snoc] do
      if ← tryApplyClose (← mkConstWithFreshMVarLevels nm) then return true
    return false

/-- Discharge `ChainTrace.step` / `ChainStep.tick` / `ChainStep.externalTx` / `TwoProgStep`
    readback, slot-monotonicity, and single-step/trace preservation goals. Fails cleanly with
    zero panics on non-matching goals. -/
elab "svm_trace_step" : tactic => do
  unless ← runTraceStepCore do
    throwError "svm_trace_step: goal does not match a ChainStep/ChainTrace/tick/externalTx/TwoProgStep rule"

private def closeBranch (g : MVarId) : TacticM Bool := do
  if ← g.assumptionCore then return true
  let origGoals ← getGoals
  let saved ← saveState
  try
    let (_, g') ← g.intros
    setGoals [g']
    if ← runTraceStepCore then
      setGoals origGoals
      return true
    restoreState saved
    return false
  catch _ =>
    restoreState saved
    return false

private def tryLiftWithWitness (nm : Name) (hWit : Expr) : TacticM Bool := do
  let saved ← saveState
  try
    let subgoals ← (← getMainGoal).apply (← mkConstWithFreshMVarLevels nm)
    let mut matched := false
    for g in subgoals do
      if !(← g.isAssigned) && !matched then
        if ← g.withContext (isDefEq (← g.getType) (← inferType hWit)) then
          g.assign hWit
          matched := true
    unless matched do
      restoreState saved
      return false
    let mut rem : List MVarId := []
    for g in subgoals do
      if !(← g.isAssigned) then
        if ← g.withContext (isProp (← g.getType)) then
          if !(← closeBranch g) then rem := rem ++ [g]
    for g in subgoals do
      if !(← g.isAssigned) && !rem.contains g then rem := rem ++ [g]
    replaceMainGoal rem
    return true
  catch _ =>
    restoreState saved
    return false

/-- Split a `ChainTrace`, `ChainStep`, or `Star (TwoProgStep ...)` preservation goal,
    automatically closing `tick` and `externalTx` (owner-scoped NI / PDA vault non-debit)
    branches and any branches already in context, leaving ONLY the remaining `targetTx`
    obligation(s). Fails cleanly on non-matching goals. -/
elab "svm_chain_inv" : tactic => do
  withMainContext do
    for hTr in ← exprsWithHead ``ChainTrace do
      for nm in #[``chainTrace_preserves_vaultSolvency, ``chainTrace_preserves_acctAt,
                  ``chainTrace_preserves] do
        if ← tryLiftWithWitness nm hTr then return
    for hStep in ← exprsWithHead ``ChainStep do
      for nm in #[``chainStep_preserves_vaultSolvency, ``chainStep_preserves_acctAt,
                  ``chainStep_preserves] do
        if ← tryLiftWithWitness nm hStep then return
    for hStar in ← exprsWithHead ``Star do
      if ← tryLiftWithWitness ``twoProg_trace_preserves hStar then return
    throwError "svm_chain_inv: no matching ChainTrace, ChainStep, or TwoProgStep trace hypothesis in context"
end Tactics

/-! ### 5. Self-Contained Synthetic Benchmarks (`< 20k` Heartbeats) & Negative Regression -/

namespace SelfTest

open Lean Elab Tactic in
local elab "check_chain_budget " name:str tac:tacticSeq : tactic => do
  let start ← IO.getNumHeartbeats
  evalTactic tac
  let used := (← IO.getNumHeartbeats) - start
  if used ≥ 20000 * 1000 then
    throwError "{name.getString} used {used / 1000} heartbeats (limit: 20000)"
  logInfo m!"{name.getString}: {used / 1000} heartbeats"

/-- Synthetic 2-opcode vault program (opcode 0 = deposit, opcode 1 = withdraw, others fail). -/
private def synthVaultProg (input : Ptr) : SolanaM Unit := do
  let (_, _, ix, _) ← Input.parseIxOnly input
  SolanaM.require (ix.len ≥ 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  match op with
  | 0 => pure ()
  | 1 => pure ()
  | _ => SolanaM.fail Err.invalidInstructionData

/-- Benchmark 1a: Full `ChainTrace` PDA vault solvency preservation over `synthVaultProg`
    via `svm_chain_inv` (`tick` + `externalTx` discharged automatically). -/
private theorem bench_vault_trace_solvency
    {cfg : VaultSolvencyCfg} {allowedSigners : Pubkey → Prop} {c0 cN : Chain}
    (hHandler : TargetTxPres cfg.progId synthVaultProg cfg.isOffCurve allowedSigners
      (VaultSolvencyInv cfg))
    (hTr : ChainTrace cfg.progId synthVaultProg cfg.isOffCurve cfg.isProgPda allowedSigners c0 cN)
    (hInit : VaultSolvencyInv cfg c0) :
    VaultSolvencyInv cfg cN := by
  check_chain_budget "Benchmark 1a: ChainTrace vault solvency (svm_chain_inv)"
    svm_chain_inv

/-- Benchmark 1b: Full `ChainTrace` owner-scoped non-interference (`AcctAt`) preservation over
    `synthVaultProg`, leaving ONLY the `targetTx` handler obligation. -/
private theorem bench_vault_trace_owner_ni
    {progId k : Pubkey} {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners : Pubkey → Prop}
    {P : ChainAcct → Prop} {c0 cN : Chain}
    (hOwn : ∀ a, P a → a.owner = progId) (hData : ∀ {a b}, DataOwnerEq a b → P a → P b)
    (hDepositWithdraw : ∀ c metas signers ix sPost,
      AcctAt P c k →
      synthVaultProg ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () sPost →
      AcctAt P (commitTx c metas signers sPost) k)
    (hTr : ChainTrace progId synthVaultProg isOffCurve isProgPda allowedSigners c0 cN)
    (hInit : AcctAt P c0 k) :
    AcctAt P cN k := by
  check_chain_budget "Benchmark 1b: ChainTrace owner-scoped NI (svm_chain_inv)"
    svm_chain_inv
    intro c metas signers ix sPost hAt _ hOk
    exact hDepositWithdraw c metas signers ix sPost hAt hOk

/-- Benchmark 2: Two-program interleaved trace invariant preservation via
    `twoProg_trace_preserves` + `svm_trace_step`. -/
private theorem bench_twoProg_interleaved_trace
    {cfg : VaultSolvencyCfg} {coreProg modProg : Ptr → SolanaM Unit}
    {allowedSigners : Pubkey → Prop} {c0 cN : Chain}
    (hCoreCert : TraceInvCert cfg.progId coreProg cfg.isOffCurve cfg.isProgPda allowedSigners
      (VaultSolvencyInv cfg))
    (hModCert : TraceInvCert cfg.progId modProg cfg.isOffCurve cfg.isProgPda allowedSigners
      (VaultSolvencyInv cfg))
    (hTr : Star (TwoProgStep
      (ChainStep cfg.progId coreProg cfg.isOffCurve cfg.isProgPda allowedSigners)
      (ChainStep cfg.progId modProg cfg.isOffCurve cfg.isProgPda allowedSigners)
      (fun c c' => c.slot.toNat ≤ c'.slot.toNat ∧ c'.accts = c.accts)) c0 cN)
    (hInit : VaultSolvencyInv cfg c0) :
    VaultSolvencyInv cfg cN := by
  check_chain_budget "Benchmark 2: Two-program interleaved trace (twoProg + svm_trace_step)"
    refine twoProg_trace_preserves ?_ ?_ ?_ hTr hInit
    · intro _ _ hStep hInv
      svm_trace_step
    · intro _ _ hStep hInv
      svm_trace_step
    · intro _ _ hTick hInv
      have hAccts := hTick.2
      svm_trace_step

/-- Negative regression: `svm_chain_inv` and `svm_trace_step` must fail cleanly without panics
    on non-matching goals. -/
example (_x : Nat) (hEq : _x = _x) : _x = _x := by
  fail_if_success svm_chain_inv
  fail_if_success svm_trace_step
  exact hEq

end SelfTest

end LeanSVM.Verify.ChainInvTactic

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.ChainInvTactic."
