import LeanSVM.Verify.DslLedger
import LeanSVM.Verify.DslMultiWrite
import LeanSVM.Verify.DslBranch
import LeanSVM.Verify.DslCpiEffect
import LeanSVM.Verify.DslCpiEffectExt
import LeanSVM.Verify.Token2022Cpi

/-!
# LeanSVM.Verify.DslLedgerExt

Generalizes `DslLedger` (`LedgerSpec` / `KeyedLedger` solvency preservation, Issue #128 Item #6)
directly over:
1. `VerifiedHandlerN` & `VerifiedHandlerNEv` (arbitrary `k` write targets, zero `∀ hOpStep` boilerplate).
2. `BranchHandlerN` (arbitrary `k` joined-footprint targets with clean `cond = true` / `cond = false`
   branch-split local delta VCs).
3. `VerifiedCpiEffectHandler` & `VerifiedCpiClockHandler` (`.none`, `.splTransfer`, AND
   `.splTransfer2022` Token-2022 vaults, injecting exact SPL / Token-2022 vault balance deltas).
4. Direct `Token2022Cpi.token2022_transferChecked_exact_delta` runtime-to-ledger solvency bridge for
   165B and 170B `ImmutableOwner` Token-2022 ATAs (`fee = 0`).
5. Multi-op `DslLedgerStep` / `DslLedgerReach` solvency preservation across heterogeneous
   `VerifiedHandlerN`, `BranchHandlerN`, `VerifiedCpiEffectHandler`, `VerifiedCpiClockHandler`,
   and external vault donations — eliminating user-written `∀ hOpStep` boilerplate!
-/

set_option autoImplicit false

namespace LeanSVM.Verify.DslLedgerExt

open LeanSVM LeanSVM.Token2022 LeanSVM.Verify LeanSVM.Verify.Query
  LeanSVM.Verify.HandlerContract LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
  LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.DslBranch LeanSVM.Verify.DslCpiEffect
  LeanSVM.Verify.DslCpiEffectExt LeanSVM.Verify.DslLedger

/-! ### 1. Generic `slotsListN` Membership Helper -/

theorem mem_slotsListN_iff {α : Type} :
    ∀ {k : Nat} (f : Fin k → α) (y : α), y ∈ slotsListN k f ↔ ∃ i : Fin k, f i = y
  | 0, _, _ => by simp [slotsListN]
  | k + 1, f, y => by
    simp only [slotsListN, List.mem_cons, mem_slotsListN_iff]
    constructor
    · rintro (rfl | ⟨i, rfl⟩)
      · exact ⟨0, rfl⟩
      · exact ⟨i.succ, rfl⟩
    · rintro ⟨i, rfl⟩
      refine Fin.cases (Or.inl rfl) (fun j => Or.inr ⟨j, rfl⟩) i

theorem not_mem_slotsListN_iff {α : Type} {k : Nat} (f : Fin k → α) (y : α) :
    y ∉ slotsListN k f ↔ ∀ i : Fin k, y ≠ f i := by
  rw [mem_slotsListN_iff]
  constructor
  · intro h i hEq
    exact h ⟨i, hEq.symm⟩
  · rintro h ⟨i, rfl⟩
    exact h i rfl

/-! ### 2. `VerifiedHandlerN` & `VerifiedHandlerNEv` Ledger and Solvency VCs -/

section MultiWriteLedger

variable {k : Nat} {ι α β : Type} {len : UInt64}
variable {c : Chain} {s : Scope} {pda : Pubkey → Pubkey → Prop} {ok : Bool}
  {result : Pubkey → Option ChainAcct}

/-- Target key footprint list for a `k`-target `VerifiedHandlerN`. -/
def handlerNFootprint (h : VerifiedHandlerN k ι len α β) (x : Query.Inputs ι) : List Pubkey :=
  slotsListN k (fun i => x.key (h.targets i))

/-- Target key footprint list for a `k`-target `VerifiedHandlerNEv`. -/
def handlerNEvFootprint (h : VerifiedHandlerNEv k ι len α β) (x : Query.Inputs ι) : List Pubkey :=
  slotsListN k (fun i => x.key (h.targets i))

/-- Per-op ledger monotonicity VC for arbitrary `k`-target `VerifiedHandlerN`. -/
theorem verifiedHandlerN_preserves_ledger (h : VerifiedHandlerN k ι len α β)
    (L : LedgerSpec) (x : Query.Inputs ι) (slot : UInt64)
    (step : (h.model x slot).Outcome pda s c ok result)
    (live : ∀ q ∈ L.keys, (∀ i : Fin k, q ≠ x.key (h.targets i)) →
      ∀ r, c.accts q = some r → r.lamports ≠ 0)
    (hLocal : ok = true → (h.model x slot).Enabled pda s c.acctOrEmpty →
      L.localSum (handlerNFootprint h x) result ≤ L.localSum (handlerNFootprint h x) c.accts) :
    L.total result ≤ L.total c.accts := by
  cases hOk : ok with
  | false => exact (show result = c.accts by simpa [hOk] using step.2) ▸ Nat.le_refl _
  | true =>
    refine L.delta_preserves_le (fp := handlerNFootprint h x) (fun q hq hNot => ?_)
      (hLocal hOk (step.1.mp hOk))
    have hNe := (not_mem_slotsListN_iff (fun i => x.key (h.targets i)) q).mp hNot
    rw [h.nonTarget_unchanged x slot step hNe (live q hq hNe)]

/-- Per-op exact ledger conservation VC for arbitrary `k`-target `VerifiedHandlerN`. -/
theorem verifiedHandlerN_preserves_ledger_eq (h : VerifiedHandlerN k ι len α β)
    (L : LedgerSpec) (x : Query.Inputs ι) (slot : UInt64)
    (step : (h.model x slot).Outcome pda s c ok result)
    (live : ∀ q ∈ L.keys, (∀ i : Fin k, q ≠ x.key (h.targets i)) →
      ∀ r, c.accts q = some r → r.lamports ≠ 0)
    (hLocal : ok = true → (h.model x slot).Enabled pda s c.acctOrEmpty →
      L.localSum (handlerNFootprint h x) result = L.localSum (handlerNFootprint h x) c.accts) :
    L.total result = L.total c.accts := by
  cases hOk : ok with
  | false => rw [show result = c.accts by simpa [hOk] using step.2]
  | true =>
    refine L.delta_preserves_ledger (fp := handlerNFootprint h x) (fun q hq hNot => ?_)
      (hLocal hOk (step.1.mp hOk))
    have hNe := (not_mem_slotsListN_iff (fun i => x.key (h.targets i)) q).mp hNot
    rw [h.nonTarget_unchanged x slot step hNe (live q hq hNe)]

/-- Per-op solvency preservation VC for arbitrary `k`-target `VerifiedHandlerN`
    (vault account outside the `k` program-owned targets). -/
theorem verifiedHandlerN_preserves_solvency (h : VerifiedHandlerN k ι len α β)
    (L : LedgerSpec) (vaultKey : Pubkey) (x : Query.Inputs ι) (slot : UInt64)
    (step : (h.model x slot).Outcome pda s c ok result)
    (hVaultNe : ∀ i : Fin k, vaultKey ≠ x.key (h.targets i))
    (hVaultLive : ∀ r, c.accts vaultKey = some r → r.lamports ≠ 0)
    (live : ∀ q ∈ L.keys, (∀ i : Fin k, q ≠ x.key (h.targets i)) →
      ∀ r, c.accts q = some r → r.lamports ≠ 0)
    (hSolv : L.Solvent vaultKey c.accts)
    (hLocal : ok = true → (h.model x slot).Enabled pda s c.acctOrEmpty →
      L.localSum (handlerNFootprint h x) result ≤ L.localSum (handlerNFootprint h x) c.accts) :
    L.Solvent vaultKey result := by
  have hTot := verifiedHandlerN_preserves_ledger h L x slot step live hLocal
  simpa [LedgerSpec.Solvent, vaultSplBalance,
    h.nonTarget_unchanged x slot step hVaultNe hVaultLive] using Nat.le_trans hTot hSolv

/-- Non-target frame preservation for `VerifiedHandlerNEv` (matching `VerifiedHandlerN.nonTarget_unchanged`). -/
theorem verifiedHandlerNEv_nonTarget_unchanged (h : VerifiedHandlerNEv k ι len α β)
    {q : Pubkey} (x : Query.Inputs ι) (slot : UInt64)
    (step : (h.model x slot).Outcome pda s c ok result)
    (ne : ∀ i : Fin k, q ≠ x.key (h.targets i))
    (live : ∀ r, c.accts q = some r → r.lamports ≠ 0) :
    result q = c.accts q := by
  refine outcome_unchanged_of_apply_eq step ?_ live
  unfold VerifiedHandlerNEv.model UpdateNEv.model
  cases h.toUpdateNEv.evalWords x slot with
  | error _ => rfl
  | ok fs =>
    dsimp only [UpdateN.contract]
    exact contractNGo_other k (fun i => x.key (h.toUpdateNEv.targets i)) fs (.require true)
      c.acctOrEmpty ne

/-- Per-op solvency preservation VC for arbitrary `k`-target `VerifiedHandlerNEv`. -/
theorem verifiedHandlerNEv_preserves_solvency (h : VerifiedHandlerNEv k ι len α β)
    (L : LedgerSpec) (vaultKey : Pubkey) (x : Query.Inputs ι) (slot : UInt64)
    (step : (h.model x slot).Outcome pda s c ok result)
    (hVaultNe : ∀ i : Fin k, vaultKey ≠ x.key (h.targets i))
    (hVaultLive : ∀ r, c.accts vaultKey = some r → r.lamports ≠ 0)
    (live : ∀ q ∈ L.keys, (∀ i : Fin k, q ≠ x.key (h.targets i)) →
      ∀ r, c.accts q = some r → r.lamports ≠ 0)
    (hSolv : L.Solvent vaultKey c.accts)
    (hLocal : ok = true → (h.model x slot).Enabled pda s c.acctOrEmpty →
      L.localSum (handlerNEvFootprint h x) result ≤ L.localSum (handlerNEvFootprint h x) c.accts) :
    L.Solvent vaultKey result := by
  cases ok with
  | false => exact (show result = c.accts by simpa using step.2) ▸ hSolv
  | true =>
    have hTot : L.total result ≤ L.total c.accts :=
      L.delta_preserves_le (fp := handlerNEvFootprint h x) (fun q hq hNot => by
        have hNe := (not_mem_slotsListN_iff (fun i => x.key (h.targets i)) q).mp hNot
        rw [verifiedHandlerNEv_nonTarget_unchanged h x slot step hNe (live q hq hNe)])
        (hLocal rfl (step.1.mp rfl))
    simpa [LedgerSpec.Solvent, vaultSplBalance,
      verifiedHandlerNEv_nonTarget_unchanged h x slot step hVaultNe hVaultLive] using
      Nat.le_trans hTot hSolv

end MultiWriteLedger

/-! ### 3. `BranchHandlerN` Branch-Split Ledger and Solvency VCs -/

section BranchLedger

variable {k : Nat} {ι α β₁ β₂ : Type} {len : UInt64}
variable {c : Chain} {s : Scope} {pda : Pubkey → Pubkey → Prop} {ok : Bool}
  {result : Pubkey → Option ChainAcct}

/-- Joined target key footprint list for a `BranchHandlerN`. -/
def branchNFootprint (h : BranchHandlerN k ι len α β₁ β₂) (x : Query.Inputs ι) : List Pubkey :=
  slotsListN k (fun i => x.key (h.targets i))

/-- Extract the read value `a` and branch evaluation from an enabled `BranchHandlerN.model`. -/
theorem branchHandlerN_enabled_read (h : BranchHandlerN k ι len α β₁ β₂)
    (x : Query.Inputs ι) (slot : UInt64)
    (hEn : (h.model x slot).Enabled pda s c.acctOrEmpty) :
    len.toNat ≤ x.ix.size ∧
    ∃ a : α, (guardedRead h.specs h.errAlias h.distinct h.read).eval x = .ok a ∧
      ((h.cond a slot = true ∧ ∃ b₁, (h.computeTrue a slot).eval = .ok b₁) ∨
       (h.cond a slot = false ∧ ∃ b₂, (h.computeFalse a slot).eval = .ok b₂)) := by
  unfold BranchHandlerN.model BranchUpdateN.model at hEn
  cases hEv : h.toUpdate.eval x slot with
  | error _ =>
    rw [hEv] at hEn
    exact False.elim (Bool.noConfusion hEn)
  | ok fs =>
    unfold BranchUpdateN.eval BranchHandlerN.toUpdate at hEv
    dsimp only at hEv
    by_cases hLt : x.ix.size < len.toNat
    · simp [hLt, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hEv
    · have hGe : len.toNat ≤ x.ix.size := Nat.le_of_not_lt hLt
      simp only [hLt, ↓reduceIte, Bind.bind, Except.bind] at hEv
      cases hR : (guardedRead h.specs h.errAlias h.distinct h.read).eval x with
      | error _ => simp [hR] at hEv
      | ok a =>
        rw [hR] at hEv
        dsimp only at hEv
        cases hC : h.cond a slot with
        | true =>
          simp only [hC, ↓reduceIte] at hEv
          cases hB : (h.computeTrue a slot).eval with
          | error _ => simp [hB] at hEv
          | ok b₁ => exact ⟨hGe, a, rfl, Or.inl ⟨hC, b₁, hB⟩⟩
        | false =>
          simp only [hC, Bool.false_eq_true, ↓reduceIte] at hEv
          cases hB : (h.computeFalse a slot).eval with
          | error _ => simp [hB] at hEv
          | ok b₂ => exact ⟨hGe, a, rfl, Or.inr ⟨hC, b₂, hB⟩⟩

/-- Branch-split ledger monotonicity VC for `BranchHandlerN`: splits cleanly into
    `hTrue` (`h.cond a slot = true`) and `hFalse` (`h.cond a slot = false`). -/
theorem branchHandlerN_preserves_ledger (h : BranchHandlerN k ι len α β₁ β₂)
    (L : LedgerSpec) (x : Query.Inputs ι) (slot : UInt64)
    (step : (h.model x slot).Outcome pda s c ok result)
    (live : ∀ q ∈ L.keys, (∀ i : Fin k, q ≠ x.key (h.targets i)) →
      ∀ r, c.accts q = some r → r.lamports ≠ 0)
    (hTrue : ∀ a b₁, ok = true → (h.model x slot).Enabled pda s c.acctOrEmpty →
      (guardedRead h.specs h.errAlias h.distinct h.read).eval x = .ok a →
      h.cond a slot = true → (h.computeTrue a slot).eval = .ok b₁ →
      L.localSum (branchNFootprint h x) result ≤ L.localSum (branchNFootprint h x) c.accts)
    (hFalse : ∀ a b₂, ok = true → (h.model x slot).Enabled pda s c.acctOrEmpty →
      (guardedRead h.specs h.errAlias h.distinct h.read).eval x = .ok a →
      h.cond a slot = false → (h.computeFalse a slot).eval = .ok b₂ →
      L.localSum (branchNFootprint h x) result ≤ L.localSum (branchNFootprint h x) c.accts) :
    L.total result ≤ L.total c.accts := by
  cases hOk : ok with
  | false => exact (show result = c.accts by simpa [hOk] using step.2) ▸ Nat.le_refl _
  | true =>
    have hEn := step.1.mp hOk
    obtain ⟨_, a, hR, hBr⟩ := branchHandlerN_enabled_read h x slot hEn
    have hLoc : L.localSum (branchNFootprint h x) result ≤ L.localSum (branchNFootprint h x) c.accts := by
      rcases hBr with ⟨hC, b₁, hB⟩ | ⟨hC, b₂, hB⟩
      · exact hTrue a b₁ hOk hEn hR hC hB
      · exact hFalse a b₂ hOk hEn hR hC hB
    refine L.delta_preserves_le (fp := branchNFootprint h x) (fun q hq hNot => ?_) hLoc
    have hNe := (not_mem_slotsListN_iff (fun i => x.key (h.targets i)) q).mp hNot
    rw [h.nonTarget_unchanged x slot step hNe (live q hq hNe)]

/-- Branch-split solvency preservation VC for `BranchHandlerN`. -/
theorem branchHandlerN_preserves_solvency (h : BranchHandlerN k ι len α β₁ β₂)
    (L : LedgerSpec) (vaultKey : Pubkey) (x : Query.Inputs ι) (slot : UInt64)
    (step : (h.model x slot).Outcome pda s c ok result)
    (hVaultNe : ∀ i : Fin k, vaultKey ≠ x.key (h.targets i))
    (hVaultLive : ∀ r, c.accts vaultKey = some r → r.lamports ≠ 0)
    (live : ∀ q ∈ L.keys, (∀ i : Fin k, q ≠ x.key (h.targets i)) →
      ∀ r, c.accts q = some r → r.lamports ≠ 0)
    (hSolv : L.Solvent vaultKey c.accts)
    (hTrue : ∀ a b₁, ok = true → (h.model x slot).Enabled pda s c.acctOrEmpty →
      (guardedRead h.specs h.errAlias h.distinct h.read).eval x = .ok a →
      h.cond a slot = true → (h.computeTrue a slot).eval = .ok b₁ →
      L.localSum (branchNFootprint h x) result ≤ L.localSum (branchNFootprint h x) c.accts)
    (hFalse : ∀ a b₂, ok = true → (h.model x slot).Enabled pda s c.acctOrEmpty →
      (guardedRead h.specs h.errAlias h.distinct h.read).eval x = .ok a →
      h.cond a slot = false → (h.computeFalse a slot).eval = .ok b₂ →
      L.localSum (branchNFootprint h x) result ≤ L.localSum (branchNFootprint h x) c.accts) :
    L.Solvent vaultKey result := by
  have hTot := branchHandlerN_preserves_ledger h L x slot step live hTrue hFalse
  simpa [LedgerSpec.Solvent, vaultSplBalance,
    h.nonTarget_unchanged x slot step hVaultNe hVaultLive] using Nat.le_trans hTot hSolv

end BranchLedger

/-! ### 4. `VerifiedCpiEffectHandler` & `VerifiedCpiClockHandler` (Incl. Token-2022 Vaults!) -/

section CpiEffectLedger

variable {ι α β : Type} {len : UInt64}
variable {c : Chain} {s : Scope} {pda : Pubkey → Pubkey → Prop} {ok : Bool}
  {result : Pubkey → Option ChainAcct}

/-- A successful Token-2022 invocation passed its extra check. The check writes
    nothing, so the underlying transfer commits exactly the same accounts.
    This implication is restricted to success. A failed check need not disable SPL. -/
private theorem spl2022_success_to_spl (h : VerifiedCpiEffectHandler ι len α β)
    (spl : SplTransferCall ι α β) (allowKyc : Bool)
    (hEff : h.effect = .splTransfer2022 spl allowKyc)
    (x : Query.Inputs ι) (slot : UInt64)
    (step : (h.model x slot c.acctOrEmpty).Outcome pda s c true result) :
    (h.toCpiHandler.splModel spl x slot c.acctOrEmpty).Outcome pda s c true result := by
  unfold VerifiedCpiEffectHandler.model at step
  rw [hEff] at step
  have hEn := step.1.mp rfl
  have hPost := step.2
  unfold VerifiedCpiHandler2.splModel VerifiedCpiHandler2.splBody
  unfold VerifiedCpiEffectHandler.eval at hEn hPost
  cases hEv : h.toCpiHandler.eval x slot with
  | error _ =>
    rw [hEv] at hEn
    exact False.elim (Bool.noConfusion hEn.2.2)
  | ok r =>
    rw [hEv] at hEn hPost
    obtain ⟨hLoc, hGrants, hBody⟩ := hEn
    exact ⟨iff_of_true rfl ⟨hLoc, hGrants, ((guardContract_enabled ..).mp hBody).2⟩, hPost⟩

/-- **Token-2022 / Dual-SPL Deposit & Withdraw Solvency VC** for `VerifiedCpiEffectHandler`
    with `h.effect = .splTransfer2022 spl allowKyc`: automatically derives the exact vault
    balance change (`vault' = vault + amt` for `isDeposit = true`, `vault' + amt = vault` for
    `isDeposit = false`) for BOTH 165B SPL and 170B `ImmutableOwner` Token-2022 vaults! -/
theorem verifiedCpiEffect_spl2022_preserves_solvency (isDeposit : Bool)
    (h : VerifiedCpiEffectHandler ι len α β) (L : LedgerSpec) (vaultKey : Pubkey)
    (spl : SplTransferCall ι α β) (allowKyc : Bool)
    (hEff : h.effect = .splTransfer2022 spl allowKyc)
    (x : Query.Inputs ι) (slot : UInt64)
    (step : (h.model x slot c.acctOrEmpty).Outcome pda s c ok result)
    (hDist : (h.first, h.second) ∈ h.distinct ∨ (h.second, h.first) ∈ h.distinct)
    (hVaultSide : if isDeposit then vaultKey = x.key spl.dst else vaultKey = x.key spl.src)
    (hVaultNe₁ : vaultKey ≠ x.key h.first) (hVaultNe₂ : vaultKey ≠ x.key h.second)
    (hVaultLive : ∀ r, c.accts vaultKey = some r → r.lamports ≠ 0)
    (hSplOut : ∀ q ∈ L.keys, q ≠ x.key h.first → q ≠ x.key h.second →
      (q = x.key spl.src ∨ q = x.key spl.dst) → L.contrib q (result q) = L.contrib q (c.accts q))
    (live : ∀ q ∈ L.keys, q ≠ x.key h.first → q ≠ x.key h.second →
      q ≠ x.key spl.src → q ≠ x.key spl.dst → ∀ r, c.accts q = some r → r.lamports ≠ 0)
    (hSolv : L.Solvent vaultKey c.accts)
    (hLocal : ∀ a bVal fs₁ fs₂, ok = true → h.eval x slot = .ok (a, bVal, fs₁, fs₂) →
      let amt := (spl.amount a bVal).toNat
      if isDeposit then
        L.singleContrib (x.key h.first) result + L.singleContrib (x.key h.second) result ≤
          L.singleContrib (x.key h.first) c.accts + L.singleContrib (x.key h.second) c.accts + amt
      else
        L.singleContrib (x.key h.first) result + L.singleContrib (x.key h.second) result + amt ≤
          L.singleContrib (x.key h.first) c.accts + L.singleContrib (x.key h.second) c.accts) :
    L.Solvent vaultKey result := by
  cases ok with
  | false => exact (show result = c.accts by simpa using step.2) ▸ hSolv
  | true =>
    have hVaultKey : vaultKey = if isDeposit then x.key spl.dst else x.key spl.src := by
      cases isDeposit
      · exact hVaultSide
      · exact hVaultSide
    exact DslLedger.VerifiedCpiHandler2.preserves_solvency_of_spl_model h.toCpiHandler
      isDeposit L vaultKey spl x slot (spl2022_success_to_spl h spl allowKyc hEff x slot step)
      hDist hVaultKey hVaultNe₁ hVaultNe₂ hVaultLive hSplOut live hSolv hLocal

/-- **Clock-Guarded Token-2022 / Dual-SPL Solvency VC** for `VerifiedCpiClockHandler`:
    lifts `verifiedCpiEffect_spl2022_preserves_solvency` directly through `h.withPreReadClock guard`. -/
theorem verifiedCpiClock_spl2022_preserves_solvency (isDeposit : Bool)
    (h : VerifiedCpiClockHandler ι len α β) (L : LedgerSpec) (vaultKey : Pubkey)
    (spl : SplTransferCall ι α β) (allowKyc : Bool)
    (hEff : h.base.effect = .splTransfer2022 spl allowKyc)
    (x : Query.Inputs ι) (slot : UInt64)
    (step : (h.model x slot c.acctOrEmpty).Outcome pda s c ok result)
    (hDist : (h.base.first, h.base.second) ∈ h.base.distinct ∨
             (h.base.second, h.base.first) ∈ h.base.distinct)
    (hVaultSide : if isDeposit then vaultKey = x.key spl.dst else vaultKey = x.key spl.src)
    (hVaultNe₁ : vaultKey ≠ x.key h.base.first) (hVaultNe₂ : vaultKey ≠ x.key h.base.second)
    (hVaultLive : ∀ r, c.accts vaultKey = some r → r.lamports ≠ 0)
    (hSplOut : ∀ q ∈ L.keys, q ≠ x.key h.base.first → q ≠ x.key h.base.second →
      (q = x.key spl.src ∨ q = x.key spl.dst) → L.contrib q (result q) = L.contrib q (c.accts q))
    (live : ∀ q ∈ L.keys, q ≠ x.key h.base.first → q ≠ x.key h.base.second →
      q ≠ x.key spl.src → q ≠ x.key spl.dst → ∀ r, c.accts q = some r → r.lamports ≠ 0)
    (hSolv : L.Solvent vaultKey c.accts)
    (hLocal : ∀ a bVal fs₁ fs₂, ok = true →
      (h.guard slot).eval x = .ok () → h.base.eval x slot = .ok (a, bVal, fs₁, fs₂) →
      let amt := (spl.amount a bVal).toNat
      if isDeposit then
        L.singleContrib (x.key h.base.first) result + L.singleContrib (x.key h.base.second) result ≤
          L.singleContrib (x.key h.base.first) c.accts +
            L.singleContrib (x.key h.base.second) c.accts + amt
      else
        L.singleContrib (x.key h.base.first) result +
            L.singleContrib (x.key h.base.second) result + amt ≤
          L.singleContrib (x.key h.base.first) c.accts +
            L.singleContrib (x.key h.base.second) c.accts) :
    L.Solvent vaultKey result := by
  cases ok with
  | false => exact (show result = c.accts by simpa using step.2) ▸ hSolv
  | true =>
    have hEn := step.1.mp rfl
    obtain ⟨hGIsOk, hBaseEn⟩ := (guardContract_enabled ..).mp hEn
    have hGOk : (h.guard slot).eval x = .ok () := by
      cases hG : (h.guard slot).eval x with
      | error _ => simp [hG, Except.isOk, Except.toBool] at hGIsOk
      | ok u =>
        cases u
        rfl
    have hBaseStep : (h.base.model x slot c.acctOrEmpty).Outcome pda s c true result := by
      refine ⟨iff_of_true rfl hBaseEn, ?_⟩
      have h2 := step.2
      simp only [VerifiedCpiClockHandler.model, guardContract, ite_true] at h2 ⊢
      have hApp : ((Contract.require ((h.guard slot).eval x).isOk).seq
          (h.base.model x slot c.acctOrEmpty)).commit s c =
          (h.base.model x slot c.acctOrEmpty).commit s c := by
        funext k
        simp only [Contract.commit, Contract.apply]
        rfl
      exact h2.trans hApp
    exact verifiedCpiEffect_spl2022_preserves_solvency isDeposit h.base L vaultKey spl allowKyc
      hEff x slot hBaseStep hDist hVaultSide hVaultNe₁ hVaultNe₂ hVaultLive hSplOut live hSolv
      (fun a bVal fs₁ fs₂ hT hEv => hLocal a bVal fs₁ fs₂ hT hGOk hEv)

/-- Direct Token-2022 runtime-to-ledger solvency step using
    `Token2022Cpi.token2022_transferChecked_exact_delta`: bridges a zero-fee Token-2022
    `TransferChecked` CPI (165B or 170B `ImmutableOwner` ATA!) directly into `KeyedLedger`
    solvency preservation without requiring classic SPL v1! -/
theorem token2022_cpi_vault_solvency_step {κ α : Type} [DecidableEq κ]
    (L : KeyedLedger κ α) (fp : List κ) (db db' : κ → α)
    {mem mem' : UInt64 → UInt8} {inv : CpiInvocation}
    {src mint dst auth : CpiAccountInfo} (isDeposit : Bool)
    (h22 : isToken2022Inv mem inv)
    (hOp : mem inv.dataPtr = 12)
    (hInfos : inv.infos = [src, mint, dst, auth])
    (hDist : memEq32 mem src.keyPtr dst.keyPtr = false)
    (hFeeZero : Token2022Cpi.transferFee mem inv mint (memReadU64 mem (inv.dataPtr + 1)) = 0)
    (hOk : token2022CpiHandler mem inv = (0, mem'))
    (hFrame : ∀ k ∈ L.keys, k ∉ fp → L.contrib k (db' k) = L.contrib k (db k))
    (hSolv : L.total db ≤
      (if isDeposit then memReadU64 mem (dst.dataPtr + 64) else memReadU64 mem (src.dataPtr + 64)).toNat)
    (hDelta :
      let amt := (memReadU64 mem (inv.dataPtr + 1)).toNat
      if isDeposit then L.localSum fp db' ≤ L.localSum fp db + amt
      else L.localSum fp db' + amt ≤ L.localSum fp db) :
    L.total db' ≤
      (if isDeposit then memReadU64 mem' (dst.dataPtr + 64) else memReadU64 mem' (src.dataPtr + 64)).toNat := by
  obtain ⟨_, _, _, _, hSrcBal, hDstBal, _, _, _⟩ :=
    token2022_transferChecked_exact_delta h22 hOp hInfos hDist hFeeZero hOk
  refine L.solvency_step_of_local_delta hFrame hSolv ?_
  cases isDeposit
  · simp only [Bool.false_eq_true, ↓reduceIte] at hDelta ⊢
    omega
  · simp only [↓reduceIte] at hDelta ⊢
    omega

end CpiEffectLedger

/-! ### 5. Zero-Boilerplate Multi-Op Heterogeneous `DslLedgerReach` Solvency Lifter -/

/-- Heterogeneous single-step transition preserving `L.Solvent vaultKey` across all DSL handler
    families (`VerifiedHandlerN`, `BranchHandlerN`, `VerifiedCpiEffectHandler` incl. Token-2022,
    `VerifiedCpiClockHandler`, and external vault donations) — zero user `∀ hOpStep` boilerplate!

    ONE HANDLER PER TRANSACTION. For new promises use `Transactions`
    (`LeanSVM.Verify.Transaction`, `#185`). -/
inductive DslLedgerStep (L : LedgerSpec) (vaultKey : Pubkey) :
    (Pubkey → Option ChainAcct) → (Pubkey → Option ChainAcct) → Prop where
  | handlerN {k : Nat} {ι α β : Type} {len : UInt64}
      (h : VerifiedHandlerN k ι len α β) {c : Chain} {s : Scope}
      {pda : Pubkey → Pubkey → Prop} {ok : Bool} {result : Pubkey → Option ChainAcct}
      (x : Query.Inputs ι) (slot : UInt64)
      (step : (h.model x slot).Outcome pda s c ok result)
      (hVaultNe : ∀ i : Fin k, vaultKey ≠ x.key (h.targets i))
      (hVaultLive : ∀ r, c.accts vaultKey = some r → r.lamports ≠ 0)
      (live : ∀ q ∈ L.keys, (∀ i : Fin k, q ≠ x.key (h.targets i)) →
        ∀ r, c.accts q = some r → r.lamports ≠ 0)
      (hLocal : ok = true → (h.model x slot).Enabled pda s c.acctOrEmpty →
        L.localSum (handlerNFootprint h x) result ≤ L.localSum (handlerNFootprint h x) c.accts) :
      DslLedgerStep L vaultKey c.accts result
  | branchN {k : Nat} {ι α β₁ β₂ : Type} {len : UInt64}
      (h : BranchHandlerN k ι len α β₁ β₂) {c : Chain} {s : Scope}
      {pda : Pubkey → Pubkey → Prop} {ok : Bool} {result : Pubkey → Option ChainAcct}
      (x : Query.Inputs ι) (slot : UInt64)
      (step : (h.model x slot).Outcome pda s c ok result)
      (hVaultNe : ∀ i : Fin k, vaultKey ≠ x.key (h.targets i))
      (hVaultLive : ∀ r, c.accts vaultKey = some r → r.lamports ≠ 0)
      (live : ∀ q ∈ L.keys, (∀ i : Fin k, q ≠ x.key (h.targets i)) →
        ∀ r, c.accts q = some r → r.lamports ≠ 0)
      (hTrue : ∀ a b₁, ok = true → (h.model x slot).Enabled pda s c.acctOrEmpty →
        (guardedRead h.specs h.errAlias h.distinct h.read).eval x = .ok a →
        h.cond a slot = true → (h.computeTrue a slot).eval = .ok b₁ →
        L.localSum (branchNFootprint h x) result ≤ L.localSum (branchNFootprint h x) c.accts)
      (hFalse : ∀ a b₂, ok = true → (h.model x slot).Enabled pda s c.acctOrEmpty →
        (guardedRead h.specs h.errAlias h.distinct h.read).eval x = .ok a →
        h.cond a slot = false → (h.computeFalse a slot).eval = .ok b₂ →
        L.localSum (branchNFootprint h x) result ≤ L.localSum (branchNFootprint h x) c.accts) :
      DslLedgerStep L vaultKey c.accts result
  | cpiSpl2022 {ι α β : Type} {len : UInt64} (isDeposit : Bool)
      (h : VerifiedCpiEffectHandler ι len α β) (spl : SplTransferCall ι α β) (allowKyc : Bool)
      (hEff : h.effect = .splTransfer2022 spl allowKyc) {c : Chain} {s : Scope}
      {pda : Pubkey → Pubkey → Prop} {ok : Bool} {result : Pubkey → Option ChainAcct}
      (x : Query.Inputs ι) (slot : UInt64)
      (step : (h.model x slot c.acctOrEmpty).Outcome pda s c ok result)
      (hDist : (h.first, h.second) ∈ h.distinct ∨ (h.second, h.first) ∈ h.distinct)
      (hVaultSide : if isDeposit then vaultKey = x.key spl.dst else vaultKey = x.key spl.src)
      (hVaultNe₁ : vaultKey ≠ x.key h.first) (hVaultNe₂ : vaultKey ≠ x.key h.second)
      (hVaultLive : ∀ r, c.accts vaultKey = some r → r.lamports ≠ 0)
      (hSplOut : ∀ q ∈ L.keys, q ≠ x.key h.first → q ≠ x.key h.second →
        (q = x.key spl.src ∨ q = x.key spl.dst) → L.contrib q (result q) = L.contrib q (c.accts q))
      (live : ∀ q ∈ L.keys, q ≠ x.key h.first → q ≠ x.key h.second →
        q ≠ x.key spl.src → q ≠ x.key spl.dst → ∀ r, c.accts q = some r → r.lamports ≠ 0)
      (hLocal : ∀ a bVal fs₁ fs₂, ok = true → h.eval x slot = .ok (a, bVal, fs₁, fs₂) →
        let amt := (spl.amount a bVal).toNat
        if isDeposit then
          L.singleContrib (x.key h.first) result + L.singleContrib (x.key h.second) result ≤
            L.singleContrib (x.key h.first) c.accts +
              L.singleContrib (x.key h.second) c.accts + amt
        else
          L.singleContrib (x.key h.first) result +
              L.singleContrib (x.key h.second) result + amt ≤
            L.singleContrib (x.key h.first) c.accts +
              L.singleContrib (x.key h.second) c.accts) :
      DslLedgerStep L vaultKey c.accts result
  | cpiClockSpl2022 {ι α β : Type} {len : UInt64} (isDeposit : Bool)
      (h : VerifiedCpiClockHandler ι len α β) (spl : SplTransferCall ι α β) (allowKyc : Bool)
      (hEff : h.base.effect = .splTransfer2022 spl allowKyc) {c : Chain} {s : Scope}
      {pda : Pubkey → Pubkey → Prop} {ok : Bool} {result : Pubkey → Option ChainAcct}
      (x : Query.Inputs ι) (slot : UInt64)
      (step : (h.model x slot c.acctOrEmpty).Outcome pda s c ok result)
      (hDist : (h.base.first, h.base.second) ∈ h.base.distinct ∨
               (h.base.second, h.base.first) ∈ h.base.distinct)
      (hVaultSide : if isDeposit then vaultKey = x.key spl.dst else vaultKey = x.key spl.src)
      (hVaultNe₁ : vaultKey ≠ x.key h.base.first) (hVaultNe₂ : vaultKey ≠ x.key h.base.second)
      (hVaultLive : ∀ r, c.accts vaultKey = some r → r.lamports ≠ 0)
      (hSplOut : ∀ q ∈ L.keys, q ≠ x.key h.base.first → q ≠ x.key h.base.second →
        (q = x.key spl.src ∨ q = x.key spl.dst) → L.contrib q (result q) = L.contrib q (c.accts q))
      (live : ∀ q ∈ L.keys, q ≠ x.key h.base.first → q ≠ x.key h.base.second →
        q ≠ x.key spl.src → q ≠ x.key spl.dst → ∀ r, c.accts q = some r → r.lamports ≠ 0)
      (hLocal : ∀ a bVal fs₁ fs₂, ok = true →
        (h.guard slot).eval x = .ok () → h.base.eval x slot = .ok (a, bVal, fs₁, fs₂) →
        let amt := (spl.amount a bVal).toNat
        if isDeposit then
          L.singleContrib (x.key h.base.first) result +
              L.singleContrib (x.key h.base.second) result ≤
            L.singleContrib (x.key h.base.first) c.accts +
              L.singleContrib (x.key h.base.second) c.accts + amt
        else
          L.singleContrib (x.key h.base.first) result +
              L.singleContrib (x.key h.base.second) result + amt ≤
            L.singleContrib (x.key h.base.first) c.accts +
              L.singleContrib (x.key h.base.second) c.accts) :
      DslLedgerStep L vaultKey c.accts result
  | externalDonation {db db' : Pubkey → Option ChainAcct}
      (hLedger : ∀ k ∈ L.keys, L.contrib k (db' k) = L.contrib k (db k))
      (hVaultGe : vaultSplBalance db vaultKey ≤ vaultSplBalance db' vaultKey) :
      DslLedgerStep L vaultKey db db'

/-- Multi-step reflexive-transitive closure of heterogeneous `DslLedgerStep` transitions.

    ONE HANDLER PER TRANSACTION. For new promises use `Transactions`
    (`LeanSVM.Verify.Transaction`, `#185`). -/
inductive DslLedgerReach (L : LedgerSpec) (vaultKey : Pubkey) :
    (Pubkey → Option ChainAcct) → (Pubkey → Option ChainAcct) → Prop where
  | refl (db : Pubkey → Option ChainAcct) : DslLedgerReach L vaultKey db db
  | tail {db₀ db₁ db₂ : Pubkey → Option ChainAcct}
      (hReach : DslLedgerReach L vaultKey db₀ db₁)
      (hStep : DslLedgerStep L vaultKey db₁ db₂) :
      DslLedgerReach L vaultKey db₀ db₂

theorem dslLedgerStep_preserves_solvency {L : LedgerSpec} {vaultKey : Pubkey}
    {db db' : Pubkey → Option ChainAcct}
    (hStep : DslLedgerStep L vaultKey db db') (hSolv : L.Solvent vaultKey db) :
    L.Solvent vaultKey db' := by
  cases hStep with
  | handlerN h x slot step hVNe hVLive live hLoc =>
    exact verifiedHandlerN_preserves_solvency h L vaultKey x slot step hVNe hVLive live hSolv hLoc
  | branchN h x slot step hVNe hVLive live hT hF =>
    exact branchHandlerN_preserves_solvency h L vaultKey x slot step hVNe hVLive live hSolv hT hF
  | cpiSpl2022 isDep h spl allowKyc hEff x slot step hDist hSide hV1 hV2 hVL hOut live hLoc =>
    exact verifiedCpiEffect_spl2022_preserves_solvency isDep h L vaultKey spl allowKyc hEff
      x slot step hDist hSide hV1 hV2 hVL hOut live hSolv hLoc
  | cpiClockSpl2022 isDep h spl allowKyc hEff x slot step hDist hSide hV1 hV2 hVL hOut live hLoc =>
    exact verifiedCpiClock_spl2022_preserves_solvency isDep h L vaultKey spl allowKyc hEff
      x slot step hDist hSide hV1 hV2 hVL hOut live hSolv hLoc
  | externalDonation hLed hGe =>
    have hNil : ∀ xs : List Pubkey,
        sumKeys L.contrib (xs.filter (fun k => decide (k ∈ ([] : List Pubkey)))) db' =
        sumKeys L.contrib (xs.filter (fun k => decide (k ∈ ([] : List Pubkey)))) db := fun xs => by
      induction xs with
      | nil => rfl
      | cons _ _ ih =>
        rw [List.filter_cons_of_neg (by simp)]
        exact ih
    have hEq : L.total db' = L.total db :=
      L.delta_preserves_ledger (fp := []) (fun k hk _ => hLed k hk) (hNil L.keys)
    exact Nat.le_trans (hEq ▸ hSolv) hGe

/-- Multi-op solvency theorem across arbitrary interleaved `VerifiedHandlerN`, `BranchHandlerN`,
    Token-2022 `VerifiedCpiEffectHandler`, `VerifiedCpiClockHandler`, and external donations. -/
theorem dslLedgerReach_preserves_solvency {L : LedgerSpec} {vaultKey : Pubkey}
    {db₀ db₁ : Pubkey → Option ChainAcct}
    (hReach : DslLedgerReach L vaultKey db₀ db₁) (hSolv : L.Solvent vaultKey db₀) :
    L.Solvent vaultKey db₁ := by
  induction hReach with
  | refl => exact hSolv
  | tail _ hStep ih => exact dslLedgerStep_preserves_solvency hStep ih

end LeanSVM.Verify.DslLedgerExt
