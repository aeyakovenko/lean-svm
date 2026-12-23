import LeanSVM.Svm.Spec
import LeanSVM.Verify.VerifiedCpiHandler

/-!
# LeanSVM.Verify.DslLedger
Footprint-framed ledger VCs (`KeyedLedger`/`LedgerSpec`/`SvmLedgerSpec`), per-op VCs for
`VerifiedHandler`, `VerifiedHandler2`, `VerifiedCpiHandler2` (SPL vault), and `Svm.H`, plus
multi-op `Reach`/`ChainTrace` lifting with `OwnRule` non-interference and SPL donation monotonicity.
-/
set_option autoImplicit false
namespace LeanSVM.Verify.DslLedger
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler

/-! ### 1. Generic Footprint-Framed Account-Ledger Projection -/
def sumKeys {κ α : Type} (contrib : κ → α → Nat) : List κ → (κ → α) → Nat
  | [], _ => 0
  | k :: ks, db => contrib k (db k) + sumKeys contrib ks db

private theorem sumKeys_partition {κ α : Type} (f : κ → α → Nat) (p : κ → Bool)
    (ks : List κ) (db : κ → α) :
    sumKeys f ks db = sumKeys f (ks.filter p) db + sumKeys f (ks.filter (fun k => !p k)) db := by
  induction ks with
  | nil => rfl
  | cons k rest ih =>
    cases hp : p k with
    | true =>
      rw [List.filter_cons_of_pos hp, List.filter_cons_of_neg (by simp [hp])]
      simp only [sumKeys, ih]
      omega
    | false =>
      rw [List.filter_cons_of_neg (by simp [hp]), List.filter_cons_of_pos (by simp [hp])]
      simp only [sumKeys, ih]
      omega
private theorem sumKeys_congr {κ α : Type} {f : κ → α → Nat} {ks : List κ} {db db' : κ → α}
    (hEq : ∀ k ∈ ks, f k (db' k) = f k (db k)) : sumKeys f ks db' = sumKeys f ks db := by
  induction ks with
  | nil => rfl
  | cons k rest ih =>
    simp only [sumKeys]
    rw [hEq k (List.mem_cons_self ..), ih (fun x hx => hEq x (List.mem_cons_of_mem k hx))]
private theorem sumKeys_filter_singleton {κ α : Type} [DecidableEq κ] (f : κ → α → Nat)
    {ks : List κ} (hNd : ks.Nodup) (k : κ) (db : κ → α) :
    sumKeys f (ks.filter (fun x => decide (x ∈ [k]))) db = if k ∈ ks then f k (db k) else 0 := by
  induction ks with
  | nil => simp [sumKeys]
  | cons a rest ih =>
    obtain ⟨hNotMem, hRestNd⟩ := List.nodup_cons.mp hNd
    by_cases hka : a = k
    · subst hka
      rw [List.filter_cons_of_pos (p := fun x => decide (x ∈ [a])) (by simp)]
      simp only [sumKeys, ih hRestNd, hNotMem, ↓reduceIte, List.mem_cons_self, Nat.add_zero]
    · have hMem : (k ∈ a :: rest) ↔ (k ∈ rest) := by simp [List.mem_cons, Ne.symm hka]
      rw [List.filter_cons_of_neg (p := fun x => decide (x ∈ [k])) (by simp [hka]), ih hRestNd]
      simp only [hMem]
private theorem sumKeys_filter_pair {κ α : Type} [DecidableEq κ] (f : κ → α → Nat)
    {ks : List κ} (hNd : ks.Nodup) {k₁ k₂ : κ} (hNe : k₁ ≠ k₂) (db : κ → α) :
    sumKeys f (ks.filter (fun x => decide (x ∈ [k₁, k₂]))) db =
      (if k₁ ∈ ks then f k₁ (db k₁) else 0) + (if k₂ ∈ ks then f k₂ (db k₂) else 0) := by
  have h1 : (ks.filter (fun x => decide (x ∈ [k₁, k₂]))).filter (fun x => decide (x ∈ [k₁])) =
      ks.filter (fun x => decide (x ∈ [k₁])) := by
    rw [List.filter_filter]
    exact List.filter_congr fun x _ => by
      by_cases hx : x = k₁
      · exact hx ▸ by simp
      · simp [hx]
  have h2 : (ks.filter (fun x => decide (x ∈ [k₁, k₂]))).filter (fun x => !decide (x ∈ [k₁])) =
      ks.filter (fun x => decide (x ∈ [k₂])) := by
    rw [List.filter_filter]
    exact List.filter_congr fun x _ => by
      by_cases hx1 : x = k₁
      · simp [hx1, hNe]
      · by_cases hx2 : x = k₂
        · exact hx2 ▸ by simp [hx1]
        · simp [hx1, hx2]
  have hPart := sumKeys_partition f (fun x => decide (x ∈ [k₁])) (ks.filter (fun x => decide (x ∈ [k₁, k₂]))) db
  rw [hPart, h1, h2, sumKeys_filter_singleton f hNd k₁ db, sumKeys_filter_singleton f hNd k₂ db]

/-- Footprint-framed finite-domain ledger over any keyed state map `κ → α`. -/
structure KeyedLedger (κ α : Type) [DecidableEq κ] where
  keys    : List κ
  nodup   : keys.Nodup
  contrib : κ → α → Nat
namespace KeyedLedger
variable {κ α : Type} [DecidableEq κ] (L : KeyedLedger κ α)
def total (db : κ → α) : Nat := sumKeys L.contrib L.keys db
def localSum (fp : List κ) (db : κ → α) : Nat :=
  sumKeys L.contrib (L.keys.filter (fun k => decide (k ∈ fp))) db
def outsideSum (fp : List κ) (db : κ → α) : Nat :=
  sumKeys L.contrib (L.keys.filter (fun k => decide (k ∉ fp))) db
def singleContrib (k : κ) (db : κ → α) : Nat := if k ∈ L.keys then L.contrib k (db k) else 0

theorem total_eq_local_add_outside (fp : List κ) (db : κ → α) :
    L.total db = L.localSum fp db + L.outsideSum fp db := by
  have hBool : (fun k => !decide (k ∈ fp)) = (fun k => decide (k ∉ fp)) :=
    funext fun k => by simp
  unfold total localSum outsideSum
  rw [← hBool]
  exact sumKeys_partition L.contrib (fun k => decide (k ∈ fp)) L.keys db
theorem outside_footprint_eq {fp : List κ} {db db' : κ → α}
    (hFrame : ∀ k, k ∉ fp → db' k = db k) {k : κ} (hk : k ∉ fp) :
    L.contrib k (db' k) = L.contrib k (db k) := by rw [hFrame k hk]
theorem outsideSum_eq_of_frame {fp : List κ} {db db' : κ → α}
    (hFrame : ∀ k ∈ L.keys, k ∉ fp → L.contrib k (db' k) = L.contrib k (db k)) :
    L.outsideSum fp db' = L.outsideSum fp db :=
  sumKeys_congr fun k hk => by
    rw [List.mem_filter] at hk
    exact hFrame k hk.1 (of_decide_eq_true hk.2)
theorem total_add_local_eq {fp : List κ} {db db' : κ → α}
    (hFrame : ∀ k ∈ L.keys, k ∉ fp → L.contrib k (db' k) = L.contrib k (db k)) :
    L.total db' + L.localSum fp db = L.total db + L.localSum fp db' := by
  rw [L.total_eq_local_add_outside fp db', L.total_eq_local_add_outside fp db,
    L.outsideSum_eq_of_frame hFrame]
  omega
theorem delta_preserves_ledger {fp : List κ} {db db' : κ → α}
    (hFrame : ∀ k ∈ L.keys, k ∉ fp → L.contrib k (db' k) = L.contrib k (db k))
    (hLocal : L.localSum fp db' = L.localSum fp db) : L.total db' = L.total db := by
  have h := L.total_add_local_eq hFrame
  omega
theorem solvency_step_of_local_delta {fp : List κ} {db db' : κ → α} {B B' : Nat}
    (hFrame : ∀ k ∈ L.keys, k ∉ fp → L.contrib k (db' k) = L.contrib k (db k))
    (hSolv : L.total db ≤ B)
    (hDelta : L.localSum fp db' + B ≤ L.localSum fp db + B') : L.total db' ≤ B' := by
  have h := L.total_add_local_eq hFrame
  omega
theorem delta_preserves_le {fp : List κ} {db db' : κ → α}
    (hFrame : ∀ k ∈ L.keys, k ∉ fp → L.contrib k (db' k) = L.contrib k (db k))
    (hLocal : L.localSum fp db' ≤ L.localSum fp db) : L.total db' ≤ L.total db :=
  L.solvency_step_of_local_delta hFrame (Nat.le_refl _) (Nat.add_le_add_right hLocal _)
theorem localSum_singleton (k : κ) (db : κ → α) : L.localSum [k] db = L.singleContrib k db :=
  sumKeys_filter_singleton L.contrib L.nodup k db
theorem localSum_pair {k₁ k₂ : κ} (hNe : k₁ ≠ k₂) (db : κ → α) :
    L.localSum [k₁, k₂] db = L.singleContrib k₁ db + L.singleContrib k₂ db :=
  sumKeys_filter_pair L.contrib L.nodup hNe db
theorem solvency_step_of_single_delta {k : κ} {db db' : κ → α} {B B' : Nat}
    (hFrame : ∀ x ∈ L.keys, x ≠ k → L.contrib x (db' x) = L.contrib x (db x))
    (hSolv : L.total db ≤ B)
    (hDelta : L.singleContrib k db' + B ≤ L.singleContrib k db + B') : L.total db' ≤ B' :=
  L.solvency_step_of_local_delta (fp := [k])
    (fun x hx hNot => hFrame x hx (by simpa [List.mem_singleton] using hNot)) hSolv
    (by rwa [L.localSum_singleton k db', L.localSum_singleton k db])
theorem solvency_step_of_pair_delta {k₁ k₂ : κ} (hNe : k₁ ≠ k₂) {db db' : κ → α} {B B' : Nat}
    (hFrame : ∀ x ∈ L.keys, x ≠ k₁ → x ≠ k₂ → L.contrib x (db' x) = L.contrib x (db x))
    (hSolv : L.total db ≤ B)
    (hDelta : L.singleContrib k₁ db' + L.singleContrib k₂ db' + B ≤
      L.singleContrib k₁ db + L.singleContrib k₂ db + B') : L.total db' ≤ B' :=
  L.solvency_step_of_local_delta (fp := [k₁, k₂])
    (fun x hx hNot => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hNot
      exact hFrame x hx hNot.1 hNot.2) hSolv
    (by rwa [L.localSum_pair hNe db', L.localSum_pair hNe db])
end KeyedLedger
abbrev LedgerSpec := KeyedLedger Pubkey (Option ChainAcct)
abbrev SvmLedgerSpec := KeyedLedger LeanSVM.Svm.Key LeanSVM.Svm.Acct
def vaultSplBalance (accts : Pubkey → Option ChainAcct) (vaultKey : Pubkey) : Nat :=
  match accts vaultKey with | some a => a.splAmount.toNat | none => 0
def LedgerSpec.Solvent (L : LedgerSpec) (vaultKey : Pubkey) (accts : Pubkey → Option ChainAcct) : Prop :=
  L.total accts ≤ vaultSplBalance accts vaultKey
def SvmLedgerSpec.Solvent (L : SvmLedgerSpec) (backing : LeanSVM.Svm.Db → Nat) (db : LeanSVM.Svm.Db) : Prop :=
  L.total db ≤ backing db
/-! ### 2. Per-Op VC Generators for `VerifiedHandler`, `VerifiedHandler2`, and `Svm.H` -/
namespace VerifiedHandler
variable {ι α β : Type} {len : UInt64} (h : VerifiedHandler ι len α β)
variable {c : Chain} {s : Scope} {pda : Pubkey → Pubkey → Prop} {ok : Bool}
  {result : Pubkey → Option ChainAcct}
theorem preserves_ledger_of_local_vc (L : LedgerSpec) (x : Query.Inputs ι) (slot : UInt64)
    (step : (h.model x slot).Outcome pda s c ok result)
    (live : ∀ k ∈ L.keys, k ≠ x.key h.target → ∀ r, c.accts k = some r → r.lamports ≠ 0)
    (hLocal : ok = true → (h.model x slot).Enabled pda s c.acctOrEmpty →
      L.singleContrib (x.key h.target) result ≤ L.singleContrib (x.key h.target) c.accts) :
    L.total result ≤ L.total c.accts := by
  cases hOk : ok with
  | false => exact (show result = c.accts by simpa [hOk] using step.2) ▸ Nat.le_refl _
  | true =>
    have hLoc := hLocal hOk (step.1.mp hOk)
    exact L.solvency_step_of_single_delta (k := x.key h.target) (B := L.total c.accts) (B' := L.total c.accts)
      (fun k hk hNe => by rw [h.nonTarget_unchanged x slot step hNe (live k hk hNe)]) (Nat.le_refl _) (by omega)
theorem preserves_ledger_eq_of_local_vc (L : LedgerSpec) (x : Query.Inputs ι) (slot : UInt64)
    (step : (h.model x slot).Outcome pda s c ok result)
    (live : ∀ k ∈ L.keys, k ≠ x.key h.target → ∀ r, c.accts k = some r → r.lamports ≠ 0)
    (hLocal : ok = true → (h.model x slot).Enabled pda s c.acctOrEmpty →
      L.singleContrib (x.key h.target) result = L.singleContrib (x.key h.target) c.accts) :
    L.total result = L.total c.accts := by
  cases hOk : ok with
  | false => rw [show result = c.accts by simpa [hOk] using step.2]
  | true =>
    refine L.delta_preserves_ledger (fp := [x.key h.target]) (fun k hk hNot => by
      have hNe : k ≠ x.key h.target := by simpa [List.mem_singleton] using hNot
      rw [h.nonTarget_unchanged x slot step hNe (live k hk hNe)]) ?_
    rw [L.localSum_singleton, L.localSum_singleton]
    exact hLocal hOk (step.1.mp hOk)
theorem preserves_solvency_of_local_vc (L : LedgerSpec) (vaultKey : Pubkey) (x : Query.Inputs ι)
    (slot : UInt64) (step : (h.model x slot).Outcome pda s c ok result)
    (hVaultNe : vaultKey ≠ x.key h.target) (hVaultLive : ∀ r, c.accts vaultKey = some r → r.lamports ≠ 0)
    (live : ∀ k ∈ L.keys, k ≠ x.key h.target → ∀ r, c.accts k = some r → r.lamports ≠ 0)
    (hSolv : L.Solvent vaultKey c.accts)
    (hLocal : ok = true → (h.model x slot).Enabled pda s c.acctOrEmpty →
      L.singleContrib (x.key h.target) result ≤ L.singleContrib (x.key h.target) c.accts) :
    L.Solvent vaultKey result := by
  have hTot := preserves_ledger_of_local_vc h L x slot step live hLocal
  simpa [LedgerSpec.Solvent, vaultSplBalance, h.nonTarget_unchanged x slot step hVaultNe hVaultLive] using
    Nat.le_trans hTot hSolv
end VerifiedHandler
namespace VerifiedHandler2
variable {ι α β : Type} {len : UInt64} (h : VerifiedHandler2 ι len α β)
variable {c : Chain} {s : Scope} {pda : Pubkey → Pubkey → Prop} {ok : Bool}
  {result : Pubkey → Option ChainAcct}
theorem targets_ne_of_enabled (x : Query.Inputs ι) (slot : UInt64)
    (hDist : (h.first, h.second) ∈ h.distinct ∨ (h.second, h.first) ∈ h.distinct)
    (hEn : (h.model x slot).Enabled pda s c.acctOrEmpty) : x.key h.first ≠ x.key h.second := by
  unfold LeanSVM.Verify.VerifiedHandler.VerifiedHandler2.model Query.Update2.model at hEn
  cases hEv : h.toUpdate2.eval x slot with
  | error _ =>
    rw [hEv] at hEn
    exact Bool.noConfusion hEn
  | ok fs =>
    obtain ⟨_, a, hFull, _, _, _, _⟩ := (Query.Update2.eval_ok ..).mp hEv
    obtain ⟨_, hDistAll, _⟩ := (guardedRead_eval_ok_iff h.specs h.errAlias h.distinct h.read x a).mp hFull
    exact hDist.elim (fun hm => hDistAll _ hm) (fun hm => (hDistAll _ hm).symm)
theorem preserves_ledger_of_local_vc (L : LedgerSpec) (x : Query.Inputs ι) (slot : UInt64)
    (step : (h.model x slot).Outcome pda s c ok result)
    (hDist : (h.first, h.second) ∈ h.distinct ∨ (h.second, h.first) ∈ h.distinct)
    (live : ∀ k ∈ L.keys, k ≠ x.key h.first → k ≠ x.key h.second → ∀ r, c.accts k = some r → r.lamports ≠ 0)
    (hLocal : ok = true → (h.model x slot).Enabled pda s c.acctOrEmpty →
      L.singleContrib (x.key h.first) result + L.singleContrib (x.key h.second) result ≤
      L.singleContrib (x.key h.first) c.accts + L.singleContrib (x.key h.second) c.accts) :
    L.total result ≤ L.total c.accts := by
  cases hOk : ok with
  | false => exact (show result = c.accts by simpa [hOk] using step.2) ▸ Nat.le_refl _
  | true =>
    have hEn := step.1.mp hOk
    have hLoc := hLocal hOk hEn
    exact L.solvency_step_of_pair_delta (targets_ne_of_enabled h x slot hDist hEn)
      (B := L.total c.accts) (B' := L.total c.accts)
      (fun k hk h1 h2 => by rw [h.nonTarget_unchanged x slot step h1 h2 (live k hk h1 h2)])
      (Nat.le_refl _) (by omega)
theorem preserves_ledger_eq_of_local_vc (L : LedgerSpec) (x : Query.Inputs ι) (slot : UInt64)
    (step : (h.model x slot).Outcome pda s c ok result)
    (hDist : (h.first, h.second) ∈ h.distinct ∨ (h.second, h.first) ∈ h.distinct)
    (live : ∀ k ∈ L.keys, k ≠ x.key h.first → k ≠ x.key h.second → ∀ r, c.accts k = some r → r.lamports ≠ 0)
    (hLocal : ok = true → (h.model x slot).Enabled pda s c.acctOrEmpty →
      L.singleContrib (x.key h.first) result + L.singleContrib (x.key h.second) result =
      L.singleContrib (x.key h.first) c.accts + L.singleContrib (x.key h.second) c.accts) :
    L.total result = L.total c.accts := by
  cases hOk : ok with
  | false => rw [show result = c.accts by simpa [hOk] using step.2]
  | true =>
    have hEn := step.1.mp hOk
    have hNe := targets_ne_of_enabled h x slot hDist hEn
    refine L.delta_preserves_ledger (fp := [x.key h.first, x.key h.second]) ?_ ?_
    · intro k hk hNot
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hNot
      rw [h.nonTarget_unchanged x slot step hNot.1 hNot.2 (live k hk hNot.1 hNot.2)]
    · rw [L.localSum_pair hNe, L.localSum_pair hNe]
      exact hLocal hOk hEn
theorem preserves_solvency_of_local_vc (L : LedgerSpec) (vaultKey : Pubkey) (x : Query.Inputs ι)
    (slot : UInt64) (step : (h.model x slot).Outcome pda s c ok result)
    (hDist : (h.first, h.second) ∈ h.distinct ∨ (h.second, h.first) ∈ h.distinct)
    (hVaultNe₁ : vaultKey ≠ x.key h.first) (hVaultNe₂ : vaultKey ≠ x.key h.second)
    (hVaultLive : ∀ r, c.accts vaultKey = some r → r.lamports ≠ 0)
    (live : ∀ k ∈ L.keys, k ≠ x.key h.first → k ≠ x.key h.second → ∀ r, c.accts k = some r → r.lamports ≠ 0)
    (hSolv : L.Solvent vaultKey c.accts)
    (hLocal : ok = true → (h.model x slot).Enabled pda s c.acctOrEmpty →
      L.singleContrib (x.key h.first) result + L.singleContrib (x.key h.second) result ≤
      L.singleContrib (x.key h.first) c.accts + L.singleContrib (x.key h.second) c.accts) :
    L.Solvent vaultKey result := by
  have hTot := preserves_ledger_of_local_vc h L x slot step hDist live hLocal
  simpa [LedgerSpec.Solvent, vaultSplBalance,
    h.nonTarget_unchanged x slot step hVaultNe₁ hVaultNe₂ hVaultLive] using Nat.le_trans hTot hSolv
end VerifiedHandler2
def effKey (ix : LeanSVM.Svm.Ix) : LeanSVM.Svm.E → LeanSVM.Svm.Key
  | .put i _ _ _ | .lam i _ => ix.key i
def effsFootprint (ix : LeanSVM.Svm.Ix) (es : List LeanSVM.Svm.E) : List LeanSVM.Svm.Key :=
  es.map (effKey ix)
theorem applyE_outside_footprint (ix : LeanSVM.Svm.Ix) (db0 : LeanSVM.Svm.Db)
    (es : List LeanSVM.Svm.E) (db : LeanSVM.Svm.Db) {k : LeanSVM.Svm.Key}
    (hOut : k ∉ effsFootprint ix es) : LeanSVM.Svm.applyE ix db0 es db k = db k := by
  induction es generalizing db with
  | nil => rfl
  | cons e rest ih =>
    simp only [effsFootprint, List.map_cons, List.mem_cons, not_or] at hOut
    rw [LeanSVM.Svm.applyE, ih _ hOut.2]
    cases e with
    | put i _ _ _ | lam i _ =>
      simp only [LeanSVM.Svm.ap1]
      exact LeanSVM.Svm.upd_ne db (ix.key i) k _ hOut.1
theorem svmHandler_preserves_solvency_of_local_vc (L : SvmLedgerSpec)
    (backing : LeanSVM.Svm.Db → Nat) (Wd : LeanSVM.Svm.World) (h : LeanSVM.Svm.H)
    (hNoCpi : h.cpi = none) {ix : LeanSVM.Svm.Ix} {db post : LeanSVM.Svm.Db}
    (hRun : LeanSVM.Svm.run Wd h ix db = .ok post) (hSolv : L.Solvent backing db)
    (hDelta : (∀ ce ∈ h.checks, LeanSVM.Svm.evalC ix db ce.1 = true) →
      L.localSum (effsFootprint ix h.effs) post + backing db ≤
        L.localSum (effsFootprint ix h.effs) db + backing post) : L.Solvent backing post := by
  unfold LeanSVM.Svm.run at hRun
  cases hFail : LeanSVM.Svm.firstFail ix db h.checks with
  | some _ => exact False.elim (by simp [hFail] at hRun)
  | none =>
    rw [hFail, hNoCpi] at hRun
    cases hRun
    exact L.solvency_step_of_local_delta (fp := effsFootprint ix h.effs)
      (fun k _ hOut => by rw [applyE_outside_footprint ix db h.effs db hOut])
      hSolv (hDelta ((LeanSVM.Svm.firstFail_none_iff ix db h.checks).mp hFail))
/-! ### 3. Per-Op SPL-Vault Solvency VC for `VerifiedCpiHandler2` -/
namespace VerifiedCpiHandler2
variable {ι α β : Type} {len : UInt64} (h : VerifiedCpiHandler2 ι len α β)
variable {c : Chain} {s : Scope} {pda : Pubkey → Pubkey → Prop} {ok : Bool}
  {result : Pubkey → Option ChainAcct}
private theorem localModel_apply_ne (x : Query.Inputs ι) (slot : UInt64) (db : AccountDb) {k : Pubkey}
    (ne₁ : k ≠ x.key h.first) (ne₂ : k ≠ x.key h.second) : (h.localModel x slot).apply db k = db k := by
  unfold VerifiedCpiHandler.VerifiedCpiHandler2.localModel Query.CpiUpdate2.localModel
  cases h.toCpiUpdate2.eval x slot with
  | error => rfl
  | ok r =>
    simp only [Query.CpiUpdate2.localContract, Contract.apply, VerifiedCpiHandler.VerifiedCpiHandler2.toCpiUpdate2]
    rw [Query.Update2.words_other (x.key h.second) k r.2.2.2 _ ne₂,
      Query.Update2.words_other (x.key h.first) k r.2.2.1 _ ne₁]
private theorem targets_ne_of_localEnabled (x : Query.Inputs ι) (slot : UInt64)
    (hDist : (h.first, h.second) ∈ h.distinct ∨ (h.second, h.first) ∈ h.distinct)
    (hEn : (h.localModel x slot).Enabled pda s c.acctOrEmpty) : x.key h.first ≠ x.key h.second := by
  unfold VerifiedCpiHandler.VerifiedCpiHandler2.localModel Query.CpiUpdate2.localModel at hEn
  cases hEv : h.toCpiUpdate2.eval x slot with
  | error _ =>
    rw [hEv] at hEn
    exact Bool.noConfusion hEn
  | ok r =>
    obtain ⟨_, hFull, _, _, _⟩ := (Query.CpiUpdate2.eval_ok ..).mp hEv
    obtain ⟨_, hDistAll, _⟩ := (guardedRead_eval_ok_iff h.specs h.errAlias h.distinct h.read x r.1).mp hFull
    exact hDist.elim (fun hm => hDistAll _ hm) (fun hm => (hDistAll _ hm).symm)
theorem splModel_nonTarget_unchanged (spl : SplTransferCall ι α β) (x : Query.Inputs ι) (slot : UInt64)
    (step : (h.splModel spl x slot c.acctOrEmpty).Outcome pda s c ok result) {k : Pubkey}
    (ne₁ : k ≠ x.key h.first) (ne₂ : k ≠ x.key h.second) (neS : k ≠ x.key spl.src) (neD : k ≠ x.key spl.dst)
    (live : ∀ r, c.accts k = some r → r.lamports ≠ 0) : result k = c.accts k := by
  refine outcome_unchanged_of_apply_eq step ?_ live
  unfold VerifiedCpiHandler.VerifiedCpiHandler2.splModel VerifiedCpiHandler.VerifiedCpiHandler2.cpiModel
    VerifiedCpiHandler.VerifiedCpiHandler2.splBody VerifiedCpiHandler.ofExcept
  simp only [Contract.apply]
  cases h.eval x slot with
  | error _ => exact localModel_apply_ne h x slot c.acctOrEmpty ne₁ ne₂
  | ok r =>
    simp only [SplTransferCall.contract, guardContract, Contract.apply]
    rw [Contract.splTransfer_apply_other neS neD, localModel_apply_ne h x slot c.acctOrEmpty ne₁ ne₂]
/-- **2-Target + SPL CPI Solvency VC**: combines `splAfter` vault balance changes with a
    2-account local delta check on `(first, second)` to discharge `L.Solvent vaultKey`. -/
theorem preserves_solvency_of_local_vc (L : LedgerSpec) (vaultKey : Pubkey)
    (spl : SplTransferCall ι α β) (x : Query.Inputs ι) (slot : UInt64)
    (step : (h.splModel spl x slot c.acctOrEmpty).Outcome pda s c ok result)
    (hDist : (h.first, h.second) ∈ h.distinct ∨ (h.second, h.first) ∈ h.distinct)
    (hSplOut : ∀ k ∈ L.keys, k ≠ x.key h.first → k ≠ x.key h.second →
      (k = x.key spl.src ∨ k = x.key spl.dst) → L.contrib k (result k) = L.contrib k (c.accts k))
    (live : ∀ k ∈ L.keys, k ≠ x.key h.first → k ≠ x.key h.second →
      k ≠ x.key spl.src → k ≠ x.key spl.dst → ∀ r, c.accts k = some r → r.lamports ≠ 0)
    (hSolv : L.Solvent vaultKey c.accts)
    (hLocal : ok = true → (h.splModel spl x slot c.acctOrEmpty).Enabled pda s c.acctOrEmpty →
      L.singleContrib (x.key h.first) result + L.singleContrib (x.key h.second) result +
        vaultSplBalance c.accts vaultKey ≤
      L.singleContrib (x.key h.first) c.accts + L.singleContrib (x.key h.second) c.accts +
        vaultSplBalance result vaultKey) : L.Solvent vaultKey result := by
  cases hOk : ok with
  | false => exact (show result = c.accts by simpa [hOk] using step.2) ▸ hSolv
  | true =>
    have hEn := step.1.mp hOk
    refine L.solvency_step_of_pair_delta (targets_ne_of_localEnabled h x slot hDist hEn.1) ?_
      hSolv (hLocal hOk hEn)
    intro k hk h1 h2
    by_cases hS : k = x.key spl.src
    · exact hSplOut k hk h1 h2 (Or.inl hS)
    · by_cases hD : k = x.key spl.dst
      · exact hSplOut k hk h1 h2 (Or.inr hD)
      · rw [splModel_nonTarget_unchanged h spl x slot step h1 h2 hS hD (live k hk h1 h2 hS hD)]
private theorem splModel_vault_delta (spl : SplTransferCall ι α β) (x : Query.Inputs ι)
    (slot : UInt64) (step : (h.splModel spl x slot c.acctOrEmpty).Outcome pda s c true result)
    {vaultKey : Pubkey} (hNe₁ : vaultKey ≠ x.key h.first) (hNe₂ : vaultKey ≠ x.key h.second)
    (hVaultLive : ∀ r, c.accts vaultKey = some r → r.lamports ≠ 0)
    (hSide : vaultKey = x.key spl.src ∨ vaultKey = x.key spl.dst) :
    match h.eval x slot with
    | .error _ => False
    | .ok r =>
      (vaultKey = x.key spl.dst →
        vaultSplBalance result vaultKey = vaultSplBalance c.accts vaultKey + (spl.amount r.1 r.2.1).toNat) ∧
      (vaultKey = x.key spl.src →
        vaultSplBalance result vaultKey + (spl.amount r.1 r.2.1).toNat = vaultSplBalance c.accts vaultKey) := by
  obtain ⟨_, hGrants, hEnBody⟩ := step.1.mp rfl
  unfold VerifiedCpiHandler.VerifiedCpiHandler2.splBody VerifiedCpiHandler.ofExcept at hEnBody
  cases hEv : h.eval x slot with
  | error _ =>
    rw [hEv] at hEnBody
    exact Bool.noConfusion hEnBody
  | ok r =>
    rw [hEv] at hEnBody
    simp only
    let db1 := (h.localModel x slot).apply c.acctOrEmpty
    obtain ⟨hNeSD, hLe, hNw, hWrS, _, hFitS, hWrD, _, hFitD⟩ :=
      (Contract.splTransfer_enabled (x.key spl.src) (x.key spl.dst) (spl.amount r.1 r.2.1)).mp hEnBody.2
    have hDb1V : db1 vaultKey = c.acctOrEmpty vaultKey :=
      localModel_apply_ne h x slot c.acctOrEmpty hNe₁ hNe₂
    have hFitV : 72 ≤ (c.acctOrEmpty vaultKey).data.size :=
      hDb1V ▸ hSide.elim (fun e => e ▸ hFitS) (fun e => e ▸ hFitD)
    have hWrV : metaIsWritable s.metas vaultKey = true :=
      hSide.elim (fun e => e ▸ hGrants.1 _ hWrS) (fun e => e ▸ hGrants.1 _ hWrD)
    cases hcV : c.accts vaultKey with
    | none => simp [Chain.acctOrEmpty, hcV] at hFitV
    | some v =>
      have hAppEq : (h.splModel spl x slot c.acctOrEmpty).apply c.acctOrEmpty vaultKey =
          (Contract.splTransfer db1 (x.key spl.src) (x.key spl.dst) (spl.amount r.1 r.2.1)).apply db1 vaultKey := by
        unfold VerifiedCpiHandler.VerifiedCpiHandler2.splModel VerifiedCpiHandler.VerifiedCpiHandler2.cpiModel
          VerifiedCpiHandler.VerifiedCpiHandler2.splBody VerifiedCpiHandler.ofExcept
        simp only [Contract.apply, hEv, SplTransferCall.contract]
        rfl
      have hLam : ((h.splModel spl x slot c.acctOrEmpty).apply c.acctOrEmpty vaultKey).lamports = v.lamports := by
        rw [hAppEq, HandlerCpiWriteback.splTransfer_lamports, hDb1V]
        simp [Chain.acctOrEmpty, hcV]
      have hResV : result vaultKey =
          some ((Contract.splTransfer db1 (x.key spl.src) (x.key spl.dst)
            (spl.amount r.1 r.2.1)).apply db1 vaultKey) := by
        have hStepEq := step.2
        simp only [ite_true] at hStepEq
        simp only [hStepEq, Contract.commit, hWrV, ↓reduceIte, hLam]
        rw [hAppEq, ite_eq_right (fun hz => hVaultLive v hcV (beq_iff_eq.mp hz))]
      have hVBal : ((h.localModel x slot).apply c.acctOrEmpty vaultKey).splAmount = v.splAmount := by
        rw [localModel_apply_ne h x slot c.acctOrEmpty hNe₁ hNe₂]
        simp [Chain.acctOrEmpty, hcV]
      obtain ⟨hAmtS, hAmtD⟩ :=
        Contract.splTransfer_amounts (db := db1) (amount := spl.amount r.1 r.2.1) hNeSD hFitS hFitD
      refine ⟨fun hDst => ?_, fun hSrc => ?_⟩
      · have hNwV : v.splAmount.toNat + (spl.amount r.1 r.2.1).toNat < 2 ^ 64 := by
          rw [← hDst] at hNw
          exact hVBal ▸ hNw
        simp only [vaultSplBalance, hResV, hcV]
        rw [hDst, hAmtD, ← hDst, hVBal]
        exact u64_add_toNat_noWrap hNwV
      · have hLeV : spl.amount r.1 r.2.1 ≤ v.splAmount := by
          rw [← hSrc] at hLe
          exact hVBal ▸ hLe
        simp only [vaultSplBalance, hResV, hcV]
        rw [hSrc, hAmtS, ← hSrc, hVBal, UInt64.toNat_sub_of_le _ _ hLeV]
        exact Nat.sub_add_cancel (UInt64.le_iff_toNat_le.mp hLeV)
/-- A transfer outcome suffices for the ledger argument. A guarded token model
    can reuse it by proving the same successful outcome, including the committed accounts. -/
theorem preserves_solvency_of_spl_model (isDeposit : Bool) (L : LedgerSpec) (vaultKey : Pubkey)
    (spl : SplTransferCall ι α β) (x : Query.Inputs ι) (slot : UInt64)
    (step : (h.splModel spl x slot c.acctOrEmpty).Outcome pda s c ok result)
    (hDist : (h.first, h.second) ∈ h.distinct ∨ (h.second, h.first) ∈ h.distinct)
    (hVaultKey : vaultKey = if isDeposit then x.key spl.dst else x.key spl.src)
    (hVaultNe₁ : vaultKey ≠ x.key h.first) (hVaultNe₂ : vaultKey ≠ x.key h.second)
    (hVaultLive : ∀ r, c.accts vaultKey = some r → r.lamports ≠ 0)
    (hSplOut : ∀ k ∈ L.keys, k ≠ x.key h.first → k ≠ x.key h.second →
      (k = x.key spl.src ∨ k = x.key spl.dst) → L.contrib k (result k) = L.contrib k (c.accts k))
    (live : ∀ k ∈ L.keys, k ≠ x.key h.first → k ≠ x.key h.second →
      k ≠ x.key spl.src → k ≠ x.key spl.dst → ∀ r, c.accts k = some r → r.lamports ≠ 0)
    (hSolv : L.Solvent vaultKey c.accts)
    (hLocal : ∀ a b fs₁ fs₂, ok = true → h.eval x slot = .ok (a, b, fs₁, fs₂) →
      if isDeposit then
        L.singleContrib (x.key h.first) result + L.singleContrib (x.key h.second) result ≤
          L.singleContrib (x.key h.first) c.accts + L.singleContrib (x.key h.second) c.accts + (spl.amount a b).toNat
      else
        L.singleContrib (x.key h.first) result + L.singleContrib (x.key h.second) result + (spl.amount a b).toNat ≤
          L.singleContrib (x.key h.first) c.accts + L.singleContrib (x.key h.second) c.accts) :
    L.Solvent vaultKey result := by
  refine preserves_solvency_of_local_vc h L vaultKey spl x slot step hDist hSplOut live hSolv fun hOk _ => ?_
  subst hOk
  have hSide : vaultKey = x.key spl.src ∨ vaultKey = x.key spl.dst := by
    cases isDeposit with
    | true => exact Or.inr (by simpa using hVaultKey)
    | false => exact Or.inl (by simpa using hVaultKey)
  have hDel := splModel_vault_delta h spl x slot step hVaultNe₁ hVaultNe₂ hVaultLive hSide
  cases hEv : h.eval x slot with
  | error _ => simp [hEv] at hDel
  | ok r =>
    rw [hEv] at hDel
    have hLoc := hLocal r.1 r.2.1 r.2.2.1 r.2.2.2 rfl hEv
    cases isDeposit with
    | true =>
      have hV := hDel.1 (by simpa using hVaultKey)
      simp only [↓reduceIte] at hLoc
      omega
    | false =>
      have hV := hDel.2 (by simpa using hVaultKey)
      simp only [Bool.false_eq_true, ↓reduceIte] at hLoc
      omega

/-- **SPL Deposit/Withdraw Solvency VC**: bound to `h.after = splAfter spl`, injects
    `vault' = vault + amt` (`isDeposit = true`) or `vault' + amt = vault` (`isDeposit = false`). -/
theorem preserves_solvency_of_spl_vc (isDeposit : Bool) (L : LedgerSpec) (vaultKey : Pubkey)
    (spl : SplTransferCall ι α β) (_hAfter : h.after = splAfter spl) (x : Query.Inputs ι) (slot : UInt64)
    (step : (h.splModel spl x slot c.acctOrEmpty).Outcome pda s c ok result)
    (hDist : (h.first, h.second) ∈ h.distinct ∨ (h.second, h.first) ∈ h.distinct)
    (hVaultKey : vaultKey = if isDeposit then x.key spl.dst else x.key spl.src)
    (hVaultNe₁ : vaultKey ≠ x.key h.first) (hVaultNe₂ : vaultKey ≠ x.key h.second)
    (hVaultLive : ∀ r, c.accts vaultKey = some r → r.lamports ≠ 0)
    (hSplOut : ∀ k ∈ L.keys, k ≠ x.key h.first → k ≠ x.key h.second →
      (k = x.key spl.src ∨ k = x.key spl.dst) → L.contrib k (result k) = L.contrib k (c.accts k))
    (live : ∀ k ∈ L.keys, k ≠ x.key h.first → k ≠ x.key h.second →
      k ≠ x.key spl.src → k ≠ x.key spl.dst → ∀ r, c.accts k = some r → r.lamports ≠ 0)
    (hSolv : L.Solvent vaultKey c.accts)
    (hLocal : ∀ a b fs₁ fs₂, ok = true → h.eval x slot = .ok (a, b, fs₁, fs₂) →
      if isDeposit then
        L.singleContrib (x.key h.first) result + L.singleContrib (x.key h.second) result ≤
          L.singleContrib (x.key h.first) c.accts + L.singleContrib (x.key h.second) c.accts + (spl.amount a b).toNat
      else
        L.singleContrib (x.key h.first) result + L.singleContrib (x.key h.second) result + (spl.amount a b).toNat ≤
          L.singleContrib (x.key h.first) c.accts + L.singleContrib (x.key h.second) c.accts) :
    L.Solvent vaultKey result := by
  exact preserves_solvency_of_spl_model h isDeposit L vaultKey spl x slot step hDist hVaultKey
    hVaultNe₁ hVaultNe₂ hVaultLive hSplOut live hSolv hLocal

/-- **Validated Entrypoint SPL Solvency VC**: lifts `h.splModel.Validates` (e.g. from `cpi_compose_spl`
    with `h.after = splAfter spl`) directly to `executeChainTxn` via `Contract.refines`. -/
theorem preserves_solvency_of_spl_validates (isDeposit : Bool) (L : LedgerSpec) (vaultKey : Pubkey)
    (spl : SplTransferCall ι α β) (hAfter : h.after = splAfter spl) (x : Query.Inputs ι) (slot : UInt64)
    {prog : Ptr → SolanaM Unit} {ix : ByteArray}
    (hVal : (h.splModel spl x slot c.acctOrEmpty).Validates pda s c
      (prog ACC_MEM_LO (serializeTx c s.metas s.signers ix s.program)))
    (hDist : (h.first, h.second) ∈ h.distinct ∨ (h.second, h.first) ∈ h.distinct)
    (hVaultKey : vaultKey = if isDeposit then x.key spl.dst else x.key spl.src)
    (hVaultNe₁ : vaultKey ≠ x.key h.first) (hVaultNe₂ : vaultKey ≠ x.key h.second)
    (hVaultLive : ∀ r, c.accts vaultKey = some r → r.lamports ≠ 0)
    (hSplOut : ∀ k ∈ L.keys, k ≠ x.key h.first → k ≠ x.key h.second →
      (k = x.key spl.src ∨ k = x.key spl.dst) →
      L.contrib k ((executeChainTxn c s.program prog s.metas s.signers ix).accts k) = L.contrib k (c.accts k))
    (live : ∀ k ∈ L.keys, k ≠ x.key h.first → k ≠ x.key h.second →
      k ≠ x.key spl.src → k ≠ x.key spl.dst → ∀ r, c.accts k = some r → r.lamports ≠ 0)
    (hSolv : L.Solvent vaultKey c.accts)
    (hLocal : ∀ a b fs₁ fs₂,
      Contract.succeeded (prog ACC_MEM_LO (serializeTx c s.metas s.signers ix s.program)) = true →
      h.eval x slot = .ok (a, b, fs₁, fs₂) →
      let post := (executeChainTxn c s.program prog s.metas s.signers ix).accts
      if isDeposit then
        L.singleContrib (x.key h.first) post + L.singleContrib (x.key h.second) post ≤
          L.singleContrib (x.key h.first) c.accts + L.singleContrib (x.key h.second) c.accts + (spl.amount a b).toNat
      else
        L.singleContrib (x.key h.first) post + L.singleContrib (x.key h.second) post + (spl.amount a b).toNat ≤
          L.singleContrib (x.key h.first) c.accts + L.singleContrib (x.key h.second) c.accts) :
    L.Solvent vaultKey (executeChainTxn c s.program prog s.metas s.signers ix).accts :=
  preserves_solvency_of_spl_vc h isDeposit L vaultKey spl hAfter x slot (Contract.refines hVal)
    hDist hVaultKey hVaultNe₁ hVaultNe₂ hVaultLive hSplOut live hSolv hLocal
end VerifiedCpiHandler2
/-! ### 4. Multi-Op Trace & `Reach` / `ChainTrace` Lifting (`MultiOpLedger`) -/
namespace MultiOpLedger
def SvmContribProtected (pid : LeanSVM.Svm.Key) (L : SvmLedgerSpec) : Prop :=
  (∀ k ∈ L.keys, ∀ a₁ a₂ : LeanSVM.Svm.Acct,
    a₁.owner = a₂.owner → a₁.data = a₂.data → L.contrib k a₁ = L.contrib k a₂) ∧
  (∀ k ∈ L.keys, ∀ a : LeanSVM.Svm.Acct, a.owner ≠ pid → L.contrib k a = 0) ∧
  (∀ k ∈ L.keys, ∀ a : LeanSVM.Svm.Acct, (∀ j, LeanSVM.Svm.bt a.data j = 0) → L.contrib k a = 0)
theorem svm_foreign_preserves_total {pid q : LeanSVM.Svm.Key} {L : SvmLedgerSpec}
    {db post : LeanSVM.Svm.Db} (hProt : SvmContribProtected pid L) (hNe : q ≠ pid)
    (hOwn : LeanSVM.Svm.OwnRule q db post) : L.total post = L.total db := by
  refine sumKeys_congr fun k hk => ?_
  obtain ⟨hStay, hZero⟩ := hOwn k
  by_cases hOwner : (db k).owner = pid
  · have ⟨ho, hd⟩ := hStay (hOwner.symm ▸ hNe.symm)
    exact hProt.1 k hk (post k) (db k) ho hd
  · rw [hProt.2.1 k hk (db k) hOwner]
    by_cases hChg : (post k).owner = (db k).owner
    · exact hProt.2.1 k hk (post k) (hChg.symm ▸ hOwner)
    · exact hProt.2.2 k hk (post k) (hZero hChg)
structure SvmOpVc (pid : LeanSVM.Svm.Key)
    (prg : LeanSVM.Svm.Ix → LeanSVM.Svm.Db → Except Nat LeanSVM.Svm.Db)
    (L : SvmLedgerSpec) (backing : LeanSVM.Svm.Db → Nat) where
  footprint : LeanSVM.Svm.Ix → List LeanSVM.Svm.Key
  framed    : ∀ ix db post, ix.prog = pid → prg ix db = .ok post →
    ∀ k ∈ L.keys, k ∉ footprint ix → L.contrib k (post k) = L.contrib k (db k)
  localVc   : ∀ ix db post, ix.prog = pid → prg ix db = .ok post → L.Solvent backing db →
    L.localSum (footprint ix) post + backing db ≤ L.localSum (footprint ix) db + backing post
/-- Lift routed per-op local VCs + `Svm.OwnRule` non-interference + unsolicited backing
    monotonicity directly to arbitrary multi-tx `LeanSVM.Svm.Reach` traces. -/
theorem reach_preserves_solvency {ι : Type} [DecidableEq ι] {Wd : LeanSVM.Svm.World}
    {pid : LeanSVM.Svm.Key} {prg : LeanSVM.Svm.Ix → LeanSVM.Svm.Db → Except Nat LeanSVM.Svm.Db}
    {L : SvmLedgerSpec} {backing : LeanSVM.Svm.Db → Nat} (route : LeanSVM.Svm.Ix → ι)
    (ops : (i : ι) → SvmOpVc pid (fun ix db => if route ix = i then prg ix db else .error 0) L backing)
    (hProt : SvmContribProtected pid L)
    (hExtBacking : ∀ q ix db post, q ≠ pid → (Wd q).1 ix db = .ok post → backing db ≤ backing post)
    {db0 dbN : LeanSVM.Svm.Db} (hR : LeanSVM.Svm.Reach Wd pid prg db0 dbN)
    (hInit : L.Solvent backing db0) : L.Solvent backing dbN := by
  refine LeanSVM.Svm.Reach.preserves_inv ?_ ?_ hR hInit
  · intro ix db post hProg hOk hSolv
    let op := ops (route ix)
    have hOk' : (if route ix = route ix then prg ix db else .error 0) = .ok post := by simp [hOk]
    exact L.solvency_step_of_local_delta (op.framed ix db post hProg hOk') hSolv
      (op.localVc ix db post hProg hOk' hSolv)
  · intro q ix db post hNe hOk hSolv
    have hEq := svm_foreign_preserves_total hProt hNe ((Wd q).2 ix db post hOk)
    have hBack := hExtBacking q ix db post hNe hOk
    unfold SvmLedgerSpec.Solvent at *
    omega
/-- Existential-free PDA-guarded SPL Token v1 vault invariant pinning exact `vaultMint` and
    off-curve `progId` PDA authority `vaultPdaAuth` (compatible with `externalTx_pda_vault_non_debit`). -/
def VaultPdaGuarded (isOffCurve : IsOffCurvePda) (isProgPda : Pubkey → Prop)
    (vaultKey vaultMint vaultPdaAuth : Pubkey) (c : Chain) : Prop :=
  match c.accts vaultKey with
  | none => False
  | some a =>
    a.isInitSplTokenV1 ∧ a.splMint = vaultMint ∧ a.splOwner = vaultPdaAuth ∧
      isOffCurve vaultPdaAuth ∧ isProgPda vaultPdaAuth ∧
      a.splDelegateOpt = 0 ∧ a.splCloseAuthOpt = 0
def AllProgOwned (progId : Pubkey) (L : LedgerSpec) (c : Chain) : Prop :=
  ∀ k ∈ L.keys, match c.accts k with | none => False | some a => a.owner = progId
def ChainLedgerInv (progId : Pubkey) (L : LedgerSpec) (vaultKey vaultMint vaultPdaAuth : Pubkey)
    (isOffCurve : IsOffCurvePda) (isProgPda : Pubkey → Prop) (c : Chain) : Prop :=
  L.Solvent vaultKey c.accts ∧ AllProgOwned progId L c ∧
    VaultPdaGuarded isOffCurve isProgPda vaultKey vaultMint vaultPdaAuth c
/-- Lift routed per-op footprint VCs directly to `ChainTrace`: discharges slot ticks, Agave
    foreign ownership, lamport credits, and unsolicited SPL vault donations via
    `externalTx_pda_vault_non_debit`. -/
theorem chainTrace_preserves_solvency {ι : Type} {progId : Pubkey} {entrypoint : Ptr → SolanaM Unit}
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners : Pubkey → Prop}
    {L : LedgerSpec} {vaultKey vaultMint vaultPdaAuth : Pubkey}
    (route : ByteArray → ι) (footprint : ι → List TxAccMeta → List Pubkey)
    (hLamIndep : ∀ k ∈ L.keys, ∀ a : ChainAcct, ∀ lam : UInt64,
      L.contrib k (some { a with lamports := lam }) = L.contrib k (some a))
    (hOpStep : ∀ i c metas signers ix sPost, route ix = i →
      ChainLedgerInv progId L vaultKey vaultMint vaultPdaAuth isOffCurve isProgPda c →
      (∀ k ∈ signers, allowedSigners k ∧ ¬ isOffCurve k) →
      entrypoint ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () sPost →
      let c' := commitTx c metas signers sPost
      (∀ k ∈ L.keys, k ∉ footprint i metas → L.contrib k (c'.accts k) = L.contrib k (c.accts k)) ∧
      (L.localSum (footprint i metas) c'.accts + vaultSplBalance c.accts vaultKey ≤
        L.localSum (footprint i metas) c.accts + vaultSplBalance c'.accts vaultKey) ∧
      AllProgOwned progId L c' ∧
      VaultPdaGuarded isOffCurve isProgPda vaultKey vaultMint vaultPdaAuth c')
    {c0 cN : Chain}
    (hTr : ChainTrace progId entrypoint isOffCurve isProgPda allowedSigners c0 cN)
    (hInit : ChainLedgerInv progId L vaultKey vaultMint vaultPdaAuth isOffCurve isProgPda c0) :
    ChainLedgerInv progId L vaultKey vaultMint vaultPdaAuth isOffCurve isProgPda cN := by
  refine chainTrace_preserves ?_ ?_ ?_ hTr hInit
  · intro c metas signers ix sPost hInv hSign hOk
    obtain ⟨hFr, hLoc, hOwn', hV'⟩ := hOpStep (route ix) c metas signers ix sPost rfl hInv hSign hOk
    exact ⟨L.solvency_step_of_local_delta hFr hInv.1 hLoc, hOwn', hV'⟩
  · intro c c' hInv _ hAccts
    simpa [ChainLedgerInv, LedgerSpec.Solvent, AllProgOwned, VaultPdaGuarded, vaultSplBalance, hAccts] using hInv
  · intro c c' hInv hOwn _ hSpl _
    have hKeyStep : ∀ k ∈ L.keys, L.contrib k (c'.accts k) = L.contrib k (c.accts k) ∧
        match c'.accts k with | none => False | some a => a.owner = progId := fun k hk => by
      have hOw := hInv.2.1 k hk
      cases hc : c.accts k with
      | none => simp [hc] at hOw
      | some a =>
        have ha : a.owner = progId := by simpa [hc] using hOw
        obtain ⟨lam', _, hEq'⟩ := hOwn k a hc ha
        rw [hEq']
        exact ⟨hLamIndep k hk a lam', ha⟩
    have hV := hInv.2.2
    unfold VaultPdaGuarded at hV
    cases hcv : c.accts vaultKey with
    | none => simp [hcv] at hV
    | some v =>
      rw [hcv] at hV
      obtain ⟨hInitV, hMintV, hOwnV, hOffV, hPdaV, hDelV, hClsV⟩ := hV
      obtain ⟨v', hcv', hInit', hMint', hOwn', hDel', hCls', hBal⟩ :=
        externalTx_pda_vault_non_debit hSpl hcv hInitV (hOwnV.symm ▸ hOffV)
          (hOwnV.symm ▸ hPdaV) hDelV hClsV
      refine ⟨?_, fun k hk => (hKeyStep k hk).2, by
        simpa [VaultPdaGuarded, hcv'] using
          ⟨hInit', hMint'.trans hMintV, hOwn'.trans hOwnV, hOffV, hPdaV, hDel', hCls'⟩⟩
      have hSolv : L.total c.accts ≤ v.splAmount.toNat := by
        simpa [LedgerSpec.Solvent, vaultSplBalance, hcv] using hInv.1
      simpa [LedgerSpec.Solvent, KeyedLedger.total, vaultSplBalance, hcv',
        sumKeys_congr fun k hk => (hKeyStep k hk).1] using Nat.le_trans hSolv hBal
end MultiOpLedger
end LeanSVM.Verify.DslLedger
