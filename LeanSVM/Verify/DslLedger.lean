import LeanSVM.Svm.Spec
import LeanSVM.Verify.VerifiedCpiHandler

/-!
# LeanSVM.Verify.DslLedger

Generic trace and ledger verification-condition (VC) combinators over declared DSL effects:
1. Footprint-framed finite-domain account-ledger projections (`KeyedLedger`, `LedgerSpec`,
   `SvmLedgerSpec`), reducing global invariant and solvency preservation over an entire
   account database to a local delta check restricted to the declared `footprint`.
2. Per-op VC generators for declared `VerifiedHandler`, `VerifiedHandler2`, and `Svm.H`
   effects, plus `VerifiedCpiHandler2` SPL-vault solvency composition.
3. Multi-op trace and `Reach` / `ChainTrace` lifting with foreign-program `OwnRule`
   non-interference and unsolicited SPL vault donation monotonicity.
-/

set_option autoImplicit false

namespace LeanSVM.Verify.DslLedger

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler

/-! ### 1. Generic Footprint-Framed Account-Ledger Projection -/

/-- Sum per-key contributions over an explicit key list. -/
def sumKeys {κ α : Type} (contrib : κ → α → Nat) : List κ → (κ → α) → Nat
  | [], _ => 0
  | k :: ks, db => contrib k (db k) + sumKeys contrib ks db

private theorem sumKeys_partition {κ α : Type} (f : κ → α → Nat) (p : κ → Bool)
    (ks : List κ) (db : κ → α) :
    sumKeys f ks db =
      sumKeys f (ks.filter p) db + sumKeys f (ks.filter (fun k => !p k)) db := by
  induction ks with
  | nil => rfl
  | cons k rest ih =>
    cases hp : p k with
    | true =>
      have h1 : (k :: rest).filter p = k :: rest.filter p := List.filter_cons_of_pos hp
      have h2 : (k :: rest).filter (fun x => !p x) = rest.filter (fun x => !p x) :=
        List.filter_cons_of_neg (by simp [hp])
      rw [h1, h2]
      simp only [sumKeys, ih]
      omega
    | false =>
      have h1 : (k :: rest).filter p = rest.filter p := List.filter_cons_of_neg (by simp [hp])
      have h2 : (k :: rest).filter (fun x => !p x) = k :: rest.filter (fun x => !p x) :=
        List.filter_cons_of_pos (by simp [hp])
      rw [h1, h2]
      simp only [sumKeys, ih]
      omega

private theorem sumKeys_congr {κ α : Type} {f : κ → α → Nat} {ks : List κ} {db db' : κ → α}
    (hEq : ∀ k ∈ ks, f k (db' k) = f k (db k)) :
    sumKeys f ks db' = sumKeys f ks db := by
  induction ks with
  | nil => rfl
  | cons k rest ih =>
    simp only [sumKeys]
    rw [hEq k (List.mem_cons_self ..), ih (fun x hx => hEq x (List.mem_cons_of_mem k hx))]

private theorem sumKeys_filter_eq_zero {κ α : Type} {f : κ → α → Nat} {p : κ → Bool}
    {ks : List κ} {db : κ → α} (hNone : ∀ k ∈ ks, p k = false) :
    sumKeys f (ks.filter p) db = 0 := by
  induction ks with
  | nil => rfl
  | cons k rest ih =>
    have hk := hNone k (List.mem_cons_self ..)
    rw [List.filter_cons_of_neg (by simp [hk])]
    exact ih (fun x hx => hNone x (List.mem_cons_of_mem k hx))

private theorem sumKeys_filter_singleton {κ α : Type} [DecidableEq κ] (f : κ → α → Nat)
    {ks : List κ} (hNd : ks.Nodup) (k : κ) (db : κ → α) :
    sumKeys f (ks.filter (fun x => decide (x ∈ [k]))) db = if k ∈ ks then f k (db k) else 0 := by
  induction ks with
  | nil => simp [sumKeys]
  | cons a rest ih =>
    rw [List.nodup_cons] at hNd
    obtain ⟨hNotMem, hRestNd⟩ := hNd
    by_cases hka : a = k
    · subst hka
      have hNone : ∀ x ∈ rest, decide (x ∈ [a]) = false := by
        intro x hx
        simp only [List.mem_singleton, decide_eq_false_iff_not]
        intro hEq
        exact hNotMem (hEq ▸ hx)
      rw [List.filter_cons_of_pos (p := fun x => decide (x ∈ [a])) (by simp)]
      simp only [sumKeys, sumKeys_filter_eq_zero hNone, List.mem_cons_self, ↓reduceIte, Nat.add_zero]
    · have hMem : (k ∈ a :: rest) ↔ (k ∈ rest) := by simp [List.mem_cons, Ne.symm hka]
      rw [List.filter_cons_of_neg (p := fun x => decide (x ∈ [k])) (by simp [hka]), ih hRestNd]
      simp only [hMem]

private theorem sumKeys_filter_pair {κ α : Type} [DecidableEq κ] (f : κ → α → Nat)
    {ks : List κ} (hNd : ks.Nodup) {k₁ k₂ : κ} (hNe : k₁ ≠ k₂) (db : κ → α) :
    sumKeys f (ks.filter (fun x => decide (x ∈ [k₁, k₂]))) db =
      (if k₁ ∈ ks then f k₁ (db k₁) else 0) + (if k₂ ∈ ks then f k₂ (db k₂) else 0) := by
  induction ks with
  | nil => simp [sumKeys]
  | cons a rest ih =>
    rw [List.nodup_cons] at hNd
    obtain ⟨hNotMem, hRestNd⟩ := hNd
    by_cases h1 : a = k₁
    · subst h1
      have hFilt : rest.filter (fun x => decide (x ∈ [a, k₂])) =
          rest.filter (fun x => decide (x ∈ [k₂])) := by
        refine List.filter_congr fun x hx => ?_
        have hxa : x ≠ a := fun h => hNotMem (h ▸ hx)
        simp [List.mem_cons, hxa]
      have hMem2 : (k₂ ∈ a :: rest) ↔ (k₂ ∈ rest) := by simp [List.mem_cons, Ne.symm hNe]
      rw [List.filter_cons_of_pos (p := fun x => decide (x ∈ [a, k₂])) (by simp),
        sumKeys, hFilt, sumKeys_filter_singleton f hRestNd k₂ db]
      simp only [List.mem_cons_self, ↓reduceIte, hMem2]
    · by_cases h2 : a = k₂
      · subst h2
        have hFilt : rest.filter (fun x => decide (x ∈ [k₁, a])) =
            rest.filter (fun x => decide (x ∈ [k₁])) := by
          refine List.filter_congr fun x hx => ?_
          have hxa : x ≠ a := fun h => hNotMem (h ▸ hx)
          simp [List.mem_cons, hxa]
        have hMem1 : (k₁ ∈ a :: rest) ↔ (k₁ ∈ rest) := by simp [List.mem_cons, hNe]
        rw [List.filter_cons_of_pos (p := fun x => decide (x ∈ [k₁, a])) (by simp),
          sumKeys, hFilt, sumKeys_filter_singleton f hRestNd k₁ db]
        simp only [List.mem_cons_self, ↓reduceIte, hMem1]
        omega
      · have hMem1 : (k₁ ∈ a :: rest) ↔ (k₁ ∈ rest) := by simp [List.mem_cons, Ne.symm h1]
        have hMem2 : (k₂ ∈ a :: rest) ↔ (k₂ ∈ rest) := by simp [List.mem_cons, Ne.symm h2]
        rw [List.filter_cons_of_neg (p := fun x => decide (x ∈ [k₁, k₂])) (by simp [h1, h2]),
          ih hRestNd]
        simp only [hMem1, hMem2]

/-- Footprint-framed finite-domain ledger over any keyed state map `κ → α`.
    Specializes to `Chain.accts` (`LedgerSpec`) and `LeanSVM.Svm.Db` (`SvmLedgerSpec`). -/
structure KeyedLedger (κ α : Type) [DecidableEq κ] where
  keys    : List κ
  nodup   : keys.Nodup
  contrib : κ → α → Nat

namespace KeyedLedger
variable {κ α : Type} [DecidableEq κ] (L : KeyedLedger κ α)

/-- Global ledger total across `L.keys`. -/
def total (db : κ → α) : Nat :=
  sumKeys L.contrib L.keys db

/-- Contribution sum restricted to keys in `footprint`. -/
def localSum (footprint : List κ) (db : κ → α) : Nat :=
  sumKeys L.contrib (L.keys.filter (fun k => decide (k ∈ footprint))) db

/-- Contribution sum restricted to keys outside `footprint`. -/
def outsideSum (footprint : List κ) (db : κ → α) : Nat :=
  sumKeys L.contrib (L.keys.filter (fun k => decide (k ∉ footprint))) db

/-- Contribution of a single key `k` if present in `L.keys`, else `0`. -/
def singleContrib (k : κ) (db : κ → α) : Nat :=
  if k ∈ L.keys then L.contrib k (db k) else 0

/-- Partition the global ledger total into keys inside `footprint` plus keys outside `footprint`. -/
theorem total_eq_local_add_outside (footprint : List κ) (db : κ → α) :
    L.total db = L.localSum footprint db + L.outsideSum footprint db := by
  have hBool : (fun k => !decide (k ∈ footprint)) = (fun k => decide (k ∉ footprint)) := by
    funext k
    by_cases hk : k ∈ footprint
    · simp [hk]
    · simp [hk]
  unfold total localSum outsideSum
  rw [← hBool]
  exact sumKeys_partition L.contrib (fun k => decide (k ∈ footprint)) L.keys db

/-- Footprint frame (pointwise): any step modifying only keys in `footprint` leaves every
    untouched account's ledger contribution unchanged. -/
theorem outside_footprint_eq {footprint : List κ} {db db' : κ → α}
    (hFrame : ∀ k, k ∉ footprint → db' k = db k) {k : κ} (hk : k ∉ footprint) :
    L.contrib k (db' k) = L.contrib k (db k) := by
  rw [hFrame k hk]

/-- Footprint frame (sum): the outside-footprint contribution sum is invariant whenever
    every universe key outside `footprint` keeps its contribution. -/
theorem outsideSum_eq_of_frame {footprint : List κ} {db db' : κ → α}
    (hFrame : ∀ k ∈ L.keys, k ∉ footprint → L.contrib k (db' k) = L.contrib k (db k)) :
    L.outsideSum footprint db' = L.outsideSum footprint db := by
  refine sumKeys_congr fun k hk => ?_
  rw [List.mem_filter] at hk
  exact hFrame k hk.1 (of_decide_eq_true hk.2)

/-- Exact additive delta identity linking global and local sums without `Nat` subtraction. -/
theorem total_add_local_eq {footprint : List κ} {db db' : κ → α}
    (hFrame : ∀ k ∈ L.keys, k ∉ footprint → L.contrib k (db' k) = L.contrib k (db k)) :
    L.total db' + L.localSum footprint db = L.total db + L.localSum footprint db' := by
  rw [L.total_eq_local_add_outside footprint db', L.total_eq_local_add_outside footprint db,
    L.outsideSum_eq_of_frame hFrame]
  omega

/-- Local conservation over `footprint` implies global ledger conservation. -/
theorem delta_preserves_ledger {footprint : List κ} {db db' : κ → α}
    (hFrame : ∀ k ∈ L.keys, k ∉ footprint → L.contrib k (db' k) = L.contrib k (db k))
    (hLocal : L.localSum footprint db' = L.localSum footprint db) :
    L.total db' = L.total db := by
  have h := L.total_add_local_eq hFrame
  omega

/-- Local non-increase over `footprint` implies global ledger non-increase. -/
theorem delta_preserves_le {footprint : List κ} {db db' : κ → α}
    (hFrame : ∀ k ∈ L.keys, k ∉ footprint → L.contrib k (db' k) = L.contrib k (db k))
    (hLocal : L.localSum footprint db' ≤ L.localSum footprint db) :
    L.total db' ≤ L.total db := by
  have h := L.total_add_local_eq hFrame
  omega

/-- Solvency step from a local delta over `footprint`: reduces `L.total db' ≤ B'` to
    `L.localSum footprint db' + B ≤ L.localSum footprint db + B'`. -/
theorem solvency_step_of_local_delta {footprint : List κ} {db db' : κ → α} {B B' : Nat}
    (hFrame : ∀ k ∈ L.keys, k ∉ footprint → L.contrib k (db' k) = L.contrib k (db k))
    (hSolv : L.total db ≤ B)
    (hDelta : L.localSum footprint db' + B ≤ L.localSum footprint db + B') :
    L.total db' ≤ B' := by
  have h := L.total_add_local_eq hFrame
  omega

/-- Exact reduction of `localSum` for a 1-key footprint using `L.nodup`. -/
theorem localSum_singleton (k : κ) (db : κ → α) :
    L.localSum [k] db = L.singleContrib k db :=
  sumKeys_filter_singleton L.contrib L.nodup k db

/-- Exact reduction of `localSum` for a distinct 2-key footprint using `L.nodup`. -/
theorem localSum_pair {k₁ k₂ : κ} (hNe : k₁ ≠ k₂) (db : κ → α) :
    L.localSum [k₁, k₂] db = L.singleContrib k₁ db + L.singleContrib k₂ db :=
  sumKeys_filter_pair L.contrib L.nodup hNe db

/-- 1-key footprint solvency step specialized via `singleContrib`. -/
theorem solvency_step_of_single_delta {k : κ} {db db' : κ → α} {B B' : Nat}
    (hFrame : ∀ x ∈ L.keys, x ≠ k → L.contrib x (db' x) = L.contrib x (db x))
    (hSolv : L.total db ≤ B)
    (hDelta : L.singleContrib k db' + B ≤ L.singleContrib k db + B') :
    L.total db' ≤ B' := by
  refine L.solvency_step_of_local_delta (footprint := [k]) ?_ hSolv ?_
  · intro x hx hNot
    exact hFrame x hx (by simpa [List.mem_singleton] using hNot)
  · rwa [L.localSum_singleton k db', L.localSum_singleton k db]

/-- Distinct 2-key footprint solvency step specialized via `singleContrib`. -/
theorem solvency_step_of_pair_delta {k₁ k₂ : κ} (hNe : k₁ ≠ k₂) {db db' : κ → α} {B B' : Nat}
    (hFrame : ∀ x ∈ L.keys, x ≠ k₁ → x ≠ k₂ → L.contrib x (db' x) = L.contrib x (db x))
    (hSolv : L.total db ≤ B)
    (hDelta : L.singleContrib k₁ db' + L.singleContrib k₂ db' + B ≤
      L.singleContrib k₁ db + L.singleContrib k₂ db + B') :
    L.total db' ≤ B' := by
  refine L.solvency_step_of_local_delta (footprint := [k₁, k₂]) ?_ hSolv ?_
  · intro x hx hNot
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hNot
    exact hFrame x hx hNot.1 hNot.2
  · rwa [L.localSum_pair hNe db', L.localSum_pair hNe db]

end KeyedLedger

/-- Account-ledger specification over `Chain.accts : Pubkey → Option ChainAcct`. -/
abbrev LedgerSpec := KeyedLedger Pubkey (Option ChainAcct)

/-- Account-ledger specification over clean-room `LeanSVM.Svm.Db`. -/
abbrev SvmLedgerSpec := KeyedLedger LeanSVM.Svm.Key LeanSVM.Svm.Acct

/-- SPL token balance of `vaultKey` in an account map (`0` when absent). -/
def vaultSplBalance (accts : Pubkey → Option ChainAcct) (vaultKey : Pubkey) : Nat :=
  match accts vaultKey with
  | some a => a.splAmount.toNat
  | none => 0

/-- Ledger solvency against an SPL vault account: global accounted liabilities `≤ vault.splAmount`. -/
def LedgerSpec.Solvent (L : LedgerSpec) (vaultKey : Pubkey) (accts : Pubkey → Option ChainAcct) : Prop :=
  L.total accts ≤ vaultSplBalance accts vaultKey

/-- Ledger solvency over `LeanSVM.Svm.Db` against a backing projection `backing : Svm.Db → Nat`. -/
def SvmLedgerSpec.Solvent (L : SvmLedgerSpec) (backing : LeanSVM.Svm.Db → Nat)
    (db : LeanSVM.Svm.Db) : Prop :=
  L.total db ≤ backing db

/-! ### 2. Per-Op VC Generators for Declared `VerifiedHandler` & `VerifiedHandler2` -/

namespace VerifiedHandler
variable {ι α β : Type} {len : UInt64} (h : VerifiedHandler ι len α β)
variable {c : Chain} {s : Scope} {pda : Pubkey → Pubkey → Prop}
  {ok : Bool} {result : Pubkey → Option ChainAcct}

/-- **1-Target Local Delta VC (`preserves_ledger_of_local_vc`)**:
    Reduces global `L.total result ≤ L.total c.accts` across a `VerifiedHandler` transaction
    (including automatic rollback on failure) to a single-account check on `x.key h.target`. -/
theorem preserves_ledger_of_local_vc (L : LedgerSpec) (x : Query.Inputs ι) (slot : UInt64)
    (step : (h.model x slot).Outcome pda s c ok result)
    (live : ∀ k ∈ L.keys, k ≠ x.key h.target → ∀ r, c.accts k = some r → r.lamports ≠ 0)
    (hLocal : ok = true → (h.model x slot).Enabled pda s c.acctOrEmpty →
      L.singleContrib (x.key h.target) result ≤ L.singleContrib (x.key h.target) c.accts) :
    L.total result ≤ L.total c.accts := by
  cases hOk : ok with
  | false =>
    have hEq : result = c.accts := by simpa [hOk] using step.2
    rw [hEq]
    exact Nat.le_refl _
  | true =>
    have hEn : (h.model x slot).Enabled pda s c.acctOrEmpty := step.1.mp hOk
    refine L.solvency_step_of_single_delta (k := x.key h.target)
      (B := L.total c.accts) (B' := L.total c.accts) ?_ (Nat.le_refl _) ?_
    · intro k hk hNe
      rw [h.nonTarget_unchanged x slot step hNe (live k hk hNe)]
    · have hLoc := hLocal hOk hEn
      omega

/-- **1-Target Conservation VC (`preserves_ledger_eq_of_local_vc`)**:
    Exact global ledger conservation from a single-account equality VC on `x.key h.target`. -/
theorem preserves_ledger_eq_of_local_vc (L : LedgerSpec) (x : Query.Inputs ι) (slot : UInt64)
    (step : (h.model x slot).Outcome pda s c ok result)
    (live : ∀ k ∈ L.keys, k ≠ x.key h.target → ∀ r, c.accts k = some r → r.lamports ≠ 0)
    (hLocal : ok = true → (h.model x slot).Enabled pda s c.acctOrEmpty →
      L.singleContrib (x.key h.target) result = L.singleContrib (x.key h.target) c.accts) :
    L.total result = L.total c.accts := by
  cases hOk : ok with
  | false =>
    have hEq : result = c.accts := by simpa [hOk] using step.2
    rw [hEq]
  | true =>
    have hEn : (h.model x slot).Enabled pda s c.acctOrEmpty := step.1.mp hOk
    refine L.delta_preserves_ledger (footprint := [x.key h.target]) ?_ ?_
    · intro k hk hNot
      have hNe : k ≠ x.key h.target := by simpa [List.mem_singleton] using hNot
      rw [h.nonTarget_unchanged x slot step hNe (live k hk hNe)]
    · rw [L.localSum_singleton, L.localSum_singleton]
      exact hLocal hOk hEn

/-- **1-Target Solvency VC (`preserves_solvency_of_local_vc`)**:
    When `vaultKey ≠ x.key h.target`, a local non-increase VC on `x.key h.target` preserves
    global `L.Solvent vaultKey`. -/
theorem preserves_solvency_of_local_vc (L : LedgerSpec) (vaultKey : Pubkey)
    (x : Query.Inputs ι) (slot : UInt64)
    (step : (h.model x slot).Outcome pda s c ok result)
    (hVaultNe : vaultKey ≠ x.key h.target)
    (hVaultLive : ∀ r, c.accts vaultKey = some r → r.lamports ≠ 0)
    (live : ∀ k ∈ L.keys, k ≠ x.key h.target → ∀ r, c.accts k = some r → r.lamports ≠ 0)
    (hSolv : L.Solvent vaultKey c.accts)
    (hLocal : ok = true → (h.model x slot).Enabled pda s c.acctOrEmpty →
      L.singleContrib (x.key h.target) result ≤ L.singleContrib (x.key h.target) c.accts) :
    L.Solvent vaultKey result := by
  have hTot := preserves_ledger_of_local_vc h L x slot step live hLocal
  have hVaultEq : result vaultKey = c.accts vaultKey :=
    h.nonTarget_unchanged x slot step hVaultNe hVaultLive
  unfold LedgerSpec.Solvent vaultSplBalance at *
  rw [hVaultEq]
  exact Nat.le_trans hTot hSolv

end VerifiedHandler

namespace VerifiedHandler2
variable {ι α β : Type} {len : UInt64} (h : VerifiedHandler2 ι len α β)
variable {c : Chain} {s : Scope} {pda : Pubkey → Pubkey → Prop}
  {ok : Bool} {result : Pubkey → Option ChainAcct}

/-- Extract `x.key h.first ≠ x.key h.second` automatically from `Enabled` and `h.distinct`. -/
theorem targets_ne_of_enabled (x : Query.Inputs ι) (slot : UInt64)
    (hDist : (h.first, h.second) ∈ h.distinct ∨ (h.second, h.first) ∈ h.distinct)
    (hEn : (h.model x slot).Enabled pda s c.acctOrEmpty) :
    x.key h.first ≠ x.key h.second := by
  unfold LeanSVM.Verify.VerifiedHandler.VerifiedHandler2.model Query.Update2.model at hEn
  cases hEv : h.toUpdate2.eval x slot with
  | error _ =>
    rw [hEv] at hEn
    exact Bool.noConfusion hEn
  | ok fs =>
    obtain ⟨_, a, hFull, _, _, _, _⟩ := (Query.Update2.eval_ok ..).mp hEv
    obtain ⟨_, hDistAll, _⟩ := (guardedRead_eval_ok_iff h.specs h.errAlias h.distinct h.read x a).mp hFull
    exact hDist.elim (fun hm => hDistAll _ hm) (fun hm => (hDistAll _ hm).symm)

/-- **2-Target Local Delta VC (`preserves_ledger_of_local_vc`)**:
    Reduces global `L.total result ≤ L.total c.accts` across a `VerifiedHandler2` transaction
    to a 2-account local delta check on `(x.key h.first, x.key h.second)`. -/
theorem preserves_ledger_of_local_vc (L : LedgerSpec) (x : Query.Inputs ι) (slot : UInt64)
    (step : (h.model x slot).Outcome pda s c ok result)
    (hDist : (h.first, h.second) ∈ h.distinct ∨ (h.second, h.first) ∈ h.distinct)
    (live : ∀ k ∈ L.keys, k ≠ x.key h.first → k ≠ x.key h.second →
      ∀ r, c.accts k = some r → r.lamports ≠ 0)
    (hLocal : ok = true → (h.model x slot).Enabled pda s c.acctOrEmpty →
      L.singleContrib (x.key h.first) result + L.singleContrib (x.key h.second) result ≤
      L.singleContrib (x.key h.first) c.accts + L.singleContrib (x.key h.second) c.accts) :
    L.total result ≤ L.total c.accts := by
  cases hOk : ok with
  | false =>
    have hEq : result = c.accts := by simpa [hOk] using step.2
    rw [hEq]
    exact Nat.le_refl _
  | true =>
    have hEn : (h.model x slot).Enabled pda s c.acctOrEmpty := step.1.mp hOk
    have hNe := targets_ne_of_enabled h x slot hDist hEn
    refine L.solvency_step_of_pair_delta hNe
      (B := L.total c.accts) (B' := L.total c.accts) ?_ (Nat.le_refl _) ?_
    · intro k hk hNe₁ hNe₂
      rw [h.nonTarget_unchanged x slot step hNe₁ hNe₂ (live k hk hNe₁ hNe₂)]
    · have hLoc := hLocal hOk hEn
      omega

/-- **2-Target Conservation VC (`preserves_ledger_eq_of_local_vc`)**:
    Exact global ledger conservation from a 2-account sum equality VC on `(first, second)`. -/
theorem preserves_ledger_eq_of_local_vc (L : LedgerSpec) (x : Query.Inputs ι) (slot : UInt64)
    (step : (h.model x slot).Outcome pda s c ok result)
    (hDist : (h.first, h.second) ∈ h.distinct ∨ (h.second, h.first) ∈ h.distinct)
    (live : ∀ k ∈ L.keys, k ≠ x.key h.first → k ≠ x.key h.second →
      ∀ r, c.accts k = some r → r.lamports ≠ 0)
    (hLocal : ok = true → (h.model x slot).Enabled pda s c.acctOrEmpty →
      L.singleContrib (x.key h.first) result + L.singleContrib (x.key h.second) result =
      L.singleContrib (x.key h.first) c.accts + L.singleContrib (x.key h.second) c.accts) :
    L.total result = L.total c.accts := by
  cases hOk : ok with
  | false =>
    have hEq : result = c.accts := by simpa [hOk] using step.2
    rw [hEq]
  | true =>
    have hEn : (h.model x slot).Enabled pda s c.acctOrEmpty := step.1.mp hOk
    have hNe := targets_ne_of_enabled h x slot hDist hEn
    refine L.delta_preserves_ledger (footprint := [x.key h.first, x.key h.second]) ?_ ?_
    · intro k hk hNot
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hNot
      rw [h.nonTarget_unchanged x slot step hNot.1 hNot.2 (live k hk hNot.1 hNot.2)]
    · rw [L.localSum_pair hNe, L.localSum_pair hNe]
      exact hLocal hOk hEn

/-- **2-Target Solvency VC (`preserves_solvency_of_local_vc`)**:
    When `vaultKey` is neither target, a 2-account non-increase VC preserves `L.Solvent vaultKey`. -/
theorem preserves_solvency_of_local_vc (L : LedgerSpec) (vaultKey : Pubkey)
    (x : Query.Inputs ι) (slot : UInt64)
    (step : (h.model x slot).Outcome pda s c ok result)
    (hDist : (h.first, h.second) ∈ h.distinct ∨ (h.second, h.first) ∈ h.distinct)
    (hVaultNe₁ : vaultKey ≠ x.key h.first) (hVaultNe₂ : vaultKey ≠ x.key h.second)
    (hVaultLive : ∀ r, c.accts vaultKey = some r → r.lamports ≠ 0)
    (live : ∀ k ∈ L.keys, k ≠ x.key h.first → k ≠ x.key h.second →
      ∀ r, c.accts k = some r → r.lamports ≠ 0)
    (hSolv : L.Solvent vaultKey c.accts)
    (hLocal : ok = true → (h.model x slot).Enabled pda s c.acctOrEmpty →
      L.singleContrib (x.key h.first) result + L.singleContrib (x.key h.second) result ≤
      L.singleContrib (x.key h.first) c.accts + L.singleContrib (x.key h.second) c.accts) :
    L.Solvent vaultKey result := by
  have hTot := preserves_ledger_of_local_vc h L x slot step hDist live hLocal
  have hVaultEq : result vaultKey = c.accts vaultKey :=
    h.nonTarget_unchanged x slot step hVaultNe₁ hVaultNe₂ hVaultLive
  unfold LedgerSpec.Solvent vaultSplBalance at *
  rw [hVaultEq]
  exact Nat.le_trans hTot hSolv

end VerifiedHandler2

/-! ### 3. Declared `LeanSVM.Svm.H` Effects Footprint Frame -/

/-- Target account key modified by a single declared `Svm.E` effect. -/
def effKey (ix : LeanSVM.Svm.Ix) : LeanSVM.Svm.E → LeanSVM.Svm.Key
  | .put i _ _ _ => ix.key i
  | .lam i _ => ix.key i

/-- Declared effect footprint computed directly from a `Svm.H` effect list. -/
def effsFootprint (ix : LeanSVM.Svm.Ix) (es : List LeanSVM.Svm.E) : List LeanSVM.Svm.Key :=
  es.map (effKey ix)

/-- Applying declared `Svm.E` effects leaves every key outside `effsFootprint ix es` unchanged. -/
theorem applyE_outside_footprint (ix : LeanSVM.Svm.Ix) (db0 : LeanSVM.Svm.Db)
    (es : List LeanSVM.Svm.E) (db : LeanSVM.Svm.Db) {k : LeanSVM.Svm.Key}
    (hOut : k ∉ effsFootprint ix es) :
    LeanSVM.Svm.applyE ix db0 es db k = db k := by
  induction es generalizing db with
  | nil => rfl
  | cons e rest ih =>
    simp only [effsFootprint, List.map_cons, List.mem_cons, not_or] at hOut
    obtain ⟨hNe, hRest⟩ := hOut
    rw [LeanSVM.Svm.applyE, ih _ hRest]
    cases e with
    | put i o w v =>
      simp only [LeanSVM.Svm.ap1]
      exact LeanSVM.Svm.upd_ne db (ix.key i) k _ hNe
    | lam i v =>
      simp only [LeanSVM.Svm.ap1]
      exact LeanSVM.Svm.upd_ne db (ix.key i) k _ hNe

/-- Per-op solvency VC for any no-CPI declared `Svm.H` handler framed automatically
    by `effsFootprint ix h.effs`. -/
theorem svmHandler_preserves_solvency_of_local_vc (L : SvmLedgerSpec)
    (backing : LeanSVM.Svm.Db → Nat) (Wd : LeanSVM.Svm.World) (h : LeanSVM.Svm.H)
    (hNoCpi : h.cpi = none) {ix : LeanSVM.Svm.Ix} {db post : LeanSVM.Svm.Db}
    (hRun : LeanSVM.Svm.run Wd h ix db = .ok post)
    (hSolv : L.Solvent backing db)
    (hDelta :
      (∀ ce ∈ h.checks, LeanSVM.Svm.evalC ix db ce.1 = true) →
      L.localSum (effsFootprint ix h.effs) post + backing db ≤
        L.localSum (effsFootprint ix h.effs) db + backing post) :
    L.Solvent backing post := by
  unfold LeanSVM.Svm.run at hRun
  cases hFail : LeanSVM.Svm.firstFail ix db h.checks with
  | some _ =>
    rw [hFail] at hRun
    cases hRun
  | none =>
    rw [hFail, hNoCpi] at hRun
    cases hRun
    have hChecks := (LeanSVM.Svm.firstFail_none_iff ix db h.checks).mp hFail
    refine L.solvency_step_of_local_delta (footprint := effsFootprint ix h.effs) ?_ hSolv (hDelta hChecks)
    intro k _ hOut
    rw [applyE_outside_footprint ix db h.effs db hOut]

end LeanSVM.Verify.DslLedger
