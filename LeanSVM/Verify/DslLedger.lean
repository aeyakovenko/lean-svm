import LeanSVM.Svm.Spec
import LeanSVM.Verify.VerifiedCpiHandler

/-!
# LeanSVM.Verify.DslLedger
Footprint-framed ledger VCs (`KeyedLedger`/`LedgerSpec`/`SvmLedgerSpec`), per-op VCs for
`Svm.H`, plus
multi-op `Reach` lifting with `OwnRule` non-interference.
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
theorem solvency_step_of_local_delta {fp : List κ} {db db' : κ → α} {B B' : Nat}
    (hFrame : ∀ k ∈ L.keys, k ∉ fp → L.contrib k (db' k) = L.contrib k (db k))
    (hSolv : L.total db ≤ B)
    (hDelta : L.localSum fp db' + B ≤ L.localSum fp db + B') : L.total db' ≤ B' := by
  have h := L.total_add_local_eq hFrame
  omega
theorem localSum_singleton (k : κ) (db : κ → α) : L.localSum [k] db = L.singleContrib k db :=
  sumKeys_filter_singleton L.contrib L.nodup k db
theorem localSum_pair {k₁ k₂ : κ} (hNe : k₁ ≠ k₂) (db : κ → α) :
    L.localSum [k₁, k₂] db = L.singleContrib k₁ db + L.singleContrib k₂ db :=
  sumKeys_filter_pair L.contrib L.nodup hNe db
end KeyedLedger
abbrev LedgerSpec := KeyedLedger Pubkey (Option ChainAcct)
abbrev SvmLedgerSpec := KeyedLedger LeanSVM.Svm.Key LeanSVM.Svm.Acct
def vaultSplBalance (accts : Pubkey → Option ChainAcct) (vaultKey : Pubkey) : Nat :=
  match accts vaultKey with | some a => a.splAmount.toNat | none => 0
def LedgerSpec.Solvent (L : LedgerSpec) (vaultKey : Pubkey) (accts : Pubkey → Option ChainAcct) : Prop :=
  L.total accts ≤ vaultSplBalance accts vaultKey
def SvmLedgerSpec.Solvent (L : SvmLedgerSpec) (backing : LeanSVM.Svm.Db → Nat) (db : LeanSVM.Svm.Db) : Prop :=
  L.total db ≤ backing db
/-! ### 2. Per-Op VC Generators for `Svm.H` -/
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
/-! ### 3. Multi-Op `Reach` Lifting (`MultiOpLedger`) -/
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
end MultiOpLedger
end LeanSVM.Verify.DslLedger
