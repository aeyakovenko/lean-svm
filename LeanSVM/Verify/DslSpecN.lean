import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.DslSplForwardBridge
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.DslSpecN

Deliverable for `lean-svm#128` Item `#29` — `> 5` Accounts Without Split Call Frames:
1. **`slot6`, `slot7`, `slot8`** (`Fin 6/7/8 → AccountView`) with definitional projection lemmas.
2. **Single-frame flat unpackers `unpack6`, `unpack7`, `unpack8`**: parse 6, 7, or 8 non-duplicate
   accounts + instruction slice + program ID in a SINGLE flat CPS call frame (no split call frames
   like Op 12!), proven equal to `withPrefixFlat 6/7/8` and `parsePrefixStrict 6/7/8`.
3. **Tuple `AccountSpec` builders (`specs6`, `specs7`, `specs8`)** and flat single-frame handler
   entry wrappers (`entryFlat6`, `entryFlat7`, `entryFlat8`).
4. **Parse-level `SafeDistinct` over `Fin n` and tuples (`SafeDistinct2`, `SafeDistinctN`)** for
   `Query.Update2`, `VerifiedHandler2`, `DslMultiWrite.UpdateN`, and `VerifiedHandlerN`, lifting
   parse-level slot distinctness (`∀ i j : Fin n, i ≠ j → x.key i ≠ x.key j`) without dead runtime
   alias checks.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslSpecN

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslEvent LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.DslGenericEntry
open LeanSVM.Verify.DslSplForward

/-! ### 1. Flat 6/7/8-Account Slot Tables (`slot6`, `slot7`, `slot8`) -/

@[inline] def slot6 (a0 a1 a2 a3 a4 a5 : AccountView) (i : Fin 6) : AccountView :=
  match i.val with
  | 0 => a0
  | 1 => a1
  | 2 => a2
  | 3 => a3
  | 4 => a4
  | _ => a5

@[inline] def slot7 (a0 a1 a2 a3 a4 a5 a6 : AccountView) (i : Fin 7) : AccountView :=
  match i.val with
  | 0 => a0
  | 1 => a1
  | 2 => a2
  | 3 => a3
  | 4 => a4
  | 5 => a5
  | _ => a6

@[inline] def slot8 (a0 a1 a2 a3 a4 a5 a6 a7 : AccountView) (i : Fin 8) : AccountView :=
  match i.val with
  | 0 => a0
  | 1 => a1
  | 2 => a2
  | 3 => a3
  | 4 => a4
  | 5 => a5
  | 6 => a6
  | _ => a7

theorem slot6_0 (a0 a1 a2 a3 a4 a5 : AccountView) : slot6 a0 a1 a2 a3 a4 a5 0 = a0 := rfl
theorem slot6_1 (a0 a1 a2 a3 a4 a5 : AccountView) : slot6 a0 a1 a2 a3 a4 a5 1 = a1 := rfl
theorem slot6_2 (a0 a1 a2 a3 a4 a5 : AccountView) : slot6 a0 a1 a2 a3 a4 a5 2 = a2 := rfl
theorem slot6_3 (a0 a1 a2 a3 a4 a5 : AccountView) : slot6 a0 a1 a2 a3 a4 a5 3 = a3 := rfl
theorem slot6_4 (a0 a1 a2 a3 a4 a5 : AccountView) : slot6 a0 a1 a2 a3 a4 a5 4 = a4 := rfl
theorem slot6_5 (a0 a1 a2 a3 a4 a5 : AccountView) : slot6 a0 a1 a2 a3 a4 a5 5 = a5 := rfl

theorem slot7_0 (a0 a1 a2 a3 a4 a5 a6 : AccountView) : slot7 a0 a1 a2 a3 a4 a5 a6 0 = a0 := rfl
theorem slot7_1 (a0 a1 a2 a3 a4 a5 a6 : AccountView) : slot7 a0 a1 a2 a3 a4 a5 a6 1 = a1 := rfl
theorem slot7_2 (a0 a1 a2 a3 a4 a5 a6 : AccountView) : slot7 a0 a1 a2 a3 a4 a5 a6 2 = a2 := rfl
theorem slot7_3 (a0 a1 a2 a3 a4 a5 a6 : AccountView) : slot7 a0 a1 a2 a3 a4 a5 a6 3 = a3 := rfl
theorem slot7_4 (a0 a1 a2 a3 a4 a5 a6 : AccountView) : slot7 a0 a1 a2 a3 a4 a5 a6 4 = a4 := rfl
theorem slot7_5 (a0 a1 a2 a3 a4 a5 a6 : AccountView) : slot7 a0 a1 a2 a3 a4 a5 a6 5 = a5 := rfl
theorem slot7_6 (a0 a1 a2 a3 a4 a5 a6 : AccountView) : slot7 a0 a1 a2 a3 a4 a5 a6 6 = a6 := rfl

theorem slot8_0 (a0 a1 a2 a3 a4 a5 a6 a7 : AccountView) : slot8 a0 a1 a2 a3 a4 a5 a6 a7 0 = a0 := rfl
theorem slot8_1 (a0 a1 a2 a3 a4 a5 a6 a7 : AccountView) : slot8 a0 a1 a2 a3 a4 a5 a6 a7 1 = a1 := rfl
theorem slot8_2 (a0 a1 a2 a3 a4 a5 a6 a7 : AccountView) : slot8 a0 a1 a2 a3 a4 a5 a6 a7 2 = a2 := rfl
theorem slot8_3 (a0 a1 a2 a3 a4 a5 a6 a7 : AccountView) : slot8 a0 a1 a2 a3 a4 a5 a6 a7 3 = a3 := rfl
theorem slot8_4 (a0 a1 a2 a3 a4 a5 a6 a7 : AccountView) : slot8 a0 a1 a2 a3 a4 a5 a6 a7 4 = a4 := rfl
theorem slot8_5 (a0 a1 a2 a3 a4 a5 a6 a7 : AccountView) : slot8 a0 a1 a2 a3 a4 a5 a6 a7 5 = a5 := rfl
theorem slot8_6 (a0 a1 a2 a3 a4 a5 a6 a7 : AccountView) : slot8 a0 a1 a2 a3 a4 a5 a6 a7 6 = a6 := rfl
theorem slot8_7 (a0 a1 a2 a3 a4 a5 a6 a7 : AccountView) : slot8 a0 a1 a2 a3 a4 a5 a6 a7 7 = a7 := rfl

theorem fin_cases_eq_slot6 (a0 a1 a2 a3 a4 a5 : AccountView) :
    Fin.cases a0 (Fin.cases a1 (Fin.cases a2 (Fin.cases a3 (Fin.cases a4 (Fin.cases a5 Fin.elim0))))) =
      slot6 a0 a1 a2 a3 a4 a5 := by
  funext i
  rcases i with ⟨v, hv⟩
  match v, hv with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl

theorem fin_cases_eq_slot7 (a0 a1 a2 a3 a4 a5 a6 : AccountView) :
    Fin.cases a0 (Fin.cases a1 (Fin.cases a2 (Fin.cases a3
      (Fin.cases a4 (Fin.cases a5 (Fin.cases a6 Fin.elim0)))))) =
      slot7 a0 a1 a2 a3 a4 a5 a6 := by
  funext i
  rcases i with ⟨v, hv⟩
  match v, hv with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => rfl

theorem fin_cases_eq_slot8 (a0 a1 a2 a3 a4 a5 a6 a7 : AccountView) :
    Fin.cases a0 (Fin.cases a1 (Fin.cases a2 (Fin.cases a3
      (Fin.cases a4 (Fin.cases a5 (Fin.cases a6 (Fin.cases a7 Fin.elim0))))))) =
      slot8 a0 a1 a2 a3 a4 a5 a6 a7 := by
  funext i
  rcases i with ⟨v, hv⟩
  match v, hv with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

/-! ### 2. Single-Frame Flat Unpackers (`unpack6`, `unpack7`, `unpack8`) -/

/-- Unpack 6 non-duplicate accounts, instruction slice, and program ID in a SINGLE flat CPS frame. -/
@[inline] def unpack6 {α : Type} (input : Ptr) (dupErr : UInt64 := Err.invalidAccountData)
    (kont : AccountView → AccountView → AccountView → AccountView →
            AccountView → AccountView → ByteSlice → Ptr → SolanaM α) : SolanaM α := do
  let num ← Input.numAccounts input
  SolanaM.require (num >= 6) Err.notEnoughAccountKeys
  let a0 := Input.firstAccount input
  AccountView.requireNonDup a0 dupErr
  let a1 ← AccountView.nextCursor a0
  AccountView.requireNonDup a1 dupErr
  let a2 ← AccountView.nextCursor a1
  AccountView.requireNonDup a2 dupErr
  let a3 ← AccountView.nextCursor a2
  AccountView.requireNonDup a3 dupErr
  let a4 ← AccountView.nextCursor a3
  AccountView.requireNonDup a4 dupErr
  let a5 ← AccountView.nextCursor a4
  AccountView.requireNonDup a5 dupErr
  let cur ← AccountView.nextCursor a5
  let after ← Input.skipAccounts cur (num - 6)
  let ixLen ← rawLoadU64 after
  let ixPtr := after + 8
  kont a0 a1 a2 a3 a4 a5 { ptr := ixPtr, len := ixLen } (ixPtr + ixLen)

/-- Unpack 7 non-duplicate accounts, instruction slice, and program ID in a SINGLE flat CPS frame. -/
@[inline] def unpack7 {α : Type} (input : Ptr) (dupErr : UInt64 := Err.invalidAccountData)
    (kont : AccountView → AccountView → AccountView → AccountView →
            AccountView → AccountView → AccountView → ByteSlice → Ptr → SolanaM α) : SolanaM α := do
  let num ← Input.numAccounts input
  SolanaM.require (num >= 7) Err.notEnoughAccountKeys
  let a0 := Input.firstAccount input
  AccountView.requireNonDup a0 dupErr
  let a1 ← AccountView.nextCursor a0
  AccountView.requireNonDup a1 dupErr
  let a2 ← AccountView.nextCursor a1
  AccountView.requireNonDup a2 dupErr
  let a3 ← AccountView.nextCursor a2
  AccountView.requireNonDup a3 dupErr
  let a4 ← AccountView.nextCursor a3
  AccountView.requireNonDup a4 dupErr
  let a5 ← AccountView.nextCursor a4
  AccountView.requireNonDup a5 dupErr
  let a6 ← AccountView.nextCursor a5
  AccountView.requireNonDup a6 dupErr
  let cur ← AccountView.nextCursor a6
  let after ← Input.skipAccounts cur (num - 7)
  let ixLen ← rawLoadU64 after
  let ixPtr := after + 8
  kont a0 a1 a2 a3 a4 a5 a6 { ptr := ixPtr, len := ixLen } (ixPtr + ixLen)

/-- Unpack 8 non-duplicate accounts, instruction slice, and program ID in a SINGLE flat CPS frame. -/
@[inline] def unpack8 {α : Type} (input : Ptr) (dupErr : UInt64 := Err.invalidAccountData)
    (kont : AccountView → AccountView → AccountView → AccountView →
            AccountView → AccountView → AccountView → AccountView → ByteSlice → Ptr → SolanaM α) :
    SolanaM α := do
  let num ← Input.numAccounts input
  SolanaM.require (num >= 8) Err.notEnoughAccountKeys
  let a0 := Input.firstAccount input
  AccountView.requireNonDup a0 dupErr
  let a1 ← AccountView.nextCursor a0
  AccountView.requireNonDup a1 dupErr
  let a2 ← AccountView.nextCursor a1
  AccountView.requireNonDup a2 dupErr
  let a3 ← AccountView.nextCursor a2
  AccountView.requireNonDup a3 dupErr
  let a4 ← AccountView.nextCursor a3
  AccountView.requireNonDup a4 dupErr
  let a5 ← AccountView.nextCursor a4
  AccountView.requireNonDup a5 dupErr
  let a6 ← AccountView.nextCursor a5
  AccountView.requireNonDup a6 dupErr
  let a7 ← AccountView.nextCursor a6
  AccountView.requireNonDup a7 dupErr
  let cur ← AccountView.nextCursor a7
  let after ← Input.skipAccounts cur (num - 8)
  let ixLen ← rawLoadU64 after
  let ixPtr := after + 8
  kont a0 a1 a2 a3 a4 a5 a6 a7 { ptr := ixPtr, len := ixLen } (ixPtr + ixLen)

theorem unpack6_eq_withPrefixFlat {α : Type} (input : Ptr) (dupErr : UInt64)
    (kont : Query.Cursor (Fin 6) → SolanaM α) :
    unpack6 input dupErr (fun a0 a1 a2 a3 a4 a5 ix pid =>
      kont (Query.Cursor.fixed (slot6 a0 a1 a2 a3 a4 a5) ix pid)) =
      withPrefixFlat 6 input dupErr kont := by
  unfold unpack6 withPrefixFlat
  dsimp only [parseSlotsFlat]
  simp only [show UInt64.ofNat 6 = 6 from rfl, fin_cases_eq_slot6]

theorem unpack7_eq_withPrefixFlat {α : Type} (input : Ptr) (dupErr : UInt64)
    (kont : Query.Cursor (Fin 7) → SolanaM α) :
    unpack7 input dupErr (fun a0 a1 a2 a3 a4 a5 a6 ix pid =>
      kont (Query.Cursor.fixed (slot7 a0 a1 a2 a3 a4 a5 a6) ix pid)) =
      withPrefixFlat 7 input dupErr kont := by
  unfold unpack7 withPrefixFlat
  dsimp only [parseSlotsFlat]
  simp only [show UInt64.ofNat 7 = 7 from rfl, fin_cases_eq_slot7]

theorem unpack8_eq_withPrefixFlat {α : Type} (input : Ptr) (dupErr : UInt64)
    (kont : Query.Cursor (Fin 8) → SolanaM α) :
    unpack8 input dupErr (fun a0 a1 a2 a3 a4 a5 a6 a7 ix pid =>
      kont (Query.Cursor.fixed (slot8 a0 a1 a2 a3 a4 a5 a6 a7) ix pid)) =
      withPrefixFlat 8 input dupErr kont := by
  unfold unpack8 withPrefixFlat
  dsimp only [parseSlotsFlat]
  simp only [show UInt64.ofNat 8 = 8 from rfl, fin_cases_eq_slot8]

theorem unpack6_eq_parsePrefixStrict {α : Type} (input : Ptr) (dupErr : UInt64)
    (kont : Query.Cursor (Fin 6) → SolanaM α) :
    unpack6 input dupErr (fun a0 a1 a2 a3 a4 a5 ix pid =>
      kont (Query.Cursor.fixed (slot6 a0 a1 a2 a3 a4 a5) ix pid)) =
      (parsePrefixStrict 6 input dupErr >>= kont) :=
  (unpack6_eq_withPrefixFlat input dupErr kont).trans
    (withPrefixFlat_eq_parsePrefixStrict 6 input dupErr kont)

theorem unpack7_eq_parsePrefixStrict {α : Type} (input : Ptr) (dupErr : UInt64)
    (kont : Query.Cursor (Fin 7) → SolanaM α) :
    unpack7 input dupErr (fun a0 a1 a2 a3 a4 a5 a6 ix pid =>
      kont (Query.Cursor.fixed (slot7 a0 a1 a2 a3 a4 a5 a6) ix pid)) =
      (parsePrefixStrict 7 input dupErr >>= kont) :=
  (unpack7_eq_withPrefixFlat input dupErr kont).trans
    (withPrefixFlat_eq_parsePrefixStrict 7 input dupErr kont)

theorem unpack8_eq_parsePrefixStrict {α : Type} (input : Ptr) (dupErr : UInt64)
    (kont : Query.Cursor (Fin 8) → SolanaM α) :
    unpack8 input dupErr (fun a0 a1 a2 a3 a4 a5 a6 a7 ix pid =>
      kont (Query.Cursor.fixed (slot8 a0 a1 a2 a3 a4 a5 a6 a7) ix pid)) =
      (parsePrefixStrict 8 input dupErr >>= kont) :=
  (unpack8_eq_withPrefixFlat input dupErr kont).trans
    (withPrefixFlat_eq_parsePrefixStrict 8 input dupErr kont)

/-! ### 3. Tuple `AccountSpec` Builders for 6, 7, 8 Accounts -/

/-- Build a 6-account `AccountSpec` table from a 6-tuple of specs. -/
def specs6 (s0 s1 s2 s3 s4 s5 : AccountSpec (Fin 6)) : List (Fin 6 × AccountSpec (Fin 6)) :=
  [(0, s0), (1, s1), (2, s2), (3, s3), (4, s4), (5, s5)]

/-- Build a 7-account `AccountSpec` table from a 7-tuple of specs. -/
def specs7 (s0 s1 s2 s3 s4 s5 s6 : AccountSpec (Fin 7)) : List (Fin 7 × AccountSpec (Fin 7)) :=
  [(0, s0), (1, s1), (2, s2), (3, s3), (4, s4), (5, s5), (6, s6)]

/-- Build an 8-account `AccountSpec` table from an 8-tuple of specs. -/
def specs8 (s0 s1 s2 s3 s4 s5 s6 s7 : AccountSpec (Fin 8)) : List (Fin 8 × AccountSpec (Fin 8)) :=
  [(0, s0), (1, s1), (2, s2), (3, s3), (4, s4), (5, s5), (6, s6), (7, s7)]

/-- Build a `List (Fin n × AccountSpec (Fin n))` from a total `Fin n → AccountSpec (Fin n)` function. -/
def specsFin (n : Nat) (f : Fin n → AccountSpec (Fin n)) : List (Fin n × AccountSpec (Fin n)) :=
  (List.finRange n).map fun i => (i, f i)

theorem mem_specsFin {n : Nat} (f : Fin n → AccountSpec (Fin n)) (i : Fin n) :
    (i, f i) ∈ specsFin n f :=
  List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩

/-! ### 4. Parse-Level `SafeDistinct` over `Fin n` & Arbitrary Target Counts -/

/-- Pairwise key distinctness over all slots `Fin n` (automatically satisfied by Solana's
    non-duplicate prefix encoding when `∀ i j : Fin n, i ≠ j → x.key i ≠ x.key j`). -/
def KeysDistinct {ι : Type} (x : Query.Inputs ι) : Prop :=
  ∀ i j : ι, i ≠ j → x.key i ≠ x.key j

/-- Parse-level `SafeDistinct` for 2-target local `Query.Update2` (no dead runtime alias check!). -/
def SafeDistinctUpdate2 {ι α β : Type} {len : UInt64} (u : Query.Update2 ι len α β) : Prop :=
  ∀ x slot fs₁ fs₂, x.key u.first ≠ x.key u.second → u.eval x slot = .ok (fs₁, fs₂) →
    x.writable u.first = true ∧ (x.acct u.first).owner = x.pid ∧ Contract.Fits (x.acct u.first).data.size fs₁ ∧
    x.writable u.second = true ∧ (x.acct u.second).owner = x.pid ∧ Contract.Fits (x.acct u.second).data.size fs₂

/-- Parse-level `SafeDistinct` for `m`-target `DslMultiWrite.UpdateN` over ANY `n` accounts (`Fin n`). -/
def SafeDistinctUpdateN {ι α β : Type} {m : Nat} {len : UInt64} (u : UpdateN m ι len α β) : Prop :=
  ∀ x slot fss, KeysDistinct x → u.eval x slot = .ok fss →
    (∀ i j : Fin m, i ≠ j → u.targets i ≠ u.targets j) ∧
    (∀ i : Fin m, x.writable (u.targets i) = true ∧ (x.acct (u.targets i)).owner = x.pid ∧
      Contract.Fits (x.acct (u.targets i)).data.size (fss i))

/-- Derive `SafeDistinctUpdate2` for `VerifiedHandler2` over `Fin n` (incl. `n = 6, 7, 8`) without
    requiring `(h.first, h.second) ∈ h.distinct`. -/
theorem VerifiedHandler2.safeDistinct {ι α β : Type} {len : UInt64}
    (h : VerifiedHandler2 ι len α β) {spec₁ spec₂ : AccountSpec ι}
    (hMem₁ : (h.first, spec₁) ∈ h.specs) (hWr₁ : spec₁.writable = true) (hOwn₁ : spec₁.owner = .program)
    (hMem₂ : (h.second, spec₂) ∈ h.specs) (hWr₂ : spec₂.writable = true) (hOwn₂ : spec₂.owner = .program)
    (hFields : ∀ x a slot b, len.toNat ≤ x.ix.size → (∀ p ∈ h.specs, p.2.Sat x p.1) →
      (∀ p ∈ h.distinct, x.key p.1 ≠ x.key p.2) → x.key h.first ≠ x.key h.second →
      h.read.eval x = .ok a → (h.compute a slot).eval = .ok b →
      Contract.Fits spec₁.minSize.toNat (h.fields₁ a slot b).words ∧
      Contract.Fits spec₂.minSize.toNat (h.fields₂ a slot b).words) :
    SafeDistinctUpdate2 h.toUpdate2 := by
  intro x slot fs₁ fs₂ hNe hEv
  obtain ⟨hIx, a, hR, b, hC, rfl, rfl⟩ := (h.toUpdate2.eval_ok x slot fs₁ fs₂).mp hEv
  obtain ⟨hSat, hDist, hRead⟩ := (guardedRead_eval_ok_iff h.specs h.errAlias h.distinct h.read x a).mp hR
  obtain ⟨hFit₁, hFit₂⟩ := hFields x a slot b hIx hSat hDist hNe hRead hC
  have hS₁ := hSat (h.first, spec₁) hMem₁
  have hS₂ := hSat (h.second, spec₂) hMem₂
  have hFitOf : ∀ {s : AccountSpec ι} {i : ι} {ws : Contract.Words},
      s.Sat x i → Contract.Fits s.minSize.toNat ws → Contract.Fits (x.acct i).data.size ws := by
    intro s i ws hS hF w hw
    have hW := hF w hw
    have h0 : (0 : UInt64).toNat = 0 := rfl
    have hPos : s.minSize > 0 := UInt64.lt_iff_toNat_lt.mpr (by omega)
    have hLe := UInt64.le_iff_toNat_le.mp (hS.minSize hPos)
    rw [UInt64.toNat_ofNat'] at hLe
    exact Nat.le_trans hW (Nat.le_trans hLe (Nat.mod_le _ _))
  have hO₁ : (x.acct h.first).owner = x.pid := by
    have hO := hS₁.owner
    rw [hOwn₁] at hO
    exact hO
  have hO₂ : (x.acct h.second).owner = x.pid := by
    have hO := hS₂.owner
    rw [hOwn₂] at hO
    exact hO
  exact ⟨hS₁.writable hWr₁, hO₁, hFitOf hS₁ hFit₁, hS₂.writable hWr₂, hO₂, hFitOf hS₂ hFit₂⟩

/-- Derive `SafeDistinctUpdateN` for ANY `VerifiedHandlerN m (Fin n) len α β` (including `n = 6, 7, 8`)
    when the `m` target slots are distinct `Fin n` indices with writable program-owned specs! -/
theorem VerifiedHandlerN.safeDistinct {ι α β : Type} {m : Nat} {len : UInt64}
    (h : VerifiedHandlerN m ι len α β) (tSpec : Fin m → AccountSpec ι)
    (hInj : ∀ i j : Fin m, i ≠ j → h.targets i ≠ h.targets j)
    (hMem : ∀ i : Fin m, (h.targets i, tSpec i) ∈ h.specs)
    (hWr : ∀ i : Fin m, (tSpec i).writable = true)
    (hOwn : ∀ i : Fin m, (tSpec i).owner = .program)
    (hFields : ∀ x a slot b, len.toNat ≤ x.ix.size → (∀ p ∈ h.specs, p.2.Sat x p.1) →
      (∀ p ∈ h.distinct, x.key p.1 ≠ x.key p.2) → KeysDistinct x →
      h.read.eval x = .ok a → (h.compute a slot).eval = .ok b →
      ∀ i : Fin m, Contract.Fits (tSpec i).minSize.toNat (h.fields i a slot b).words) :
    SafeDistinctUpdateN h.toUpdateN := by
  intro x slot fss hKeys hEv
  obtain ⟨hIx, a, hR, b, hC, hFss⟩ := (h.toUpdateN.eval_ok x slot fss).mp hEv
  obtain ⟨hSat, hDist, hRead⟩ := (guardedRead_eval_ok_iff h.specs h.errAlias h.distinct h.read x a).mp hR
  have hFit := hFields x a slot b hIx hSat hDist hKeys hRead hC
  refine ⟨hInj, fun i => ?_⟩
  have hSi := hSat (h.targets i, tSpec i) (hMem i)
  have hOi : (x.acct (h.targets i)).owner = x.pid := by
    have hO := hSi.owner
    rw [hOwn i] at hO
    exact hO
  have hFitI : Contract.Fits (x.acct (h.targets i)).data.size (fss i) := by
    rw [← hFss]
    intro w hw
    have hW := hFit i w hw
    have h0 : (0 : UInt64).toNat = 0 := rfl
    have hPos : (tSpec i).minSize > 0 := UInt64.lt_iff_toNat_lt.mpr (by omega)
    have hLe := UInt64.le_iff_toNat_le.mp (hSi.minSize hPos)
    rw [UInt64.toNat_ofNat'] at hLe
    exact Nat.le_trans hW (Nat.le_trans hLe (Nat.mod_le _ _))
  exact ⟨hSi.writable (hWr i), hOi, hFitI⟩

/-- Lift `SafeDistinctUpdateN` + `KeysDistinct` directly into full `UpdateN.Safe` on any concrete
    strict prefix input `x` (so all existing `VerifiedHandlerN` verification theorems apply unchanged!). -/
theorem SafeDistinctUpdateN.to_safe_at {ι α β : Type} {m : Nat} {len : UInt64}
    {u : UpdateN m ι len α β} (hSd : SafeDistinctUpdateN u) {x : Query.Inputs ι}
    (hKeys : KeysDistinct x) {slot : UInt64} {fss : Fin m → Contract.Words}
    (hEv : u.eval x slot = .ok fss) :
    (∀ i j : Fin m, i ≠ j → x.key (u.targets i) ≠ x.key (u.targets j)) ∧
    (∀ i : Fin m, x.writable (u.targets i) = true ∧ (x.acct (u.targets i)).owner = x.pid ∧
      Contract.Fits (x.acct (u.targets i)).data.size (fss i)) := by
  obtain ⟨hInj, hProps⟩ := hSd x slot fss hKeys hEv
  exact ⟨fun i j hij => hKeys _ _ (hInj i j hij), hProps⟩

private theorem nodup_getElem_ne {α : Type} :
    ∀ (l : List α), l.Nodup →
      ∀ (i j : Nat) (hi : i < l.length) (hj : j < l.length), i ≠ j → l[i] ≠ l[j]
  | [], _, _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | x :: xs, hNd, 0, 0, _, _, hne => absurd rfl hne
  | x :: xs, hNd, 0, j + 1, _, hj, _ => by
    intro hEq
    have hPair := List.pairwise_cons.mp hNd
    dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at hEq
    exact hPair.1 x (hEq ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hj)) rfl
  | x :: xs, hNd, i + 1, 0, hi, _, _ => by
    intro hEq
    have hPair := List.pairwise_cons.mp hNd
    dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at hEq
    exact hPair.1 x (hEq.symm ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hi)) rfl
  | x :: xs, hNd, i + 1, j + 1, hi, hj, hne =>
    nodup_getElem_ne xs (List.pairwise_cons.mp hNd).2 i j
      (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) (fun h => hne (congrArg Nat.succ h))

/-- Every `LocalTxSetup` / `TxSlotBundle` with non-duplicate prefix slots `0..n-1` satisfies
    `KeysDistinct` on `Query.inputs c ms sg ix pid (prefixIndex n hLen)` whenever the prefix
    keys in `ms` are pairwise distinct. -/
theorem keysDistinct_of_prefix_nodup {n : Nat} {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} (hLen : n ≤ ms.length)
    (hNodup : ((ms.take n).map (·.key)).Nodup) :
    KeysDistinct (Query.inputs c ms sg ix pid (prefixIndex n hLen)) := by
  intro i j hij
  dsimp only [Query.inputs, prefixIndex]
  have hi : i.val < ((ms.take n).map (·.key)).length := by
    simp [Nat.min_eq_left hLen, i.isLt]
  have hj : j.val < ((ms.take n).map (·.key)).length := by
    simp [Nat.min_eq_left hLen, j.isLt]
  have hNe := nodup_getElem_ne _ hNodup i.val j.val hi hj (fun h => hij (Fin.ext h))
  simp only [List.getElem_map, List.getElem_take] at hNe
  exact hNe

/-! ### 5. Single-Frame Flat Entrypoints for 6/7/8-Account Handlers -/

/-- Run ANY `Fin 6`-indexed handler (`VerifiedHandler`, `VerifiedHandler2`, `VerifiedHandlerN`,
    `VerifiedCpiHandler2`, etc.) via flat `unpack6` in a single call frame. -/
@[inline] def runFlat6 (body : Query.Cursor (Fin 6) → SolanaM Unit) (input : Ptr)
    (dupErr : UInt64 := Err.invalidAccountData) : SolanaM Unit :=
  unpack6 input dupErr fun a0 a1 a2 a3 a4 a5 ix pid =>
    body (Query.Cursor.fixed (slot6 a0 a1 a2 a3 a4 a5) ix pid)

/-- Run ANY `Fin 7`-indexed handler via flat `unpack7` in a single call frame. -/
@[inline] def runFlat7 (body : Query.Cursor (Fin 7) → SolanaM Unit) (input : Ptr)
    (dupErr : UInt64 := Err.invalidAccountData) : SolanaM Unit :=
  unpack7 input dupErr fun a0 a1 a2 a3 a4 a5 a6 ix pid =>
    body (Query.Cursor.fixed (slot7 a0 a1 a2 a3 a4 a5 a6) ix pid)

/-- Run ANY `Fin 8`-indexed handler via flat `unpack8` in a single call frame. -/
@[inline] def runFlat8 (body : Query.Cursor (Fin 8) → SolanaM Unit) (input : Ptr)
    (dupErr : UInt64 := Err.invalidAccountData) : SolanaM Unit :=
  unpack8 input dupErr fun a0 a1 a2 a3 a4 a5 a6 a7 ix pid =>
    body (Query.Cursor.fixed (slot8 a0 a1 a2 a3 a4 a5 a6 a7) ix pid)

theorem runFlat6_eq_entry (body : Query.Cursor (Fin 6) → SolanaM Unit) (input : Ptr) (dupErr : UInt64) :
    runFlat6 body input dupErr = (parsePrefixStrict 6 input dupErr >>= body) :=
  unpack6_eq_parsePrefixStrict input dupErr body

theorem runFlat7_eq_entry (body : Query.Cursor (Fin 7) → SolanaM Unit) (input : Ptr) (dupErr : UInt64) :
    runFlat7 body input dupErr = (parsePrefixStrict 7 input dupErr >>= body) :=
  unpack7_eq_parsePrefixStrict input dupErr body

theorem runFlat8_eq_entry (body : Query.Cursor (Fin 8) → SolanaM Unit) (input : Ptr) (dupErr : UInt64) :
    runFlat8 body input dupErr = (parsePrefixStrict 8 input dupErr >>= body) :=
  unpack8_eq_parsePrefixStrict input dupErr body

end LeanSVM.Verify.DslSpecN

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslSpecN."
