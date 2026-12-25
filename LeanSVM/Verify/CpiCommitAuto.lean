/-
  LeanSVM.Verify.CpiCommitAuto
  Generic Agave `commitCpiCalleeWritable` slot readback, read-only & outside-view isolation,
  and one-shot Agave post-CPI commit-check discharge for any callee-linked `lean-svm` program:
    1. `InfoSlotShape` and `CpiSlotsGeom`: compact geometry bundle connecting resolved
       `CpiAccountInfo` records to disjoint caller `AccountView` slots, with one-shot
       `expectedCpiInfosList` constructors (`infoSlotShape_of_expected`,
       `expectedCpiInfosList_shape`, `expectedCpiInfosList_disjoint_ptrs`,
       `CpiSlotsGeom.of_expected`).
    2. `commitOne_outside_of_shape`, `commitCpiCalleeWritableGo_skip`,
       `commitCpiCalleeWritableGo_at`, and `commitCpiCalleeWritableGo_outside_all`:
       index-isolated fold lemmas for `commitCpiCalleeWritable`.
    3. Exact slot readback (`commitCpiCalleeWritable_slot_readback`,
       `commitCpiCalleeWritable_slot_data_u64`), read-only slot preservation
       (`commitCpiCalleeWritable_ro_slot`), and outside-view memory framing
       (`commitCpiCalleeWritable_outside_views`).
    4. Agave runtime commit checks (`cpiDirectDiffValid_refl`,
       `cpiLamportsSumDedup_eq_of_pointwise`, `cpiTotalDataIncrease_eq_zero_of_pointwise`,
       and the one-shot discharge bundle `agave_commit_checks_ok`).

  Strictly pure Lean 4 kernel proofs (`[propext, Classical.choice, Quot.sound]` only).
  Clean default-budget kernel proofs with zero warnings.
-/
import LeanSVM.Verify.CalleeLink
import LeanSVM.Verify.CpiCommitted
import LeanSVM.Verify.ConstructiveAuto
import LeanSVM.Verify.Hygiene

set_option autoImplicit false

namespace LeanSVM.Verify.CpiCommitAuto

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.CpiCommitted
open LeanSVM.Verify.WireAuto.CpiBufAuto

/-! ### 1. `InfoSlotShape` & `CpiSlotsGeom` Geometry -/

private theorem add_ofNat_eq {b : UInt64} {k n : Nat} (hb : b.toNat + n ≤ 2 ^ 64) (hk : k < n) :
    (b + UInt64.ofNat k).toNat = b.toNat + k :=
  u64_add_ofNat_toNat_noWrap (by omega)

private theorem ptr_add_ofNat_eq {p o : UInt64} {j : Nat} (h : p.toNat + o.toNat + j < 2 ^ 64) :
    p + o + UInt64.ofNat j = p + UInt64.ofNat (o.toNat + j) := by
  refine UInt64.toNat_inj.mp ?_
  have h1 : (p + o).toNat = p.toNat + o.toNat := u64_add_toNat_noWrap (by omega)
  rw [u64_add_ofNat_toNat_noWrap (by omega), h1, u64_add_ofNat_toNat_noWrap (by omega)]
  omega

/-- Disjointness and no-wrap bounds connecting a resolved `CpiAccountInfo` to its caller
    `AccountView`. -/
structure InfoSlotShape (info : CpiAccountInfo) (a : AccountView) : Prop where
  keyEq : info.keyPtr = a + ABI.accKeyOffset
  ownEq : info.ownerPtr = a + ABI.accOwnerOffset
  lamEq : info.lamportsPtr = a + ABI.accLamportsOffset
  dataEq : info.dataPtr = AccountView.dataPtr a
  infoHi : info.infoPtr.toNat + 56 ≤ STACK_MEM_HI.toNat
  accLo : STACK_MEM_HI.toNat ≤ a.toNat
  accNW : a.toNat + 88 + commitDataRoom info < 2 ^ 64

/-- Derived no-wrap pointer arithmetic for `InfoSlotShape`. -/
theorem InfoSlotShape.ptrs {info : CpiAccountInfo} {a : AccountView} (sh : InfoSlotShape info a) :
    info.ownerPtr.toNat = a.toNat + 40 ∧ info.lamportsPtr.toNat = a.toNat + 72 ∧
    (info.lamportsPtr + 8).toNat = a.toNat + 80 ∧ info.dataPtr.toNat = a.toNat + 88 ∧
    (info.infoPtr + 16).toNat = info.infoPtr.toNat + 16 := by
  have aNW := sh.accNW
  unfold commitDataRoom at aNW
  have iHi := sh.infoHi
  have sLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have h40 : ABI.accOwnerOffset.toNat = 40 := rfl
  have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have lm : info.lamportsPtr.toNat = a.toNat + 72 := by
    rw [sh.lamEq, u64_add_toNat_noWrap (by omega), h72]
  refine ⟨?_, lm, ?_, ?_, ?_⟩
  · rw [sh.ownEq, u64_add_toNat_noWrap (by omega), h40]
  · rw [u64_add_toNat_noWrap (by omega), lm, h8]
  · rw [sh.dataEq, AccountView.dataPtr, u64_add_toNat_noWrap (by omega), h88]
  · exact u64_add_toNat_noWrap (by omega)

/-- Every `expectedCpiInfo` satisfies `InfoSlotShape` under stack upper bound and `inAccMem`. -/
theorem infoSlotShape_of_expected {s : SvmState} {p : Ptr} {a : AccountView}
    (hp : p.toNat + 56 ≤ STACK_MEM_HI.toNat) (ma : inAccMem a 88)
    (hnw : a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat +
      MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64) :
    InfoSlotShape (expectedCpiInfo s p a) a := by
  have dp : a.dataPtr.toNat = a.toNat + 88 := dataPtr_toNat_of_lt ma.2
  exact ⟨rfl, rfl, rfl, rfl, hp, ma.1, by
    change a.toNat + 88 + ((s.readU64 (a + ABI.accDataLenOffset)).toNat +
      MAX_PERMITTED_DATA_INCREASE.toNat) < 2 ^ 64
    omega⟩

/-- Every element of `expectedCpiInfosList` satisfies `InfoSlotShape` against its view. -/
theorem expectedCpiInfosList_shape {s : SvmState} (p : Ptr) (views : List AccountView)
    (hp : p.toNat + 56 * views.length ≤ STACK_MEM_HI.toNat)
    (mems : ∀ a ∈ views, inAccMem a 88)
    (nws : ∀ a ∈ views, a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat +
      MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64) :
    ∀ (i : Nat) (hi : i < (expectedCpiInfosList s p views).length),
      ∃ (hiV : i < views.length),
        InfoSlotShape ((expectedCpiInfosList s p views)[i]'hi) (views[i]'hiV) := by
  induction views generalizing p with
  | nil =>
    intro i hi
    simp [expectedCpiInfosList] at hi
  | cons a rest ih =>
    intro i hi
    simp only [List.length_cons, Nat.mul_succ] at hp
    have hLim : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    have p56 : (p + 56).toNat = p.toNat + 56 := u64_add_toNat_noWrap (by
      have : (56 : UInt64).toNat = 56 := rfl
      omega)
    cases i with
    | zero =>
      exact ⟨Nat.zero_lt_succ _, infoSlotShape_of_expected (by omega)
        (mems a List.mem_cons_self) (nws a List.mem_cons_self)⟩
    | succ i' =>
      obtain ⟨hiV, hSh⟩ := ih (p + 56) (by omega)
        (fun b hb => mems b (List.mem_cons_of_mem _ hb))
        (fun b hb => nws b (List.mem_cons_of_mem _ hb)) i'
        (by simpa [expectedCpiInfosList] using hi)
      exact ⟨Nat.succ_lt_succ hiV, hSh⟩

/-- Exact `infoPtr` address of entry `j` in `expectedCpiInfosList`. -/
theorem expectedCpiInfosList_infoPtr_toNat {s : SvmState} (p : Ptr) (views : List AccountView)
    (hp : p.toNat + 56 * views.length ≤ STACK_MEM_HI.toNat)
    (j : Nat) (hj : j < (expectedCpiInfosList s p views).length) :
    ((expectedCpiInfosList s p views)[j]'hj).infoPtr.toNat = p.toNat + 56 * j := by
  induction views generalizing p j with
  | nil =>
    simp [expectedCpiInfosList] at hj
  | cons a rest ih =>
    simp only [List.length_cons, Nat.mul_succ] at hp
    have hLim : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    have p56 : (p + 56).toNat = p.toNat + 56 := u64_add_toNat_noWrap (by
      have : (56 : UInt64).toNat = 56 := rfl
      omega)
    cases j with
    | zero => simp [expectedCpiInfosList, expectedCpiInfo]
    | succ j' =>
      have hr := ih (p + 56) (by omega) j' (by simpa [expectedCpiInfosList] using hj)
      simp only [expectedCpiInfosList, List.getElem_cons_succ, p56] at hr ⊢
      omega

/-- Pairwise disjointness of `infoPtr` header ranges in `expectedCpiInfosList`. -/
theorem expectedCpiInfosList_disjoint_ptrs {s : SvmState} (p : Ptr) (views : List AccountView)
    (hp : p.toNat + 56 * views.length ≤ STACK_MEM_HI.toNat) :
    ∀ (j1 j2 : Nat) (h1 : j1 < (expectedCpiInfosList s p views).length)
      (h2 : j2 < (expectedCpiInfosList s p views).length), j1 ≠ j2 →
      ((expectedCpiInfosList s p views)[j1]'h1).infoPtr.toNat + 24 ≤
        ((expectedCpiInfosList s p views)[j2]'h2).infoPtr.toNat ∨
      ((expectedCpiInfosList s p views)[j2]'h2).infoPtr.toNat + 24 ≤
        ((expectedCpiInfosList s p views)[j1]'h1).infoPtr.toNat := by
  intro j1 j2 h1 h2 hne
  rw [expectedCpiInfosList_infoPtr_toNat p views hp j1 h1,
    expectedCpiInfosList_infoPtr_toNat p views hp j2 h2]
  omega

export LeanSVM.Verify (expectedCpiInfosList_length)

/-- Compact bundle of per-slot shapes and pairwise account/info disjointness for a resolved
    CPI account list against caller `AccountView`s. -/
structure CpiSlotsGeom (resolved : List CpiAccountInfo) (views : List AccountView) : Prop where
  lenEq : resolved.length = views.length
  shape : ∀ (j : Nat) (hj : j < resolved.length),
    InfoSlotShape (resolved[j]'hj) (views[j]'(by omega))
  disjoint : ∀ (j1 j2 : Nat) (h1 : j1 < resolved.length) (h2 : j2 < resolved.length), j1 ≠ j2 →
    ((views[j1]'(by omega)).toNat + 88 + commitDataRoom (resolved[j1]'h1) ≤
        (views[j2]'(by omega)).toNat ∨
     (views[j2]'(by omega)).toNat + 88 + commitDataRoom (resolved[j2]'h2) ≤
        (views[j1]'(by omega)).toNat) ∧
    ((resolved[j1]'h1).infoPtr.toNat + 24 ≤ (resolved[j2]'h2).infoPtr.toNat ∨
     (resolved[j2]'h2).infoPtr.toNat + 24 ≤ (resolved[j1]'h1).infoPtr.toNat)

/-- One-shot `CpiSlotsGeom` constructor from `expectedCpiInfosList` and pairwise view
    disjointness. -/
theorem CpiSlotsGeom.of_expected {s : SvmState} {p : Ptr} {views : List AccountView}
    (hp : p.toNat + 56 * views.length ≤ STACK_MEM_HI.toNat)
    (mems : ∀ a ∈ views, inAccMem a 88)
    (nws : ∀ a ∈ views, a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat +
      MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64)
    (hViewsDisj : ∀ (j1 j2 : Nat) (h1 : j1 < views.length) (h2 : j2 < views.length), j1 ≠ j2 →
      (views[j1]'h1).toNat + 88 +
          (s.readU64 ((views[j1]'h1) + ABI.accDataLenOffset)).toNat +
          MAX_PERMITTED_DATA_INCREASE.toNat ≤ (views[j2]'h2).toNat ∨
      (views[j2]'h2).toNat + 88 +
          (s.readU64 ((views[j2]'h2) + ABI.accDataLenOffset)).toNat +
          MAX_PERMITTED_DATA_INCREASE.toNat ≤ (views[j1]'h1).toNat) :
    CpiSlotsGeom (expectedCpiInfosList s p views) views := by
  have hLen : (expectedCpiInfosList s p views).length = views.length :=
    expectedCpiInfosList_length s p views
  have hSh := expectedCpiInfosList_shape (s := s) p views hp mems nws
  have hIP := expectedCpiInfosList_disjoint_ptrs (s := s) p views hp
  have hDL : ∀ (j : Nat) (hj : j < (expectedCpiInfosList s p views).length),
      ((expectedCpiInfosList s p views)[j]'hj).dataLen =
        s.readU64 ((views[j]'(by omega)) + ABI.accDataLenOffset) := by
    intro j hj
    induction views generalizing p j with
    | nil => simp [expectedCpiInfosList] at hj
    | cons a rest ih =>
      cases j with
      | zero => rfl
      | succ j' =>
        simp only [List.length_cons, Nat.mul_succ] at hp
        have hLim : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
        have p56 : (p + 56).toNat = p.toNat + 56 := u64_add_toNat_noWrap (by
          have : (56 : UInt64).toNat = 56 := rfl
          omega)
        exact ih (by omega)
          (fun b hb => mems b (List.mem_cons_of_mem _ hb))
          (fun b hb => nws b (List.mem_cons_of_mem _ hb))
          (fun a1 a2 ha1 ha2 hne =>
            hViewsDisj (a1 + 1) (a2 + 1) (Nat.succ_lt_succ ha1) (Nat.succ_lt_succ ha2) (by omega))
          (expectedCpiInfosList_length s (p + 56) rest)
          (expectedCpiInfosList_shape (s := s) (p + 56) rest (by omega)
            (fun b hb => mems b (List.mem_cons_of_mem _ hb))
            (fun b hb => nws b (List.mem_cons_of_mem _ hb)))
          (expectedCpiInfosList_disjoint_ptrs (s := s) (p + 56) rest (by omega))
          j' (by simpa [expectedCpiInfosList] using hj)
  refine ⟨hLen, fun j hj => (hSh j hj).2, fun j1 j2 h1 h2 hne => ?_⟩
  refine ⟨?_, hIP j1 j2 h1 h2 hne⟩
  unfold commitDataRoom
  rw [hDL j1 h1, hDL j2 h2]
  simpa only [Nat.add_assoc] using hViewsDisj j1 j2 (by omega) (by omega) hne

/-! ### 2. `commitOneCpiAccount` & `commitCpiCalleeWritableGo` Isolation -/

/-- `commitOneCpiAccount` leaves any byte disjoint from both the account view and its
    `infoPtr + 16 .. infoPtr + 24` length slot unchanged. -/
theorem commitOne_outside_of_shape {origMem : UInt64 → UInt8} {inv : CpiInvocation}
    {cs' : SvmState} {slotPtr : Ptr} {info : CpiAccountInfo} {a : AccountView}
    {curMem : UInt64 → UInt8} {x : UInt64}
    (sh : InfoSlotShape info a)
    (hDisjAcc : x.toNat < a.toNat ∨ a.toNat + 88 + commitDataRoom info ≤ x.toNat)
    (hDisjInfo : x.toNat < info.infoPtr.toNat + 16 ∨ info.infoPtr.toNat + 24 ≤ x.toNat) :
    commitOneCpiAccount origMem inv cs' slotPtr info curMem x = curMem x := by
  unfold commitOneCpiAccount
  cases hW : cpiMetaAllowsWrite origMem inv info with
  | false => simp
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨owNW, lmNW, lnNW, dtNW, ipNW⟩ := sh.ptrs
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have outOwn : ¬ inSpanNat info.ownerPtr 32 x := fun hx => by
      unfold inSpanNat at hx
      omega
    have outInf : ¬ inSpanNat (info.infoPtr + 16) 8 x := fun hx => by
      unfold inSpanNat at hx
      omega
    have outLen : ¬ inSpanNat (info.lamportsPtr + 8) 8 x := fun hx => by
      unfold inSpanNat at hx
      omega
    have outDat : ¬ inSpanNat info.dataPtr (commitCopyLen cs' slotPtr info) x := fun hx => by
      have := commitCopyLen_le_room cs' slotPtr info
      unfold inSpanNat at hx
      omega
    have outLam : ¬ inSpan info.lamportsPtr 8 x := fun hx => by
      unfold inSpan at hx
      omega
    split
    · rename_i hNW
      rw [memWriteU64_outside _ info.lamportsPtr x _ (of_decide_eq_true hNW) outLam,
        memPatchRange_outside _ _ _ _ _ _ outDat, memPatchRange_outside _ _ _ _ _ _ outLen,
        memPatchRange_outside _ _ _ _ _ _ outInf, memPatchRange_outside _ _ _ _ _ _ outOwn]
    · rw [memPatchRange_outside _ _ _ _ _ _ outDat, memPatchRange_outside _ _ _ _ _ _ outLen,
        memPatchRange_outside _ _ _ _ _ _ outInf, memPatchRange_outside _ _ _ _ _ _ outOwn]

/-- Non-duplicate CPI keys produce exclusively non-duplicate callee `SerializedAccSpec`s. -/
theorem specs_nonDup_of_nodup {origMem : UInt64 → UInt8} {inv : CpiInvocation}
    {resolved : List CpiAccountInfo} (hNd : (resolved.map (cpiInfoKey origMem)).Nodup)
    (k : Nat) (hk : k < resolved.length) :
    ((cpiCalleeAccSpecsOf origMem inv resolved)[k]'(by
      rw [cpiCalleeAccSpecsOf_length]
      exact hk)).isDup = false := by
  have hMap := cpiCalleeAccSpecsOf_eq_map_of_nodup origMem inv resolved hNd
  have hEq : (cpiCalleeAccSpecsOf origMem inv resolved)[k]'(by
      rw [cpiCalleeAccSpecsOf_length]
      exact hk) = (resolved.map (cpiCalleeAccSpec origMem inv))[k]'(by simp [hk]) := by
    congr 1
  rw [hEq, List.getElem_map]
  rfl

/-- Skipping all slots other than `i` (or read-only slots) preserves bytes belonging to slot `i`. -/
theorem commitCpiCalleeWritableGo_skip {origMem : UInt64 → UInt8} {inv : CpiInvocation}
    {cs' : SvmState} {resolved : List CpiAccountInfo} {views : List AccountView}
    (geom : CpiSlotsGeom resolved views)
    {i : Nat} (hi : i < resolved.length) {x : UInt64}
    (hxSelf : x.toNat < (views[i]'(geom.lenEq ▸ hi)).toNat + 88 +
        commitDataRoom (resolved[i]'hi) ∧
      (views[i]'(geom.lenEq ▸ hi)).toNat ≤ x.toNat ∨
      ((resolved[i]'hi).infoPtr.toNat + 16 ≤ x.toNat ∧
        x.toNat < (resolved[i]'hi).infoPtr.toNat + 24)) :
    ∀ (idx : Nat) (rs : List CpiAccountInfo) (ss : List SerializedAccSpec) (cm : UInt64 → UInt8),
      (∀ u (hu : u < rs.length), ∃ (huR : idx + u < resolved.length),
        rs[u]'hu = resolved[idx + u]'huR ∧
        (idx + u ≠ i ∨ cpiMetaAllowsWrite origMem inv (resolved[idx + u]'huR) = false)) →
      (∀ u (hu : u < ss.length), (ss[u]'hu).isDup = false) →
      commitCpiCalleeWritableGo origMem inv (cpiCalleeAccSpecsOf origMem inv resolved) cs' idx rs
        ss cm x = cm x := by
  intro idx rs
  induction rs generalizing idx with
  | nil =>
    intro ss cm _ _
    cases ss
    · rfl
    · rfl
  | cons r0 rs' ih =>
    intro ss cm hRs hSs
    cases ss with
    | nil => rfl
    | cons s0 ss' =>
      obtain ⟨huR, hREq, hCond⟩ := hRs 0 (Nat.zero_lt_succ _)
      have hs0 : s0.isDup = false := hSs 0 (Nat.zero_lt_succ _)
      unfold commitCpiCalleeWritableGo
      dsimp only
      simp only [hs0, Bool.false_eq_true, ↓reduceIte]
      rw [ih (idx + 1) ss' _ (fun u hu => by
        obtain ⟨h1, h2, h3⟩ := hRs (u + 1) (Nat.succ_lt_succ hu)
        exact ⟨by omega, by simpa [Nat.add_assoc, Nat.add_comm 1 u] using h2, by
          simpa [Nat.add_assoc, Nat.add_comm 1 u] using h3⟩)
        (fun u hu => hSs (u + 1) (Nat.succ_lt_succ hu))]
      have hREq' : r0 = resolved[idx + 0]'huR := by simpa using hREq
      rw [hREq']
      rcases hCond with hNe | hRO
      · have hShR := geom.shape (idx + 0) huR
        have hShI := geom.shape i hi
        obtain ⟨dA, dI⟩ := geom.disjoint i (idx + 0) hi huR hNe.symm
        refine commitOne_outside_of_shape hShR ?_ ?_
        · rcases hxSelf with ⟨_, _⟩ | ⟨_, _⟩
          · rcases dA with dA | dA
            · exact Or.inl (by omega)
            · exact Or.inr (by omega)
          · have := hShR.accLo
            have := hShI.infoHi
            exact Or.inl (by omega)
        · rcases hxSelf with ⟨_, _⟩ | ⟨_, _⟩
          · have := hShI.accLo
            have := hShR.infoHi
            exact Or.inr (by omega)
          · rcases dI with dI | dI
            · exact Or.inl (by omega)
            · exact Or.inr (by omega)
      · unfold commitOneCpiAccount
        rw [hRO]
        rfl

/-- Isolating slot `idx + t` inside `commitCpiCalleeWritableGo`: every byte of slot `idx + t`
    is determined solely by `commitOneCpiAccount` at index `idx + t`. -/
theorem commitCpiCalleeWritableGo_at {origMem : UInt64 → UInt8} {inv : CpiInvocation}
    {cs' : SvmState} {resolved : List CpiAccountInfo} {views : List AccountView}
    (geom : CpiSlotsGeom resolved views) :
    ∀ (idx : Nat) (infos : List CpiAccountInfo) (specsTail : List SerializedAccSpec)
      (curMem : UInt64 → UInt8) (t : Nat) (ht : t < infos.length), t < specsTail.length →
      ∀ (hOff : idx + t < resolved.length) (hLenI : idx + infos.length ≤ resolved.length),
      (∀ u (hu : u < infos.length), infos[u]'hu = resolved[idx + u]'(by omega)) →
      (∀ u (hu : u < specsTail.length), (specsTail[u]'hu).isDup = false) →
      ∀ (x : UInt64),
        (x.toNat < (views[idx + t]'(geom.lenEq ▸ hOff)).toNat + 88 +
            commitDataRoom (resolved[idx + t]'hOff) ∧
          (views[idx + t]'(geom.lenEq ▸ hOff)).toNat ≤ x.toNat ∨
          ((resolved[idx + t]'hOff).infoPtr.toNat + 16 ≤ x.toNat ∧
            x.toNat < (resolved[idx + t]'hOff).infoPtr.toNat + 24)) →
        commitCpiCalleeWritableGo origMem inv (cpiCalleeAccSpecsOf origMem inv resolved) cs' idx infos
          specsTail curMem x =
        commitOneCpiAccount origMem inv cs'
          (accPtr ACC_MEM_LO (cpiCalleeAccSpecsOf origMem inv resolved) (idx + t)) (infos[t]'ht)
          (commitCpiCalleeWritableGo origMem inv (cpiCalleeAccSpecsOf origMem inv resolved) cs' idx
            (infos.take t) (specsTail.take t) curMem) x := by
  intro idx infos
  induction infos generalizing idx with
  | nil =>
    intro _ _ t ht
    simp at ht
  | cons info0 rest ih =>
    intro specsTail curMem t ht hst hOff hLenI hEqI hNonD
    cases specsTail with
    | nil => simp at hst
    | cons s0 ss =>
      have hs0 : s0.isDup = false := hNonD 0 (Nat.zero_lt_succ _)
      cases t with
      | zero =>
        intro x hxSelf
        unfold commitCpiCalleeWritableGo
        dsimp only
        simp only [hs0, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, List.getElem_cons_zero,
          List.take_zero]
        exact commitCpiCalleeWritableGo_skip geom hOff hxSelf (idx + 1) rest ss _
          (fun u hu => ⟨by
            simp only [List.length_cons] at hLenI
            omega, by
            have h1 := hEqI (u + 1) (Nat.succ_lt_succ hu)
            simpa [Nat.add_assoc, Nat.add_comm 1 u] using h1, Or.inl (by omega)⟩)
          (fun u hu => hNonD (u + 1) (Nat.succ_lt_succ hu))
      | succ t' =>
        have hRec := ih (idx + 1) ss (commitOneCpiAccount origMem inv cs'
          (accPtr ACC_MEM_LO (cpiCalleeAccSpecsOf origMem inv resolved) idx) info0 curMem) t'
          (Nat.lt_of_succ_lt_succ ht) (Nat.lt_of_succ_lt_succ hst) (by omega)
          (by
            simp only [List.length_cons] at hLenI
            omega)
          (fun u hu => by
            have h1 := hEqI (u + 1) (Nat.succ_lt_succ hu)
            simpa [Nat.add_assoc, Nat.add_comm 1 u] using h1)
          (fun u hu => hNonD (u + 1) (Nat.succ_lt_succ hu))
        intro x hxSelf
        unfold commitCpiCalleeWritableGo
        dsimp only
        simp only [hs0, Bool.false_eq_true, ↓reduceIte]
        have hIdx : idx + 1 + t' = idx + (t' + 1) := by omega
        rw [hRec x (by simpa only [hIdx] using hxSelf)]
        simp only [List.take_succ_cons, List.getElem_cons_succ, hs0, Bool.false_eq_true, ↓reduceIte,
          hIdx]

/-- Any byte disjoint from every slot view and every `infoPtr + 16 .. infoPtr + 24` range is
    untouched by `commitCpiCalleeWritableGo`. -/
theorem commitCpiCalleeWritableGo_outside_all {origMem : UInt64 → UInt8} {inv : CpiInvocation}
    {cs' : SvmState} {resolved : List CpiAccountInfo} {views : List AccountView}
    (geom : CpiSlotsGeom resolved views) {x : UInt64}
    (hxOut : ∀ (j : Nat) (hj : j < resolved.length),
      (x.toNat < (views[j]'(geom.lenEq ▸ hj)).toNat ∨
        (views[j]'(geom.lenEq ▸ hj)).toNat + 88 + commitDataRoom (resolved[j]'hj) ≤
          x.toNat) ∧
      (x.toNat < (resolved[j]'hj).infoPtr.toNat + 16 ∨
        (resolved[j]'hj).infoPtr.toNat + 24 ≤ x.toNat)) :
    ∀ (idx : Nat) (rs : List CpiAccountInfo) (ss : List SerializedAccSpec) (cm : UInt64 → UInt8),
      (∀ u (hu : u < rs.length), ∃ (huR : idx + u < resolved.length),
        rs[u]'hu = resolved[idx + u]'huR) →
      (∀ u (hu : u < ss.length), (ss[u]'hu).isDup = false) →
      commitCpiCalleeWritableGo origMem inv (cpiCalleeAccSpecsOf origMem inv resolved) cs' idx rs
        ss cm x = cm x := by
  intro idx rs
  induction rs generalizing idx with
  | nil =>
    intro ss cm _ _
    cases ss
    · rfl
    · rfl
  | cons r0 rs' ih =>
    intro ss cm hRs hSs
    cases ss with
    | nil => rfl
    | cons s0 ss' =>
      obtain ⟨huR, hREq⟩ := hRs 0 (Nat.zero_lt_succ _)
      have hs0 : s0.isDup = false := hSs 0 (Nat.zero_lt_succ _)
      unfold commitCpiCalleeWritableGo
      dsimp only
      simp only [hs0, Bool.false_eq_true, ↓reduceIte]
      rw [ih (idx + 1) ss' _ (fun u hu => by
        obtain ⟨h1, h2⟩ := hRs (u + 1) (Nat.succ_lt_succ hu)
        exact ⟨by omega, by simpa [Nat.add_assoc, Nat.add_comm 1 u] using h2⟩)
        (fun u hu => hSs (u + 1) (Nat.succ_lt_succ hu))]
      have hREq' : r0 = resolved[idx + 0]'huR := by simpa using hREq
      rw [hREq']
      obtain ⟨hOutA, hOutI⟩ := hxOut (idx + 0) huR
      exact commitOne_outside_of_shape (geom.shape (idx + 0) huR) hOutA hOutI

/-! ### 3. Byte-Level Readback, Slot Readback, Read-Only & Outside-View Framing -/

/-- Pointwise 8-byte agreement implies `memReadU64` equality across possibly distinct pointers. -/
theorem memReadU64_eq_of_8bytes_ptrs {m1 m2 : UInt64 → UInt8} {p1 p2 : UInt64}
    (hb : ∀ k : Nat, k < 8 → m1 (p1 + UInt64.ofNat k) = m2 (p2 + UInt64.ofNat k)) :
    memReadU64 m1 p1 = memReadU64 m2 p2 :=
  CpiCommitted.word_eq hb

/-- Pointwise 8-byte agreement implies `memReadU64` equality at the same pointer. -/
theorem memReadU64_eq_of_8bytes {m1 m2 : UInt64 → UInt8} {p : UInt64}
    (hb : ∀ k : Nat, k < 8 → m1 (p + UInt64.ofNat k) = m2 (p + UInt64.ofNat k)) :
    memReadU64 m1 p = memReadU64 m2 p :=
  memReadU64_eq_of_8bytes_ptrs hb

/-- Pointwise 4-byte agreement implies `memReadU32` equality across possibly distinct pointers. -/
theorem memReadU32_eq_of_4bytes_ptrs {m1 m2 : UInt64 → UInt8} {p1 p2 : UInt64}
    (hb : ∀ k : Nat, k < 4 → m1 (p1 + UInt64.ofNat k) = m2 (p2 + UInt64.ofNat k)) :
    memReadU32 m1 p1 = memReadU32 m2 p2 := by
  have h0 : m1 p1 = m2 p2 := by simpa [u64_add_0] using hb 0 (by decide)
  have h1 : m1 (p1 + 1) = m2 (p2 + 1) := hb 1 (by decide)
  have h2 : m1 (p1 + 2) = m2 (p2 + 2) := hb 2 (by decide)
  have h3 : m1 (p1 + 3) = m2 (p2 + 3) := hb 3 (by decide)
  unfold memReadU32
  rw [h0, h1, h2, h3]

/-- Exact readback of `commitCpiCalleeWritable` on any writable non-duplicate slot `i`,
    regardless of account owner. -/
theorem commitCpiCalleeWritable_slot_readback {origMem : UInt64 → UInt8}
    {inv : CpiInvocation} {cs' : SvmState} {resolved : List CpiAccountInfo}
    {views : List AccountView}
    (hRes : resolveCpiInfos origMem inv = some resolved)
    (hNd : (resolved.map (cpiInfoKey origMem)).Nodup)
    (geom : CpiSlotsGeom resolved views)
    {i : Nat} (hi : i < resolved.length)
    (hW : cpiMetaAllowsWrite origMem inv (resolved[i]'hi) = true) :
    let prop := commitCpiCalleeWritable origMem inv cs'
    let specs := cpiCalleeAccSpecs origMem inv
    let slot := accPtr ACC_MEM_LO specs i
    let info := resolved[i]'hi
    memReadU64 prop info.lamportsPtr = cs'.readU64 (slot + ABI.accLamportsOffset) ∧
    memReadU64 prop (info.infoPtr + 16) = cs'.readU64 (slot + ABI.accDataLenOffset) ∧
    memReadU64 prop (info.lamportsPtr + 8) = cs'.readU64 (slot + ABI.accDataLenOffset) ∧
    (∀ k : Nat, k < 32 → prop (info.ownerPtr + UInt64.ofNat k) =
      cs'.mem (slot + ABI.accOwnerOffset + UInt64.ofNat k)) ∧
    (∀ off : Nat, off < commitCopyLen cs' slot info →
      prop (info.dataPtr + UInt64.ofNat off) =
        cs'.mem (AccountView.dataPtr slot + UInt64.ofNat off)) := by
  have hSpecOf : cpiCalleeAccSpecs origMem inv = cpiCalleeAccSpecsOf origMem inv resolved := by
    simp [cpiCalleeAccSpecs, hRes]
  have hLenV := geom.lenEq
  have shI := geom.shape i hi
  have aNW := shI.accNW
  have iHi := shI.infoHi
  have aLo := shI.accLo
  have sLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have h8 : (8 : UInt64).toNat = 8 := rfl
  obtain ⟨owNW, lmNW, lnNW, dtNW, ipNW⟩ := shI.ptrs
  let slot := accPtr ACC_MEM_LO (cpiCalleeAccSpecs origMem inv) i
  let cm := commitCpiCalleeWritableGo origMem inv (cpiCalleeAccSpecsOf origMem inv resolved) cs' 0
    (resolved.take i) ((cpiCalleeAccSpecsOf origMem inv resolved).take i) origMem
  have hCm := commitCpiCalleeWritableGo_at (origMem := origMem) (inv := inv) (cs' := cs') geom
    0 resolved (cpiCalleeAccSpecsOf origMem inv resolved) origMem i hi
    (by
      rw [cpiCalleeAccSpecsOf_length]
      exact hi) (by omega) (by omega)
    (fun u hu => by simp) (fun u hu => specs_nonDup_of_nodup hNd u (by
      rw [cpiCalleeAccSpecsOf_length] at hu
      exact hu))
  have runAt : ∀ (x : UInt64),
      (x.toNat < (views[i]'(by omega)).toNat + 88 + commitDataRoom (resolved[i]'hi) ∧
        (views[i]'(by omega)).toNat ≤ x.toNat ∨
        ((resolved[i]'hi).infoPtr.toNat + 16 ≤ x.toNat ∧
          x.toNat < (resolved[i]'hi).infoPtr.toNat + 24)) →
      commitCpiCalleeWritable origMem inv cs' x =
        commitOneCpiAccount origMem inv cs' slot (resolved[i]'hi) cm x := by
    intro x hxSelf
    unfold commitCpiCalleeWritable
    rw [hRes]
    dsimp only
    simpa [slot, hSpecOf, Nat.zero_add] using hCm x (by simpa using hxSelf)
  have hOneAt : ∀ x,
      commitOneCpiAccount origMem inv cs' slot (resolved[i]'hi) cm x =
      memWriteU64
        (memPatchRange
          (memPatchRange
            (memPatchRange
              (memPatchRange cm cs'.mem (resolved[i]'hi).ownerPtr (slot + ABI.accOwnerOffset) 32)
              cs'.mem ((resolved[i]'hi).infoPtr + 16) (slot + ABI.accDataLenOffset) 8)
            cs'.mem ((resolved[i]'hi).lamportsPtr + 8) (slot + ABI.accDataLenOffset) 8)
          cs'.mem (resolved[i]'hi).dataPtr (AccountView.dataPtr slot) (commitCopyLen cs' slot (resolved[i]'hi)))
        (resolved[i]'hi).lamportsPtr (cs'.readU64 (slot + ABI.accLamportsOffset)) x := by
    intro x
    unfold commitOneCpiAccount
    rw [hW]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hNW : (resolved[i]'hi).lamportsPtr.toNat + 8 ≤ 2 ^ 64 := by omega
    simp only [decide_eq_true hNW, ↓reduceIte]
  have hLamNW : (resolved[i]'hi).lamportsPtr.toNat + 8 ≤ 2 ^ 64 := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hEq := memReadU64_eq_of_8bytes (m1 := commitCpiCalleeWritable origMem inv cs')
      (m2 := memWriteU64
        (memPatchRange
          (memPatchRange
            (memPatchRange
              (memPatchRange cm cs'.mem (resolved[i]'hi).ownerPtr (slot + ABI.accOwnerOffset) 32)
              cs'.mem ((resolved[i]'hi).infoPtr + 16) (slot + ABI.accDataLenOffset) 8)
            cs'.mem ((resolved[i]'hi).lamportsPtr + 8) (slot + ABI.accDataLenOffset) 8)
          cs'.mem (resolved[i]'hi).dataPtr (AccountView.dataPtr slot) (commitCopyLen cs' slot (resolved[i]'hi)))
        (resolved[i]'hi).lamportsPtr (cs'.readU64 (slot + ABI.accLamportsOffset)))
      (p := (resolved[i]'hi).lamportsPtr) (fun k hk => by
        have hK := add_ofNat_eq (b := (resolved[i]'hi).lamportsPtr) (n := 8) (by omega) hk
        rw [runAt _ (Or.inl ⟨by omega, by omega⟩), hOneAt])
    rw [hEq, memReadU64_writeU64_same]
  · refine memReadU64_eq_of_8bytes_ptrs (fun k hk => ?_)
    have hK := add_ofNat_eq (b := (resolved[i]'hi).infoPtr + 16) (n := 8) (by omega) hk
    rw [runAt _ (Or.inr ⟨by omega, by omega⟩), hOneAt]
    have outLam : ¬ inSpan (resolved[i]'hi).lamportsPtr 8
        ((resolved[i]'hi).infoPtr + 16 + UInt64.ofNat k) := fun hx => by
      unfold inSpan at hx
      omega
    have outDat : ¬ inSpanNat (resolved[i]'hi).dataPtr (commitCopyLen cs' slot (resolved[i]'hi))
        ((resolved[i]'hi).infoPtr + 16 + UInt64.ofNat k) := fun hx => by
      unfold inSpanNat at hx
      omega
    have outLen : ¬ inSpanNat ((resolved[i]'hi).lamportsPtr + 8) 8
        ((resolved[i]'hi).infoPtr + 16 + UInt64.ofNat k) := fun hx => by
      unfold inSpanNat at hx
      omega
    rw [memWriteU64_outside _ _ _ _ hLamNW outLam, memPatchRange_outside _ _ _ _ _ _ outDat,
      memPatchRange_outside _ _ _ _ _ _ outLen,
      memPatchRange_inside_of_lt _ _ _ _ 8 k (by omega) hk]
  · refine memReadU64_eq_of_8bytes_ptrs (fun k hk => ?_)
    have hK := add_ofNat_eq (b := (resolved[i]'hi).lamportsPtr + 8) (n := 8) (by omega) hk
    rw [runAt _ (Or.inl ⟨by omega, by omega⟩), hOneAt]
    have outLam : ¬ inSpan (resolved[i]'hi).lamportsPtr 8
        ((resolved[i]'hi).lamportsPtr + 8 + UInt64.ofNat k) := fun hx => by
      unfold inSpan at hx
      omega
    have outDat : ¬ inSpanNat (resolved[i]'hi).dataPtr (commitCopyLen cs' slot (resolved[i]'hi))
        ((resolved[i]'hi).lamportsPtr + 8 + UInt64.ofNat k) := fun hx => by
      unfold inSpanNat at hx
      omega
    rw [memWriteU64_outside _ _ _ _ hLamNW outLam, memPatchRange_outside _ _ _ _ _ _ outDat,
      memPatchRange_inside_of_lt _ _ _ _ 8 k (by omega) hk]
  · intro k hk
    have hK := add_ofNat_eq (b := (resolved[i]'hi).ownerPtr) (n := 32) (by omega) hk
    rw [runAt _ (Or.inl ⟨by omega, by omega⟩), hOneAt]
    have outLam : ¬ inSpan (resolved[i]'hi).lamportsPtr 8
        ((resolved[i]'hi).ownerPtr + UInt64.ofNat k) := fun hx => by
      unfold inSpan at hx
      omega
    have outDat : ¬ inSpanNat (resolved[i]'hi).dataPtr (commitCopyLen cs' slot (resolved[i]'hi))
        ((resolved[i]'hi).ownerPtr + UInt64.ofNat k) := fun hx => by
      unfold inSpanNat at hx
      omega
    have outLen : ¬ inSpanNat ((resolved[i]'hi).lamportsPtr + 8) 8
        ((resolved[i]'hi).ownerPtr + UInt64.ofNat k) := fun hx => by
      unfold inSpanNat at hx
      omega
    have outInf : ¬ inSpanNat ((resolved[i]'hi).infoPtr + 16) 8
        ((resolved[i]'hi).ownerPtr + UInt64.ofNat k) := fun hx => by
      unfold inSpanNat at hx
      omega
    rw [memWriteU64_outside _ _ _ _ hLamNW outLam, memPatchRange_outside _ _ _ _ _ _ outDat,
      memPatchRange_outside _ _ _ _ _ _ outLen, memPatchRange_outside _ _ _ _ _ _ outInf,
      memPatchRange_inside_of_lt _ _ _ _ 32 k (by omega) hk]
  · intro off hoff
    have hCopy : commitCopyLen cs' slot (resolved[i]'hi) ≤ commitDataRoom (resolved[i]'hi) :=
      commitCopyLen_le_room ..
    have hlt : off < commitDataRoom (resolved[i]'hi) := Nat.lt_of_lt_of_le hoff hCopy
    unfold commitDataRoom at aNW hCopy hlt
    have hO := add_ofNat_eq (b := (resolved[i]'hi).dataPtr) (n := commitCopyLen cs' slot (resolved[i]'hi))
      (by omega) hoff
    rw [runAt _ (Or.inl ⟨by unfold commitDataRoom; omega, by omega⟩), hOneAt]
    have outLam : ¬ inSpan (resolved[i]'hi).lamportsPtr 8
        ((resolved[i]'hi).dataPtr + UInt64.ofNat off) := fun hx => by
      unfold inSpan at hx
      omega
    rw [memWriteU64_outside _ _ _ _ hLamNW outLam,
      memPatchRange_inside_of_lt _ _ _ _ (commitCopyLen cs' slot (resolved[i]'hi)) off (by omega) hoff]

/-- Convenience U64 readback at any offset `off` (`off + 8 ≤ dataLen`) inside a writable slot's
    data after `commitCpiCalleeWritable`. -/
theorem commitCpiCalleeWritable_slot_data_u64 {origMem : UInt64 → UInt8}
    {inv : CpiInvocation} {cs' : SvmState} {resolved : List CpiAccountInfo}
    {views : List AccountView}
    (hRes : resolveCpiInfos origMem inv = some resolved)
    (hNd : (resolved.map (cpiInfoKey origMem)).Nodup)
    (geom : CpiSlotsGeom resolved views)
    {i : Nat} (hi : i < resolved.length)
    (hW : cpiMetaAllowsWrite origMem inv (resolved[i]'hi) = true)
    {off : UInt64} (hoff : off.toNat + 8 ≤ (resolved[i]'hi).dataLen.toNat) :
    let prop := commitCpiCalleeWritable origMem inv cs'
    let slot := accPtr ACC_MEM_LO (cpiCalleeAccSpecs origMem inv) i
    let info := resolved[i]'hi
    memReadU64 prop (info.dataPtr + off) = cs'.readU64 (AccountView.dataPtr slot + off) := by
  have hRB := (commitCpiCalleeWritable_slot_readback (cs' := cs') hRes hNd geom hi hW).2.2.2.2
  have shI := geom.shape i hi
  obtain ⟨-, -, -, dtNW, -⟩ := shI.ptrs
  have aNW := shI.accNW
  unfold commitDataRoom at aNW
  refine memReadU64_eq_of_8bytes_ptrs (fun k hk => ?_)
  have h1 : (resolved[i]'hi).dataPtr + off + UInt64.ofNat k =
      (resolved[i]'hi).dataPtr + UInt64.ofNat (off.toNat + k) :=
    ptr_add_ofNat_eq (by omega)
  have h2 : AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs origMem inv) i) + off +
        UInt64.ofNat k =
      AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs origMem inv) i) +
        UInt64.ofNat (off.toNat + k) := by
    rw [u64_add_assoc]
    congr 1
    refine UInt64.toNat_inj.mp ?_
    have hkLt : k < 2 ^ 64 := by omega
    have hsLt : off.toNat + k < 2 ^ 64 := by omega
    simp [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hkLt, Nat.mod_eq_of_lt hsLt]
  rw [h1, h2]
  exact hRB (off.toNat + k)
    (Nat.lt_of_lt_of_le (by omega : off.toNat + k < (resolved[i]'hi).dataLen.toNat)
      (dataLen_le_commitCopyLen _ _ _))

/-- Any read-only slot `i` (`cpiMetaAllowsWrite = false`) is completely untouched by
    `commitCpiCalleeWritable`. -/
theorem commitCpiCalleeWritable_ro_slot {origMem : UInt64 → UInt8}
    {inv : CpiInvocation} {cs' : SvmState} {resolved : List CpiAccountInfo}
    {views : List AccountView}
    (hRes : resolveCpiInfos origMem inv = some resolved)
    (hNd : (resolved.map (cpiInfoKey origMem)).Nodup)
    (geom : CpiSlotsGeom resolved views)
    {i : Nat} (hi : i < resolved.length)
    (hRO : cpiMetaAllowsWrite origMem inv (resolved[i]'hi) = false)
    (x : UInt64)
    (hx : x.toNat < (views[i]'(geom.lenEq ▸ hi)).toNat + 88 +
        commitDataRoom (resolved[i]'hi) ∧
      (views[i]'(geom.lenEq ▸ hi)).toNat ≤ x.toNat) :
    commitCpiCalleeWritable origMem inv cs' x = origMem x := by
  unfold commitCpiCalleeWritable
  rw [hRes]
  dsimp only
  exact commitCpiCalleeWritableGo_skip geom hi (Or.inl hx) 0 resolved
    (cpiCalleeAccSpecsOf origMem inv resolved) origMem
    (fun u hu => ⟨by omega, by simp, by
      by_cases hEq : u = i
      · subst hEq
        exact Or.inr (by simpa using hRO)
      · exact Or.inl (by omega)⟩)
    (fun u hu => specs_nonDup_of_nodup hNd u (by
      rw [cpiCalleeAccSpecsOf_length] at hu
      exact hu))

/-- Any memory byte disjoint from every CPI account view and every `infoPtr + 16 .. infoPtr + 24`
    range is completely untouched by `commitCpiCalleeWritable`. -/
theorem commitCpiCalleeWritable_outside_views {origMem : UInt64 → UInt8}
    {inv : CpiInvocation} {cs' : SvmState} {resolved : List CpiAccountInfo}
    {views : List AccountView}
    (hRes : resolveCpiInfos origMem inv = some resolved)
    (hNd : (resolved.map (cpiInfoKey origMem)).Nodup)
    (geom : CpiSlotsGeom resolved views)
    {x : UInt64}
    (hxOut : ∀ (j : Nat) (hj : j < resolved.length),
      (x.toNat < (views[j]'(geom.lenEq ▸ hj)).toNat ∨
        (views[j]'(geom.lenEq ▸ hj)).toNat + 88 + commitDataRoom (resolved[j]'hj) ≤
          x.toNat) ∧
      (x.toNat < (resolved[j]'hj).infoPtr.toNat + 16 ∨
        (resolved[j]'hj).infoPtr.toNat + 24 ≤ x.toNat)) :
    commitCpiCalleeWritable origMem inv cs' x = origMem x := by
  unfold commitCpiCalleeWritable
  rw [hRes]
  dsimp only
  exact commitCpiCalleeWritableGo_outside_all geom hxOut 0 resolved
    (cpiCalleeAccSpecsOf origMem inv resolved) origMem
    (fun u hu => ⟨by omega, by simp⟩)
    (fun u hu => specs_nonDup_of_nodup hNd u (by
      rw [cpiCalleeAccSpecsOf_length] at hu
      exact hu))

/-! ### 4. Agave Post-CPI Validation & One-Shot Commit Discharge -/

/-- Reflexivity of `memEqRangeBool`. -/
theorem memEqRangeBool_refl (m : UInt64 → UInt8) (p : UInt64) (len : Nat) :
    memEqRangeBool m m p len = true := by
  induction len generalizing p with
  | zero => rfl
  | succ n ih =>
    unfold memEqRangeBool
    simp [ih (p + 1)]

/-- Reflexivity of `cpiDirectDiffValid` whenever every slot's `data_len` has room for
    `MAX_PERMITTED_DATA_INCREASE`. -/
theorem cpiDirectDiffValid_refl (m : UInt64 → UInt8) (progId : List UInt8)
    (slots : List (UInt64 × Bool))
    (hLen : ∀ sl ∈ slots,
      (memReadU64 m (sl.1 + 80)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64) :
    cpiDirectDiffValid m m progId slots = true := by
  unfold cpiDirectDiffValid
  rw [List.all_eq_true]
  intro sl hMem
  have hL := hLen sl hMem
  have hLe : memReadU64 m (sl.1 + 80) ≤
      memReadU64 m (sl.1 + 80) + MAX_PERMITTED_DATA_INCREASE := by
    refine UInt64.le_iff_toNat_le.mpr ?_
    rw [u64_add_toNat_noWrap (by omega)]
    omega
  cases sl.2
  · simp [memEqRangeBool_refl]
  · simp [memEqRangeBool_refl, decide_eq_true hLe]

/-- Pointwise lamports preservation on writable CPI infos preserves `cpiLamportsSumDedup`. -/
theorem cpiLamportsSumDedup_eq_of_pointwise {origMem prop : UInt64 → UInt8}
    {inv : CpiInvocation} (l : List CpiAccountInfo)
    (hLam : ∀ info ∈ l, cpiMetaAllowsWrite origMem inv info = true →
      memReadU64 prop info.lamportsPtr = memReadU64 origMem info.lamportsPtr) :
    cpiLamportsSumDedup origMem prop inv prop l =
      cpiLamportsSumDedup origMem prop inv origMem l := by
  induction l with
  | nil => rfl
  | cons info rest ih =>
    unfold cpiLamportsSumDedup
    cases hW : cpiMetaAllowsWrite origMem inv info
    · simp only [Bool.not_false, ↓reduceIte]
      exact ih (fun x hx hw => hLam x (List.mem_cons_of_mem _ hx) hw)
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      split
      · exact ih (fun x hx hw => hLam x (List.mem_cons_of_mem _ hx) hw)
      · rw [hLam info List.mem_cons_self hW,
          ih (fun x hx hw => hLam x (List.mem_cons_of_mem _ hx) hw)]

/-- Balanced lamport transfer pair conservation for `cpiLamportsSumDedup`:
    if writable slot pointer `srcPtr` is debited by `delta`, distinct writable slot pointer
    `dstPtr` is credited by `delta`, both appear as writable entries in `l`, and every other
    writable entry's lamports are unchanged, then `cpiLamportsSumDedup` is preserved exactly. -/
theorem cpiLamportsSumDedup_eq_of_transfer {origMem prop : UInt64 → UInt8}
    {inv : CpiInvocation} (l : List CpiAccountInfo) {srcPtr dstPtr : UInt64} {delta : Nat}
    (hNe : srcPtr ≠ dstPtr)
    (hSrcMem : ∃ info ∈ l, cpiMetaAllowsWrite origMem inv info = true ∧ info.lamportsPtr = srcPtr)
    (hDstMem : ∃ info ∈ l, cpiMetaAllowsWrite origMem inv info = true ∧ info.lamportsPtr = dstPtr)
    (hDebit : (memReadU64 prop srcPtr).toNat + delta = (memReadU64 origMem srcPtr).toNat)
    (hCredit : (memReadU64 prop dstPtr).toNat = (memReadU64 origMem dstPtr).toNat + delta)
    (hOther : ∀ info ∈ l, cpiMetaAllowsWrite origMem inv info = true →
      info.lamportsPtr ≠ srcPtr → info.lamportsPtr ≠ dstPtr →
      memReadU64 prop info.lamportsPtr = memReadU64 origMem info.lamportsPtr) :
    cpiLamportsSumDedup origMem prop inv prop l =
      cpiLamportsSumDedup origMem prop inv origMem l := by
  let hasPtr : UInt64 → List CpiAccountInfo → Bool := fun p xs =>
    xs.any (fun j => cpiMetaAllowsWrite origMem inv j && j.lamportsPtr == p)
  have hAux : ∀ xs : List CpiAccountInfo,
      (∀ info ∈ xs, cpiMetaAllowsWrite origMem inv info = true →
        info.lamportsPtr ≠ srcPtr → info.lamportsPtr ≠ dstPtr →
        memReadU64 prop info.lamportsPtr = memReadU64 origMem info.lamportsPtr) →
      cpiLamportsSumDedup origMem prop inv prop xs + (if hasPtr srcPtr xs then delta else 0) =
        cpiLamportsSumDedup origMem prop inv origMem xs +
          (if hasPtr dstPtr xs then delta else 0) := by
    intro xs
    induction xs with
    | nil =>
      intro _
      simp [cpiLamportsSumDedup, hasPtr]
    | cons info rest ih =>
      intro hOth
      have hIh := ih (fun x hx hw hs hd => hOth x (List.mem_cons_of_mem _ hx) hw hs hd)
      unfold cpiLamportsSumDedup
      cases hW : cpiMetaAllowsWrite origMem inv info
      · simp only [Bool.not_false, ↓reduceIte]
        have hS : hasPtr srcPtr (info :: rest) = hasPtr srcPtr rest := by simp [hasPtr, hW]
        have hD : hasPtr dstPtr (info :: rest) = hasPtr dstPtr rest := by simp [hasPtr, hW]
        rw [hS, hD]
        exact hIh
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases hDup : rest.any (fun j =>
            cpiMetaAllowsWrite origMem inv j && j.lamportsPtr == info.lamportsPtr)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hEqS : info.lamportsPtr = srcPtr
          · have hNeD : info.lamportsPtr ≠ dstPtr := hEqS ▸ hNe
            have hSrest : hasPtr srcPtr rest = false := by simpa [hasPtr, hEqS] using hDup
            have hScons : hasPtr srcPtr (info :: rest) = true := by simp [hasPtr, hW, hEqS]
            have hDcons : hasPtr dstPtr (info :: rest) = hasPtr dstPtr rest := by
              simp [hasPtr, hW, hNeD]
            rw [hScons, hDcons, hEqS]
            rw [hSrest] at hIh
            simp only [↓reduceIte, Bool.false_eq_true] at hIh ⊢
            omega
          · by_cases hEqD : info.lamportsPtr = dstPtr
            · have hDrest : hasPtr dstPtr rest = false := by simpa [hasPtr, hEqD] using hDup
              have hDcons : hasPtr dstPtr (info :: rest) = true := by simp [hasPtr, hW, hEqD]
              have hScons : hasPtr srcPtr (info :: rest) = hasPtr srcPtr rest := by
                simp [hasPtr, hW, hEqS]
              rw [hScons, hDcons, hEqD]
              rw [hDrest] at hIh
              simp only [↓reduceIte, Bool.false_eq_true] at hIh ⊢
              omega
            · have hScons : hasPtr srcPtr (info :: rest) = hasPtr srcPtr rest := by
                simp [hasPtr, hW, hEqS]
              have hDcons : hasPtr dstPtr (info :: rest) = hasPtr dstPtr rest := by
                simp [hasPtr, hW, hEqD]
              have hEqLam := hOth info List.mem_cons_self hW hEqS hEqD
              rw [hScons, hDcons, hEqLam]
              omega
        · simp only [↓reduceIte]
          have hS : hasPtr srcPtr (info :: rest) = hasPtr srcPtr rest := by
            by_cases hEq : info.lamportsPtr = srcPtr
            · have hR : hasPtr srcPtr rest = true := by simpa [hasPtr, hEq] using hDup
              simp [hasPtr, hW, hEq, hR]
            · simp [hasPtr, hW, hEq]
          have hD : hasPtr dstPtr (info :: rest) = hasPtr dstPtr rest := by
            by_cases hEq : info.lamportsPtr = dstPtr
            · have hR : hasPtr dstPtr rest = true := by simpa [hasPtr, hEq] using hDup
              simp [hasPtr, hW, hEq, hR]
            · simp [hasPtr, hW, hEq]
          rw [hS, hD]
          exact hIh
  have hHasS : hasPtr srcPtr l = true := by
    obtain ⟨info, hMem, hW, hPtr⟩ := hSrcMem
    exact List.any_eq_true.mpr ⟨info, hMem, by simp [hW, hPtr]⟩
  have hHasD : hasPtr dstPtr l = true := by
    obtain ⟨info, hMem, hW, hPtr⟩ := hDstMem
    exact List.any_eq_true.mpr ⟨info, hMem, by simp [hW, hPtr]⟩
  have hMain := hAux l hOther
  rw [hHasS, hHasD] at hMain
  simp only [↓reduceIte] at hMain
  omega

/-- Pointwise data-length preservation on writable CPI infos yields zero `cpiTotalDataIncrease`. -/
theorem cpiTotalDataIncrease_eq_zero_of_pointwise {origMem prop : UInt64 → UInt8}
    {inv : CpiInvocation} (l : List CpiAccountInfo)
    (hLen : ∀ info ∈ l, cpiMetaAllowsWrite origMem inv info = true →
      memReadU64 prop (info.infoPtr + 16) = info.dataLen) :
    cpiTotalDataIncrease origMem prop inv l = 0 := by
  induction l with
  | nil => rfl
  | cons info rest ih =>
    unfold cpiTotalDataIncrease
    rw [ih (fun x hx hw => hLen x (List.mem_cons_of_mem _ hx) hw), UInt64.add_zero]
    cases hW : cpiMetaAllowsWrite origMem inv info
    · simp
    · simp [hLen info List.mem_cons_self hW]

/-- Canonical fast-path discharge of all three Agave runtime post-CPI commit checks
    (`cpiDataLensValid`, `cpiCommittedWritebackOk`, and `cpiTotalDataIncrease = 0`) when
    `inv.infos = resolved` and the linked callee preserves lamports pointwise, preserves data
    lengths with zero growth, and preserves owners on writable slots.
    For reordered/extra `inv.infos`, lamport-conserving transfers, or bounded data-length growth
    within a transaction allocation budget, use `agave_commit_checks_ok_general`. -/
theorem agave_commit_checks_ok {origMem : UInt64 → UInt8}
    {inv : CpiInvocation} {cs' : SvmState} {resolved : List CpiAccountInfo}
    {views : List AccountView}
    (hRes : resolveCpiInfos origMem inv = some resolved)
    (hInvInfos : inv.infos = resolved)
    (hNd : (resolved.map (cpiInfoKey origMem)).Nodup)
    (geom : CpiSlotsGeom resolved views)
    (hOrigLen : ∀ i (hi : i < resolved.length),
      (resolved[i]'hi).dataLen = memReadU64 origMem ((resolved[i]'hi).lamportsPtr + 8) ∧
      (resolved[i]'hi).dataLen ≤ MAX_ACCOUNT_DATA_LEN)
    (hUnch : ∀ i (hi : i < resolved.length),
      cpiMetaAllowsWrite origMem inv (resolved[i]'hi) = true →
      let slot := accPtr ACC_MEM_LO (cpiCalleeAccSpecs origMem inv) i
      cs'.readU64 (slot + ABI.accLamportsOffset) = memReadU64 origMem (resolved[i]'hi).lamportsPtr ∧
      cs'.readU64 (slot + ABI.accDataLenOffset) = (resolved[i]'hi).dataLen ∧
      (∀ k : Nat, k < 32 → cs'.mem (slot + ABI.accOwnerOffset + UInt64.ofNat k) =
        origMem ((resolved[i]'hi).ownerPtr + UInt64.ofNat k))) :
    let prop := commitCpiCalleeWritable origMem inv cs'
    cpiDataLensValid origMem prop inv inv.infos = true ∧
    cpiCommittedWritebackOk origMem prop inv = true ∧
    cpiTotalDataIncrease origMem prop inv inv.infos = 0 := by
  have hInfoPt : ∀ info ∈ inv.infos, cpiMetaAllowsWrite origMem inv info = true →
      memReadU64 (commitCpiCalleeWritable origMem inv cs') info.lamportsPtr =
        memReadU64 origMem info.lamportsPtr ∧
      memReadU64 (commitCpiCalleeWritable origMem inv cs') (info.infoPtr + 16) = info.dataLen ∧
      memReadU64 (commitCpiCalleeWritable origMem inv cs') (info.lamportsPtr + 8) = info.dataLen ∧
      (∀ k : Nat, k < 32 → commitCpiCalleeWritable origMem inv cs' (info.ownerPtr + UInt64.ofNat k) =
        origMem (info.ownerPtr + UInt64.ofNat k)) ∧
      info.dataLen = memReadU64 origMem (info.lamportsPtr + 8) ∧
      info.dataLen ≤ MAX_ACCOUNT_DATA_LEN := by
    intro info hMem hW
    rw [hInvInfos] at hMem
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hMem
    obtain ⟨rb1, rb2, rb3, rb4, -⟩ :=
      commitCpiCalleeWritable_slot_readback hRes hNd geom hi hW
    obtain ⟨u1, u2, u3⟩ := hUnch i hi hW
    obtain ⟨e, f⟩ := hOrigLen i hi
    exact ⟨rb1.trans u1, rb2.trans u2, rb3.trans u2, fun k hk => (rb4 k hk).trans (u3 k hk), e, f⟩
  refine ⟨?_, ?_, ?_⟩
  · unfold cpiDataLensValid
    rw [List.all_eq_true]
    intro info hMem
    have len : info.dataLen = memReadU64 origMem (info.lamportsPtr + 8) := by
      rw [hInvInfos] at hMem
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hMem
      exact (hOrigLen i hi).1
    cases hW : cpiMetaAllowsWrite origMem inv info
    · simp [← len]
    · obtain ⟨-, r2, r3, -, r5, r6⟩ := hInfoPt info hMem hW
      have kept : cpiGrowthOk inv info info.dataLen = true := by simp [cpiGrowthOk]
      cases memEq32 origMem info.ownerPtr inv.progKeyPtr
      · simp [r2, r3, kept, ← r5]
      · simp [r2, r3, kept, ← r5, decide_eq_true r6]
  · unfold cpiCommittedWritebackOk
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
    refine ⟨(cpiLamportsSumDedup_eq_of_pointwise (cpiActiveInfos origMem inv)
      (fun info hMem hW => (hInfoPt info (cpiActiveInfos_mem hMem) hW).1)).symm, ?_⟩
    intro info hMem
    cases hW : cpiMetaAllowsWrite origMem inv info
    · simp
    · obtain ⟨-, -, -, r4, -⟩ := hInfoPt info (cpiActiveInfos_mem hMem) hW
      have hWord : ∀ off : UInt64, off.toNat + 8 ≤ 32 →
          memReadU64 (commitCpiCalleeWritable origMem inv cs') (info.ownerPtr + off) =
            memReadU64 origMem (info.ownerPtr + off) := fun off hoff =>
        memReadU64_eq_of_8bytes fun k hk => by
          rw [u64_add_assoc info.ownerPtr off (UInt64.ofNat k)]
          have hSum : off + UInt64.ofNat k = UInt64.ofNat (off.toNat + k) :=
            UInt64.toNat_inj.mp (by
              simp [UInt64.toNat_add, UInt64.toNat_ofNat',
                Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega : off.toNat + k < 2 ^ 64)])
          rw [hSum]
          exact r4 (off.toNat + k) (by omega)
      have h0 : memReadU64 (commitCpiCalleeWritable origMem inv cs') info.ownerPtr =
          memReadU64 origMem info.ownerPtr := by simpa [u64_add_0] using hWord 0 (by decide)
      simp [memEq32Across, h0, hWord 8 (by decide), hWord 16 (by decide), hWord 24 (by decide)]
  · exact cpiTotalDataIncrease_eq_zero_of_pointwise inv.infos
      (fun info hMem hW => (hInfoPt info hMem hW).2.1)

/-- Upper bound on `cpiTotalDataIncrease` from per-info data-growth bounds (in `Nat`),
    provided the sum of per-info bounds fits in `UInt64`. -/
theorem cpiTotalDataIncrease_toNat_le {origMem prop : UInt64 → UInt8}
    {inv : CpiInvocation} (l : List CpiAccountInfo) (cap : CpiAccountInfo → Nat)
    (hCap : ∀ info ∈ l,
      cpiMetaAllowsWrite origMem inv info = true →
      memEq32 origMem info.ownerPtr inv.progKeyPtr = true →
      (memReadU64 prop (info.infoPtr + 16)).toNat ≤ info.dataLen.toNat + cap info)
    (hFit : (l.map cap).sum < 2 ^ 64) :
    (cpiTotalDataIncrease origMem prop inv l).toNat ≤ (l.map cap).sum := by
  induction l with
  | nil => simp [cpiTotalDataIncrease]
  | cons info rest ih =>
    simp only [List.map_cons, List.sum_cons] at hFit ⊢
    unfold cpiTotalDataIncrease
    have hRec := ih (fun x hx hw ho => hCap x (List.mem_cons_of_mem _ hx) hw ho) (by omega)
    let inc : UInt64 :=
      if !cpiMetaAllowsWrite origMem inv info || !memEq32 origMem info.ownerPtr inv.progKeyPtr then 0
      else
        let newLen := memReadU64 prop (info.infoPtr + 16)
        if newLen > info.dataLen then
          let delta := newLen - info.dataLen
          if delta ≤ MAX_PERMITTED_DATA_INCREASE then delta else MAX_PERMITTED_DATA_INCREASE
        else 0
    have hIncLe : inc.toNat ≤ cap info := by
      dsimp only [inc]
      cases hW : cpiMetaAllowsWrite origMem inv info
      · simp
      · cases hO : memEq32 origMem info.ownerPtr inv.progKeyPtr
        · simp
        · simp only [Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
          by_cases hGt : memReadU64 prop (info.infoPtr + 16) > info.dataLen
          · simp only [hGt, ↓reduceIte]
            have hBound := hCap info List.mem_cons_self hW hO
            have hLt : info.dataLen.toNat < (memReadU64 prop (info.infoPtr + 16)).toNat :=
              UInt64.lt_iff_toNat_lt.mp hGt
            have hSub : (memReadU64 prop (info.infoPtr + 16) - info.dataLen).toNat =
                (memReadU64 prop (info.infoPtr + 16)).toNat - info.dataLen.toNat :=
              u64_sub_toNat_noWrap (Nat.le_of_lt hLt)
            by_cases hM : memReadU64 prop (info.infoPtr + 16) - info.dataLen ≤
                MAX_PERMITTED_DATA_INCREASE
            · simp only [hM, ↓reduceIte]
              omega
            · simp only [hM, ↓reduceIte]
              have hMgt : MAX_PERMITTED_DATA_INCREASE.toNat <
                  (memReadU64 prop (info.infoPtr + 16) - info.dataLen).toNat :=
                Nat.lt_of_not_le fun hle => hM (UInt64.le_iff_toNat_le.mpr hle)
              omega
          · simp only [hGt, ↓reduceIte, UInt64.toNat_zero, Nat.zero_le]
    have hAdd : (inc + cpiTotalDataIncrease origMem prop inv rest).toNat =
        inc.toNat + (cpiTotalDataIncrease origMem prop inv rest).toNat :=
      u64_add_toNat_noWrap (by omega)
    change (inc + cpiTotalDataIncrease origMem prop inv rest).toNat ≤ _
    omega

/-- Generalized Agave post-CPI commit check discharge bound directly to runtime state `s` and
    `sysInvokeSignedC`'s exact 20 MiB transaction allocation guard (`s.txDataAllocated` +
    `MAX_TX_DATA_ALLOC`), supporting:
    1. Arbitrary reordered or extra `inv.infos` (resolved via slot lookup or untouched in `prop`),
    2. General lamport conservation (`cpiLamportsSumDedup` sum equality, allowing cross-account
       lamport transfers via `cpiLamportsSumDedup_eq_of_transfer`),
    3. Bounded callee-owned data-length growth (`≤ info.dataLen + MAX_PERMITTED_DATA_INCREASE`
       and `≤ MAX_ACCOUNT_DATA_LEN`) within Agave's `MAX_TX_DATA_ALLOC` guard. -/
theorem agave_commit_checks_ok_general {s : SvmState}
    {inv : CpiInvocation} {cs' : SvmState} {resolved : List CpiAccountInfo}
    {views : List AccountView} {growthCap : CpiAccountInfo → Nat}
    (hRes : resolveCpiInfos s.mem inv = some resolved)
    (hNd : (resolved.map (cpiInfoKey s.mem)).Nodup)
    (geom : CpiSlotsGeom resolved views)
    (hLen : ∀ info ∈ inv.infos,
      info.dataLen = memReadU64 s.mem (info.lamportsPtr + 8))
    (hLamSum :
      let prop := commitCpiCalleeWritable s.mem inv cs'
      cpiLamportsSumDedup s.mem prop inv prop (cpiActiveInfos s.mem inv) =
        cpiLamportsSumDedup s.mem prop inv s.mem (cpiActiveInfos s.mem inv))
    (hSlot : ∀ info ∈ inv.infos, cpiMetaAllowsWrite s.mem inv info = true →
      let prop := commitCpiCalleeWritable s.mem inv cs'
      (∃ (i : Nat) (hi : i < resolved.length), resolved[i]'hi = info ∧
        (memEq32 s.mem info.ownerPtr inv.progKeyPtr = true →
          let slot := accPtr ACC_MEM_LO (cpiCalleeAccSpecs s.mem inv) i
          let newLen := cs'.readU64 (slot + ABI.accDataLenOffset)
          info.dataLen = memReadU64 s.mem (info.lamportsPtr + 8) ∧
          info.dataLen ≤ MAX_ACCOUNT_DATA_LEN ∧
          newLen.toNat ≤ info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat ∧
          newLen.toNat ≤ info.dataLen.toNat + growthCap info ∧
          newLen ≤ MAX_ACCOUNT_DATA_LEN) ∧
        (((info.dataLen == 0 ||
            memEq32 prop info.ownerPtr inv.progKeyPtr ||
            memEq32 s.mem info.ownerPtr inv.progKeyPtr) = true) ∨
          (∀ k : Nat, k < 32 →
            cs'.mem (accPtr ACC_MEM_LO (cpiCalleeAccSpecs s.mem inv) i +
              ABI.accOwnerOffset + UInt64.ofNat k) =
            s.mem (info.ownerPtr + UInt64.ofNat k)))) ∨
      (memReadU64 prop (info.infoPtr + 16) = memReadU64 prop (info.lamportsPtr + 8) ∧
        (memEq32 s.mem info.ownerPtr inv.progKeyPtr = true →
          info.dataLen = memReadU64 s.mem (info.lamportsPtr + 8) ∧
          info.dataLen ≤ MAX_ACCOUNT_DATA_LEN ∧
          (memReadU64 prop (info.infoPtr + 16)).toNat ≤
            info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat ∧
          (memReadU64 prop (info.infoPtr + 16)).toNat ≤ info.dataLen.toNat + growthCap info ∧
          memReadU64 prop (info.infoPtr + 16) ≤ MAX_ACCOUNT_DATA_LEN) ∧
        (info.dataLen == 0 ||
          memEq32 prop info.ownerPtr inv.progKeyPtr ||
          memEq32 s.mem info.ownerPtr inv.progKeyPtr ||
          memEq32Across prop s.mem info.ownerPtr info.ownerPtr) = true))
    (hBudget : s.txDataAllocated.toNat + (inv.infos.map growthCap).sum ≤
      MAX_TX_DATA_ALLOC.toNat)
    (hGrow : ∀ info ∈ inv.infos, cpiMetaAllowsWrite s.mem inv info = true →
      cpiGrowthOk inv info
        (memReadU64 (commitCpiCalleeWritable s.mem inv cs') (info.infoPtr + 16)) = true) :
    let prop := commitCpiCalleeWritable s.mem inv cs'
    let newTxAlloc := s.txDataAllocated + cpiTotalDataIncrease s.mem prop inv inv.infos
    cpiDataLensValid s.mem prop inv inv.infos = true ∧
    cpiCommittedWritebackOk s.mem prop inv = true ∧
    (newTxAlloc < s.txDataAllocated || newTxAlloc > MAX_TX_DATA_ALLOC) = false := by
  dsimp only
  have hCapBound : ∀ info ∈ inv.infos,
      cpiMetaAllowsWrite s.mem inv info = true →
      memEq32 s.mem info.ownerPtr inv.progKeyPtr = true →
      info.dataLen = memReadU64 s.mem (info.lamportsPtr + 8) ∧
      info.dataLen ≤ MAX_ACCOUNT_DATA_LEN ∧
      memReadU64 (commitCpiCalleeWritable s.mem inv cs') (info.infoPtr + 16) =
        memReadU64 (commitCpiCalleeWritable s.mem inv cs') (info.lamportsPtr + 8) ∧
      (memReadU64 (commitCpiCalleeWritable s.mem inv cs') (info.infoPtr + 16)).toNat ≤
        info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat ∧
      (memReadU64 (commitCpiCalleeWritable s.mem inv cs') (info.infoPtr + 16)).toNat ≤
        info.dataLen.toNat + growthCap info ∧
      memReadU64 (commitCpiCalleeWritable s.mem inv cs') (info.infoPtr + 16) ≤
        MAX_ACCOUNT_DATA_LEN := by
    intro info hMem hW hOwn
    rcases hSlot info hMem hW with ⟨i, hi, rfl, hLenInfo, -⟩ | ⟨same, own, -⟩
    · obtain ⟨-, rb2, rb3, -, -⟩ := commitCpiCalleeWritable_slot_readback hRes hNd geom hi hW
      obtain ⟨e1, e2, e3, e4, e5⟩ := hLenInfo hOwn
      refine ⟨e1, e2, rb2.trans rb3.symm, ?_, ?_, ?_⟩
      · rw [rb2]
        exact e3
      · rw [rb2]
        exact e4
      · rw [rb2]
        exact e5
    · obtain ⟨e1, e2, e4, e5, e6⟩ := own hOwn
      exact ⟨e1, e2, same, e4, e5, e6⟩
  refine ⟨?_, ?_, ?_⟩
  · unfold cpiDataLensValid
    rw [List.all_eq_true]
    intro info hMem
    cases hW : cpiMetaAllowsWrite s.mem inv info
    · simp [← hLen info hMem]
    · have grows := hGrow info hMem hW
      cases hO : memEq32 s.mem info.ownerPtr inv.progKeyPtr
      · have cells : memReadU64 (commitCpiCalleeWritable s.mem inv cs') (info.infoPtr + 16) =
            memReadU64 (commitCpiCalleeWritable s.mem inv cs') (info.lamportsPtr + 8) := by
          rcases hSlot info hMem hW with ⟨i, hi, rfl, -, -⟩ | ⟨same, -⟩
          · obtain ⟨-, rb2, rb3, -, -⟩ := commitCpiCalleeWritable_slot_readback hRes hNd geom hi hW
            exact rb2.trans rb3.symm
          · exact same
        rw [cells] at grows ⊢
        simp [grows, ← hLen info hMem]
      · obtain ⟨e1, e2, e3, e4, -, e6⟩ := hCapBound info hMem hW hO
        simp only [grows, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
        exact ⟨e1, ⟨⟨e2, e3⟩, e4⟩, e6⟩
  · unfold cpiCommittedWritebackOk
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
    refine ⟨hLamSum.symm, ?_⟩
    intro info hMem
    cases hW : cpiMetaAllowsWrite s.mem inv info
    · simp
    · simp only [Bool.not_true, Bool.false_or]
      rcases hSlot info (cpiActiveInfos_mem hMem) hW with ⟨i, hi, rfl, -, hOwnOk⟩ | ⟨-, -, hExtOwn⟩
      · rcases hOwnOk with hRest | hBytes
        · simp [hRest]
        · obtain ⟨-, -, -, rb4, -⟩ := commitCpiCalleeWritable_slot_readback hRes hNd geom hi hW
          have hWord : ∀ off : UInt64, off.toNat + 8 ≤ 32 →
              memReadU64 (commitCpiCalleeWritable s.mem inv cs')
                ((resolved[i]'hi).ownerPtr + off) =
                memReadU64 s.mem ((resolved[i]'hi).ownerPtr + off) := fun off hoff =>
            memReadU64_eq_of_8bytes fun k hk => by
              rw [u64_add_assoc (resolved[i]'hi).ownerPtr off (UInt64.ofNat k)]
              have hSum : off + UInt64.ofNat k = UInt64.ofNat (off.toNat + k) :=
                UInt64.toNat_inj.mp (by
                  simp [UInt64.toNat_add, UInt64.toNat_ofNat',
                    Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
                    Nat.mod_eq_of_lt (by omega : off.toNat + k < 2 ^ 64)])
              rw [hSum]
              exact (rb4 (off.toNat + k) (by omega)).trans (hBytes (off.toNat + k) (by omega))
          have h0 : memReadU64 (commitCpiCalleeWritable s.mem inv cs') (resolved[i]'hi).ownerPtr =
              memReadU64 s.mem (resolved[i]'hi).ownerPtr := by
            simpa [u64_add_0] using hWord 0 (by decide)
          simp [memEq32Across, h0, hWord 8 (by decide), hWord 16 (by decide), hWord 24 (by decide)]
      · exact hExtOwn
  · have hMax : MAX_TX_DATA_ALLOC.toNat < 2 ^ 64 := MAX_TX_DATA_ALLOC.toNat_lt
    have hFit : (inv.infos.map growthCap).sum < 2 ^ 64 := by omega
    have hInc := cpiTotalDataIncrease_toNat_le inv.infos growthCap
      (fun info hMem hW hO => (hCapBound info hMem hW hO).2.2.2.2.1) hFit
    have hAdd : (s.txDataAllocated +
        cpiTotalDataIncrease s.mem (commitCpiCalleeWritable s.mem inv cs') inv inv.infos).toNat =
        s.txDataAllocated.toNat +
          (cpiTotalDataIncrease s.mem (commitCpiCalleeWritable s.mem inv cs') inv inv.infos).toNat :=
      u64_add_toNat_noWrap (by omega)
    have hNotLt : ¬ (s.txDataAllocated +
        cpiTotalDataIncrease s.mem (commitCpiCalleeWritable s.mem inv cs') inv inv.infos <
        s.txDataAllocated) := by
      intro hlt
      have := UInt64.lt_iff_toNat_lt.mp hlt
      omega
    have hNotGt : ¬ (s.txDataAllocated +
        cpiTotalDataIncrease s.mem (commitCpiCalleeWritable s.mem inv cs') inv inv.infos >
        MAX_TX_DATA_ALLOC) := by
      intro hgt
      have := UInt64.lt_iff_toNat_lt.mp hgt
      omega
    simp [hNotLt, hNotGt]

end LeanSVM.Verify.CpiCommitAuto

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.CpiCommitAuto."
