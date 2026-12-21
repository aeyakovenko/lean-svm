import LeanSVM.Verify.Token2022Cpi
import LeanSVM.Verify.DslFootprintFrame
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.DslCpiPolicyFrame

Deliverable for `lean-svm#150` addendum — Tight Token-2022 Non-Escalation CPI Footprint Frame
(`token2022CpiIsolated`) & `SvmState`-Level `CpiPolicyAgave` Non-Callee Lamport Monotonicity
(`ForeignLamLe`) with actual `sysInvokeSignedC` CPI writeback bridge:
1. **`SvmState`-Level `ForeignLamLe` & Actual CPI Writeback Bridge**:
   - `ForeignLamLe s sPost lamPtr`: `(s.readU64 lamPtr).toNat ≤ (sPost.readU64 lamPtr).toNat`.
   - `cpiPolicyAgave_foreignLamLe`, `cpiPolicyAgave_foreignLamLe_after_prep` (proposed-memory level).
   - `cpiWriteback_credit_word`: public actual-writeback lamport-credit transport matching
     `Runtime.lean` `sysInvokeSignedC` (`windows.any (·.contains a)` / `cpiAddrWritable`).
   - `cpiPolicyAgave_writeback_foreignLamLe`, `sysInvokeSignedC_foreignLamLe`: end-to-end
     `CpiPolicyAgave → ForeignLamLe` across actual `sysInvokeSignedC` writeback (both active
     writable non-callee-owned accounts and read-only / inactive accounts).
2. **Tight Token-2022 Non-Escalation CPI Footprint Frame (`token2022CpiIsolated`)**:
   - Derived directly from `cpiPolicyAgaveToken2022_agree`, `Token2022Cpi.exec_finish`,
     `Token2022Cpi.patches_metadata`, and `Token2022Cpi.safePatch` (NOT weakened via `.toAgave`):
     - **Original-length writable Token-2022 data ONLY** (`inSpanNat i.dataPtr i.dataLen.toNat` —
       ZERO realloc growth, ZERO lamport writes, ZERO owner/key/dataLen mutations).
     - **`Token2022Cpi.MetadataPreserved`** (`owner`, `key`, serialized `dataLen` unchanged for
       every `i ∈ inv.infos`), PLUS unchanged `lamports` (`16B` at `lamportsPtr`) and `infoPtr+16`.
     - **Non-writable or non-Token-2022-owned account data completely preserved**.
     - **All bytes below `ACC_MEM_LO` preserved**.
   - `cpiPolicyAgaveToken2022_isolated`, `token2022CpiHandler_isolated`, and
     `token2022CpiIsolated_writeback` (lifting the tight frame through actual CPI writeback!).
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslCpiPolicyFrame

open LeanSVM LeanSVM.Verify

/-! ### 1. `SvmState`-Level `ForeignLamLe` & Actual `sysInvokeSignedC` Writeback Bridge -/

/-- `SvmState`-level non-decreasing lamports predicate for a foreign (non-callee-owned) account. -/
def ForeignLamLe (s sPost : SvmState) (lamPtr : Ptr) : Prop :=
  (s.readU64 lamPtr).toNat ≤ (sPost.readU64 lamPtr).toNat

theorem ForeignLamLe.refl (s : SvmState) (lamPtr : Ptr) : ForeignLamLe s s lamPtr :=
  Nat.le_refl _

theorem ForeignLamLe.trans {s1 s2 s3 : SvmState} {lamPtr : Ptr}
    (h1 : ForeignLamLe s1 s2 lamPtr) (h2 : ForeignLamLe s2 s3 lamPtr) :
    ForeignLamLe s1 s3 lamPtr :=
  Nat.le_trans h1 h2

theorem ForeignLamLe.of_readU64_eq {s sPost : SvmState} {lamPtr : Ptr}
    (hEq : sPost.readU64 lamPtr = s.readU64 lamPtr) : ForeignLamLe s sPost lamPtr := by
  unfold ForeignLamLe
  rw [hEq]
  exact Nat.le_refl _

/-- Disjointness of a foreign account's 8-byte lamports span `[lamPtr, lamPtr + 8)` from all
    callee-owned writable fields and all other writable accounts' lamports spans in `inv`. -/
def ForeignLamDisjoint (mem : UInt64 → UInt8) (inv : CpiInvocation) (lamPtr : Ptr) : Prop :=
  (∀ info' ∈ inv.infos, cpiMetaAllowsWrite mem inv info' = true →
    memEq32 mem info'.ownerPtr inv.progKeyPtr = true →
    ∀ k : Nat, k < 8 →
      ¬ inSpanNat info'.dataPtr (info'.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat)
          (lamPtr + UInt64.ofNat k) ∧
      ¬ inSpan (info'.infoPtr + 16) 8 (lamPtr + UInt64.ofNat k) ∧
      ¬ inSpan (info'.lamportsPtr + 8) 8 (lamPtr + UInt64.ofNat k) ∧
      (memAllZero mem info'.dataPtr info'.dataLen.toNat = true →
        ¬ inSpan info'.ownerPtr 32 (lamPtr + UInt64.ofNat k))) ∧
  (∀ info' ∈ inv.infos, cpiMetaAllowsWrite mem inv info' = true →
    info'.lamportsPtr ≠ lamPtr →
    ∀ k : Nat, k < 8 → ¬ inSpan info'.lamportsPtr 8 (lamPtr + UInt64.ofNat k)) ∧
  (∀ info' ∈ inv.infos, cpiMetaAllowsWrite mem inv info' = true →
    info'.lamportsPtr = lamPtr → memEq32 mem info'.ownerPtr inv.progKeyPtr = false)

/-- Proposed-memory `CpiPolicyAgave → ForeignLamLe` (handles both writable non-callee-owned and
    read-only/absent accounts). -/
theorem cpiPolicyAgave_foreignLamLe {progId : Pubkey} {h : VerifyCpiHandler}
    (hPol : CpiPolicyAgave progId h) {s sPost : SvmState} {inv : CpiInvocation}
    {lamPtr : Ptr} (hNoWrap : lamPtr.toNat + 8 ≤ 2 ^ 64)
    (hNotSpl : ¬ isSplTokenV1Inv s.mem inv)
    (hNotSys : ¬ isSystemProgInv s.mem inv)
    (hNotSelf : ¬ isProgInv progId s.mem inv)
    (hOk : h s.mem inv = (0, sPost.mem))
    (hDisj : ForeignLamDisjoint s.mem inv lamPtr) :
    ForeignLamLe s sPost lamPtr := by
  obtain ⟨hFrame, hLam, _⟩ := hPol.2 s.mem sPost.mem inv hNotSpl hNotSys hNotSelf hOk
  by_cases hHit : ∃ info ∈ inv.infos,
      cpiMetaAllowsWrite s.mem inv info = true ∧ info.lamportsPtr = lamPtr
  · obtain ⟨info, hMem, hWr, hEq⟩ := hHit
    have hNotOwn : memEq32 s.mem info.ownerPtr inv.progKeyPtr = false :=
      hDisj.2.2 info hMem hWr hEq
    subst hEq
    have hLe := hLam info hMem hWr hNotOwn hDisj.1 hDisj.2.1 hDisj.2.2
    simpa only [ForeignLamLe, memReadU64_eq_readU64] using hLe
  · apply ForeignLamLe.of_readU64_eq
    apply readU64_eq_of_memEqRange hNoWrap
    intro x hx
    unfold inSpan at hx
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hK : x.toNat - lamPtr.toNat < 8 := by omega
    have hX : x = lamPtr + UInt64.ofNat (x.toNat - lamPtr.toNat) := by
      apply UInt64.toNat_inj.mp
      rw [u64_add_ofNat_toNat_noWrap (by omega)]
      omega
    rw [hX]
    refine hFrame (lamPtr + UInt64.ofNat (x.toNat - lamPtr.toNat))
      (fun info' hM hW hO => (hDisj.1 info' hM hW hO _ hK).1)
      (fun info' hM hW => ?_)
      (fun info' hM hW hO => ⟨(hDisj.1 info' hM hW hO _ hK).2.1,
        (hDisj.1 info' hM hW hO _ hK).2.2.1⟩)
      (fun info' hM hW hO hZ => (hDisj.1 info' hM hW hO _ hK).2.2.2 hZ)
    have hNe : info'.lamportsPtr ≠ lamPtr := fun hEq => hHit ⟨info', hM, hW, hEq⟩
    exact hDisj.2.1 info' hM hW hNe _ hK

/-- Prep-composed proposed-memory `ForeignLamLe`. -/
theorem cpiPolicyAgave_foreignLamLe_after_prep {progId : Pubkey} {h : VerifyCpiHandler}
    (hPol : CpiPolicyAgave progId h) {s0 sPrep sPost : SvmState} {inv : CpiInvocation}
    {lamPtr : Ptr} (hNoWrap : lamPtr.toNat + 8 ≤ 2 ^ 64)
    (hPrepLam : sPrep.readU64 lamPtr = s0.readU64 lamPtr)
    (hNotSpl : ¬ isSplTokenV1Inv sPrep.mem inv)
    (hNotSys : ¬ isSystemProgInv sPrep.mem inv)
    (hNotSelf : ¬ isProgInv progId sPrep.mem inv)
    (hOk : h sPrep.mem inv = (0, sPost.mem))
    (hDisj : ForeignLamDisjoint sPrep.mem inv lamPtr) :
    ForeignLamLe s0 sPost lamPtr :=
  ForeignLamLe.trans (ForeignLamLe.of_readU64_eq hPrepLam)
    (cpiPolicyAgave_foreignLamLe hPol hNoWrap hNotSpl hNotSys hNotSelf hOk hDisj)

/-- **Public Actual-Writeback Lamport Credit Bridge**:
    Under Agave's actual `sysInvokeSignedC` writeback (`cpiAddrWritable`), if an active writable
    `CpiAccountInfo` `w` receives a non-decreasing lamport balance in `proposedMem`, the entire
    8-byte lamport word is written back atomically so `ForeignLamLe s t w.lamportsPtr` holds. -/
theorem cpiWriteback_credit_word {s t : SvmState} {proposedMem : UInt64 → UInt8}
    {inv : CpiInvocation} {w : CpiAccountInfo}
    (hPost : ∀ x, t.mem x =
      if cpiAddrWritable s.mem proposedMem inv x (cpiModeOf s inv) then proposedMem x else s.mem x)
    (hAct : w ∈ cpiActiveInfos s.mem inv) (hWr : cpiMetaAllowsWrite s.mem inv w = true)
    (hBound : w.lamportsPtr.toNat + 8 ≤ 2 ^ 64)
    (hCredit : (memReadU64 s.mem w.lamportsPtr).toNat ≤
      (memReadU64 proposedMem w.lamportsPtr).toNat) :
    ForeignLamLe s t w.lamportsPtr := by
  have hGain : memReadU64 s.mem w.lamportsPtr ≤ memReadU64 proposedMem w.lamportsPtr :=
    UInt64.le_iff_toNat_le.mpr hCredit
  have hEq : t.readU64 w.lamportsPtr = memReadU64 proposedMem w.lamportsPtr := by
    rw [memReadU64_eq_readU64 { mem := proposedMem }]
    apply readU64_eq_of_memEqRange hBound
    intro x hx
    unfold inSpan at hx
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hOff : x - w.lamportsPtr < 8 := by
      apply UInt64.lt_iff_toNat_lt.mpr
      rw [u64_sub_toNat_noWrap hx.1]
      omega
    have hHit : cpiAddrWritable s.mem proposedMem inv x (cpiModeOf s inv) = true := by
      refine List.any_eq_true.mpr ⟨w, hAct, ?_⟩
      simp [cpiAccountWritable, cpiWriteWindowOf, hWr, CpiWriteWindow.contains, hGain, hOff]
    exact (hPost x).trans (ite_eq_left hHit)
  unfold ForeignLamLe
  rw [hEq, ← memReadU64_eq_readU64 s]
  exact hCredit

/-- If `proposedMem` agrees with `s.mem` on `[p, p + 8)`, then actual CPI writeback preserves
    `s.readU64 p` regardless of `cpiAddrWritable`. -/
theorem cpiWriteback_preserve_word {s t : SvmState} {proposedMem : UInt64 → UInt8}
    {inv : CpiInvocation} {p : Ptr}
    (hPost : ∀ x, t.mem x =
      if cpiAddrWritable s.mem proposedMem inv x (cpiModeOf s inv) then proposedMem x else s.mem x)
    (hBound : p.toNat + 8 ≤ 2 ^ 64)
    (hEq : ∀ x, inSpan p 8 x → proposedMem x = s.mem x) :
    t.readU64 p = s.readU64 p := by
  apply readU64_eq_of_memEqRange hBound
  intro x hx
  rw [hPost x, hEq x hx]
  split
  all_goals rfl

/-- **End-to-End Actual CPI Writeback `CpiPolicyAgave → ForeignLamLe`**:
    Combines `CpiPolicyAgave` with Agave's actual `sysInvokeSignedC` writeback mask
    `cpiAddrWritable` to prove `ForeignLamLe s t lamPtr` on the post-writeback `SvmState` `t`!
    Handles active writable non-callee-owned accounts (atomic 8-byte credit writeback),
    read-only/absent accounts (proposed memory unchanged), and inactive/executable aliases
    (`cpiAddrWritable = false` when `hInact` holds). -/
theorem cpiPolicyAgave_writeback_foreignLamLe {progId : Pubkey} {h : VerifyCpiHandler}
    (hPol : CpiPolicyAgave progId h) {s t : SvmState} {proposedMem : UInt64 → UInt8}
    {inv : CpiInvocation} {lamPtr : Ptr} (hNoWrap : lamPtr.toNat + 8 ≤ 2 ^ 64)
    (hNotSpl : ¬ isSplTokenV1Inv s.mem inv)
    (hNotSys : ¬ isSystemProgInv s.mem inv)
    (hNotSelf : ¬ isProgInv progId s.mem inv)
    (hOk : h s.mem inv = (0, proposedMem))
    (hPost : ∀ x, t.mem x =
      if cpiAddrWritable s.mem proposedMem inv x (cpiModeOf s inv) then proposedMem x else s.mem x)
    (hDisj : ForeignLamDisjoint s.mem inv lamPtr)
    (hActiveIfWr : ∀ w ∈ inv.infos, cpiMetaAllowsWrite s.mem inv w = true →
      w.lamportsPtr = lamPtr → w ∈ cpiActiveInfos s.mem inv) :
    ForeignLamLe s t lamPtr := by
  obtain ⟨hFrame, hLam, _⟩ := hPol.2 s.mem proposedMem inv hNotSpl hNotSys hNotSelf hOk
  by_cases hHit : ∃ w ∈ inv.infos,
      cpiMetaAllowsWrite s.mem inv w = true ∧ w.lamportsPtr = lamPtr
  · obtain ⟨w, hMem, hWr, hEq⟩ := hHit
    have hAct : w ∈ cpiActiveInfos s.mem inv := hActiveIfWr w hMem hWr hEq
    have hNotOwn : memEq32 s.mem w.ownerPtr inv.progKeyPtr = false :=
      hDisj.2.2 w hMem hWr hEq
    subst hEq
    have hLe := hLam w hMem hWr hNotOwn hDisj.1 hDisj.2.1 hDisj.2.2
    exact cpiWriteback_credit_word hPost hAct hWr hNoWrap hLe
  · apply ForeignLamLe.of_readU64_eq
    apply cpiWriteback_preserve_word hPost hNoWrap
    intro x hx
    unfold inSpan at hx
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hK : x.toNat - lamPtr.toNat < 8 := by omega
    have hX : x = lamPtr + UInt64.ofNat (x.toNat - lamPtr.toNat) := by
      apply UInt64.toNat_inj.mp
      rw [u64_add_ofNat_toNat_noWrap (by omega)]
      omega
    rw [hX]
    refine hFrame (lamPtr + UInt64.ofNat (x.toNat - lamPtr.toNat))
      (fun info' hM hW hO => (hDisj.1 info' hM hW hO _ hK).1)
      (fun info' hM hW => ?_)
      (fun info' hM hW hO => ⟨(hDisj.1 info' hM hW hO _ hK).2.1,
        (hDisj.1 info' hM hW hO _ hK).2.2.1⟩)
      (fun info' hM hW hO hZ => (hDisj.1 info' hM hW hO _ hK).2.2.2 hZ)
    have hNe : info'.lamportsPtr ≠ lamPtr := fun hEq => hHit ⟨info', hM, hW, hEq⟩
    exact hDisj.2.1 info' hM hW hNe _ hK

/-- Direct `sysInvokeSignedC` bridge: extracts the exact `cpiAddrWritable` writeback equation
    and `s.cpiHandler s.mem inv = (0, proposedMem)` from `sysInvokeSignedC ... s = .ok 0 t`
    and applies `cpiPolicyAgave_writeback_foreignLamLe`. -/
theorem sysInvokeSignedC_foreignLamLe {progId : Pubkey} {h : VerifyCpiHandler}
    (hPol : CpiPolicyAgave progId h)
    {ixPtr infosPtr infosLen seedsPtr seedsLen lamPtr : Ptr} {s t : SvmState}
    {inv : CpiInvocation}
    (hHand : s.cpiHandler = h) (hNoWrap : lamPtr.toNat + 8 ≤ 2 ^ 64)
    (hExec : sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .ok 0 t)
    (hInv : inv = decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges s.slot s.epochStartTimestamp
      s.epoch s.leaderScheduleEpoch s.unixTimestamp s.rent s.callerSlotOrigDataLens)
    (hNotSpl : ¬ isSplTokenV1Inv s.mem inv)
    (hNotSys : ¬ isSystemProgInv s.mem inv)
    (hNotSelf : ¬ isProgInv progId s.mem inv)
    (hDisj : ForeignLamDisjoint s.mem inv lamPtr)
    (hActiveIfWr : ∀ w ∈ inv.infos, cpiMetaAllowsWrite s.mem inv w = true →
      w.lamportsPtr = lamPtr → w ∈ cpiActiveInfos s.mem inv) :
    ForeignLamLe s t lamPtr := by
  unfold sysInvokeSignedC at hExec
  dsimp only at hExec
  split at hExec
  · cases hExec
  rw [← hInv] at hExec
  split at hExec
  · cases hExec
  split at hExec
  · cases hExec
  cases hCall : s.cpiHandler s.mem inv with
  | mk rc proposedMem =>
    unfold SvmState.cpiHandler at hCall
    rw [hCall] at hExec
    dsimp only at hExec
    split at hExec
    · cases hExec
    rename_i hRcNz
    have hRc0 : rc = 0 := by
      cases hEq0 : (rc == 0) with
      | true => exact eq_of_beq hEq0
      | false =>
        simp [bne, hEq0] at hRcNz
    subst hRc0
    split at hExec
    · cases hExec
    split at hExec
    · cases hExec
    split at hExec
    · cases hExec
    cases hExec
    have hOk : h s.mem inv = (0, proposedMem) := hHand ▸ hCall
    have hPost : ∀ x,
        (fun a =>
          if ((cpiActiveInfos s.mem inv).filterMap
            (cpiWriteWindowOf s.mem proposedMem inv · (cpiModeOf s inv))).any
              (·.contains a)
          then proposedMem a else s.mem a) x =
          if cpiAddrWritable s.mem proposedMem inv x (cpiModeOf s inv)
          then proposedMem x else s.mem x := fun x => by
      dsimp only
      rw [filterMap_any_contains_eq_cpiAddrWritable (mode := cpiModeOf s inv)]
      rfl
    exact cpiPolicyAgave_writeback_foreignLamLe hPol hNoWrap hNotSpl hNotSys hNotSelf hOk
      hPost hDisj hActiveIfWr

/-! ### 2. Tight Token-2022 Non-Escalation CPI Footprint Frame (`token2022CpiIsolated`) -/

/-- **Tight Token-2022 Non-Escalation CPI Footprint Frame (`token2022CpiIsolated`)**:
    Drop-in SDK replacement for both `Token2022NoOwnerEscalation` and `Audit.token2022CpiIsolated`.
    For every successful Token-2022 CPI (`isToken2022Inv mem inv`, `h mem inv = (0, mem')`):
    1. **Original-length writable Token-2022 data ONLY** (ZERO realloc growth, ZERO lamport
       writes, ZERO header/owner/dataLen mutations): every byte `x` outside
       `inSpanNat i.dataPtr i.dataLen.toNat` of writable Token-2022-owned `i ∈ inv.infos` is
       identically unchanged (`mem' x = mem x`).
    2. **Metadata Preservation (`Token2022Cpi.MetadataPreserved`)**: every `i ∈ inv.infos` keeps
       identical `owner` (32B), `key` (32B), serialized `dataLen` (8B at `lamportsPtr + 8`),
       `lamports` (16B at `lamportsPtr`), and CPI info `dataLen` (8B at `infoPtr + 16`).
    3. **Non-writable or non-Token-2022-owned account data preserved**: every `i ∈ inv.infos`
       that is either read-only or not owned by Token-2022 keeps all `i.dataLen.toNat` bytes.
    4. **Stack / low memory preserved**: every `x < ACC_MEM_LO` has `mem' x = mem x`. -/
def token2022CpiIsolated (h : VerifyCpiHandler) : Prop :=
  ∀ (mem mem' : UInt64 → UInt8) (inv : CpiInvocation),
    isToken2022Inv mem inv → h mem inv = (0, mem') →
    (∀ x : UInt64,
      (∀ i ∈ inv.infos, cpiMetaAllowsWrite mem inv i = true →
        memEq32 mem i.ownerPtr inv.progKeyPtr = true →
        ¬ inSpanNat i.dataPtr i.dataLen.toNat x) →
      mem' x = mem x) ∧
    Token2022Cpi.MetadataPreserved mem mem' inv ∧
    (∀ i ∈ inv.infos, memEqRange mem' mem i.lamportsPtr 16 ∧
      memEqRange mem' mem (i.infoPtr + 16) 8) ∧
    (∀ i ∈ inv.infos,
      (cpiMetaAllowsWrite mem inv i = false ∨ memEq32 mem i.ownerPtr inv.progKeyPtr = false) →
      ∀ x, inSpanNat i.dataPtr i.dataLen.toNat x → mem' x = mem x) ∧
    (∀ x : UInt64, x.toNat < ACC_MEM_LO.toNat → mem' x = mem x)

/-- Exact tight Token-2022 frame derived directly from `Token2022Cpi.finish` + `safePatch` +
    `Token2022Cpi.patches_metadata` (never weakened via `.toAgave`). -/
theorem finish_token2022CpiIsolated {mem mem' : UInt64 → UInt8} {inv : CpiInvocation}
    {ps : List Token2022Cpi.Patch} (hok : Token2022Cpi.finish mem inv ps = (0, mem')) :
    (∀ x : UInt64,
      (∀ i ∈ inv.infos, cpiMetaAllowsWrite mem inv i = true →
        memEq32 mem i.ownerPtr inv.progKeyPtr = true →
        ¬ inSpanNat i.dataPtr i.dataLen.toNat x) →
      mem' x = mem x) ∧
    Token2022Cpi.MetadataPreserved mem mem' inv ∧
    (∀ i ∈ inv.infos, memEqRange mem' mem i.lamportsPtr 16 ∧
      memEqRange mem' mem (i.infoPtr + 16) 8) ∧
    (∀ i ∈ inv.infos,
      (cpiMetaAllowsWrite mem inv i = false ∨ memEq32 mem i.ownerPtr inv.progKeyPtr = false) →
      ∀ x, inSpanNat i.dataPtr i.dataLen.toNat x → mem' x = mem x) ∧
    (∀ x : UInt64, x.toNat < ACC_MEM_LO.toNat → mem' x = mem x) := by
  unfold Token2022Cpi.finish at hok
  split at hok
  next hs =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj hok
    have safe : ∀ p ∈ ps, Token2022Cpi.safePatch mem inv p = true := by
      simpa only [List.all_eq_true] using hs
    refine ⟨?_, Token2022Cpi.patches_metadata hs, ?_, ?_, ?_⟩
    · intro x hout
      apply Token2022Cpi.applyPatches_frame
      intro p hp hin
      have sp := safe p hp
      simp only [Token2022Cpi.safePatch, Bool.and_eq_true, List.any_eq_true,
        decide_eq_true_eq] at sp
      obtain ⟨i, hi, ⟨hw, ho⟩, hb⟩ := sp.1.2
      apply hout i hi hw ho
      unfold inSpanNat at hin ⊢
      omega
    · intro i hi
      have hProt : ∀ p ∈ ps, Token2022Cpi.apart p.base p.size i.lamportsPtr 16 ∧
          Token2022Cpi.apart p.base p.size (i.infoPtr + 16) 8 := by
        intro p hp
        have prot := (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (safe p hp)).2) i hi
        simp only [Token2022Cpi.protects, Bool.and_eq_true, decide_eq_true_eq] at prot
        exact ⟨prot.1.1.1.1.1, prot.1.1.1.1.2⟩
      refine ⟨fun x hx => Token2022Cpi.applyPatches_frame _ _ _ (fun p hp =>
        Token2022Cpi.apart_excludes (hProt p hp).1 hx),
        fun x hx => Token2022Cpi.applyPatches_frame _ _ _ (fun p hp =>
        Token2022Cpi.apart_excludes (hProt p hp).2 hx)⟩
    · intro i hi hROorFor x hx
      apply Token2022Cpi.applyPatches_frame
      intro p hp
      have prot := (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (safe p hp)).2) i hi
      simp only [Token2022Cpi.protects, Bool.and_eq_true, Bool.or_eq_true,
        decide_eq_true_eq] at prot
      have hApart : Token2022Cpi.apart p.base p.size i.dataPtr i.dataLen.toNat := by
        rcases prot.2 with ⟨hw, ho⟩ | hAp
        · rcases hROorFor with hW | hO
          · rw [hW] at hw
            cases hw
          · rw [hO] at ho
            cases ho
        · exact hAp
      exact Token2022Cpi.apart_excludes hApart hx
    · intro x hx
      apply Token2022Cpi.applyPatches_frame
      intro p hp hin
      have sp := safe p hp
      simp only [Token2022Cpi.safePatch, Bool.and_eq_true, decide_eq_true_eq] at sp
      unfold inSpanNat at hin
      omega
  next => cases hok

/-- **Direct Tight Bridge (`CpiPolicyAgaveToken2022 → token2022CpiIsolated`)**:
    Uses `cpiPolicyAgaveToken2022_agree` + `Token2022Cpi.exec_finish` + `finish_token2022CpiIsolated`
    (NO `progId ≠ splToken2022ProgId` assumption needed and ZERO weakening through `.toAgave`!). -/
theorem cpiPolicyAgaveToken2022_isolated {progId : Pubkey} {h : VerifyCpiHandler}
    (hPol : CpiPolicyAgaveToken2022 progId h) :
    token2022CpiIsolated h := by
  intro mem mem' inv h22 hOk
  have h22Ok := cpiPolicyAgaveToken2022_agree hPol mem mem' inv h22 hOk
  have hb := (isToken2022InvB_iff mem inv).mpr h22
  simp only [token2022CpiHandler, hb, ↓reduceIte] at h22Ok
  obtain ⟨ps, hps⟩ := Token2022Cpi.exec_finish h22Ok
  exact finish_token2022CpiIsolated hps

/-- Concrete instance: `token2022CpiHandler` satisfies tight `token2022CpiIsolated`. -/
theorem token2022CpiHandler_isolated : token2022CpiIsolated token2022CpiHandler :=
  cpiPolicyAgaveToken2022_isolated (token2022CpiHandler_satisfies_cpiPolicyAgaveToken2022 systemProgId)

/-- **Actual CPI Writeback Lift for `token2022CpiIsolated`**:
    Any byte preserved by `token2022CpiIsolated` in `proposedMem` is ALSO preserved by Agave's
    actual `sysInvokeSignedC` writeback (`if cpiAddrWritable ... then proposedMem x else s.mem x`),
    guaranteeing zero owner escalation, zero lamport loss, and zero foreign-data mutation on `t`. -/
theorem token2022CpiIsolated_writeback {h : VerifyCpiHandler} (hIso : token2022CpiIsolated h)
    {s t : SvmState} {proposedMem : UInt64 → UInt8} {inv : CpiInvocation}
    (h22 : isToken2022Inv s.mem inv) (hOk : h s.mem inv = (0, proposedMem))
    (hPost : ∀ x, t.mem x =
      if cpiAddrWritable s.mem proposedMem inv x (cpiModeOf s inv) then proposedMem x else s.mem x) :
    (∀ x : UInt64,
      (∀ i ∈ inv.infos, cpiMetaAllowsWrite s.mem inv i = true →
        memEq32 s.mem i.ownerPtr inv.progKeyPtr = true →
        ¬ inSpanNat i.dataPtr i.dataLen.toNat x) →
      t.mem x = s.mem x) ∧
    Token2022Cpi.MetadataPreserved s.mem t.mem inv ∧
    (∀ i ∈ inv.infos, memEqRange t.mem s.mem i.lamportsPtr 16 ∧
      memEqRange t.mem s.mem (i.infoPtr + 16) 8) ∧
    (∀ i ∈ inv.infos,
      (cpiMetaAllowsWrite s.mem inv i = false ∨ memEq32 s.mem i.ownerPtr inv.progKeyPtr = false) →
      ∀ x, inSpanNat i.dataPtr i.dataLen.toNat x → t.mem x = s.mem x) ∧
    (∀ x : UInt64, x.toNat < ACC_MEM_LO.toNat → t.mem x = s.mem x) := by
  obtain ⟨hData, hMeta, hLamLen, hForData, hLow⟩ := hIso s.mem proposedMem inv h22 hOk
  have lift : ∀ x, proposedMem x = s.mem x → t.mem x = s.mem x := fun x hx => by
    rw [hPost x, hx]
    split
    all_goals rfl
  refine ⟨fun x hx => lift x (hData x hx),
    fun i hi => ⟨fun x hx => lift x ((hMeta i hi).1 x hx),
      fun x hx => lift x ((hMeta i hi).2.1 x hx),
      fun x hx => lift x ((hMeta i hi).2.2 x hx)⟩,
    fun i hi => ⟨fun x hx => lift x ((hLamLen i hi).1 x hx),
      fun x hx => lift x ((hLamLen i hi).2 x hx)⟩,
    fun i hi hFor x hx => lift x (hForData i hi hFor x hx),
    fun x hx => lift x (hLow x hx)⟩

end LeanSVM.Verify.DslCpiPolicyFrame

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslCpiPolicyFrame."
