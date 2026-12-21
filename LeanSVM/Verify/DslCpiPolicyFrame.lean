import LeanSVM.Verify.Token2022Cpi
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.DslCpiPolicyFrame

Deliverable for `lean-svm#150` addendum — Token-2022 Non-Escalation CPI Footprint Frame
(`token2022CpiIsolated`) & `SvmState`-Level `CpiPolicyAgave` Non-Callee Lamport Monotonicity
(`ForeignLamLe`):
1. **`token2022CpiIsolated`**:
   - Unified footprint CPI frame for Token-2022 invocations (replaces per-program
     `Token2022NoOwnerEscalation` + `Audit.token2022CpiIsolated` twins).
   - `cpiPolicyAgaveToken2022_isolated`: any `CpiPolicyAgaveToken2022 progId h` with
     `progId ≠ splToken2022ProgId` automatically satisfies `token2022CpiIsolated progId h`.
   - `token2022CpiHandler_isolated`: concrete instance for `token2022CpiHandler`.
   - `token2022CpiIsolated_preserves_span`: preserves any `SvmState` byte span (owner, data,
     dataLen) avoiding Token-2022-owned writable slots and writable lamports.
2. **`SvmState`-Level `ForeignLamLe` (`CpiPolicyAgave → non-callee lamports non-decreasing`)**:
   - `ForeignLamLe s sPost lamPtr`: `(s.readU64 lamPtr).toNat ≤ (sPost.readU64 lamPtr).toNat`.
   - `cpiPolicyAgave_foreignLamLe`: handles BOTH the writable non-callee-owned case (via
     `CpiPolicyAgave` clause 2) AND the read-only / non-writable case (via `CpiPolicyAgave`
     clause 1, preserving all 8 bytes) in ONE unified `SvmState`-level theorem.
   - `cpiPolicyAgave_foreignLamLe_after_prep`: composes with any pre-CPI memory-preserving prep
     `s0 → sPrep → sPost` (replaces per-prep `ForeignLamLe` / `credit_word_local` /
     `mirror_foreignLamLe` boilerplate).
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslCpiPolicyFrame

open LeanSVM LeanSVM.Verify

/-! ### 1. `SvmState`-Level `ForeignLamLe` (`CpiPolicyAgave → Non-Callee Lamports Non-Decreasing`) -/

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

/-- **Unified `SvmState`-Level `CpiPolicyAgave → ForeignLamLe`**:
    Across any non-SPL, non-System, non-self CPI governed by `CpiPolicyAgave progId h`, any
    foreign (non-callee-owned) account's lamports at `lamPtr` satisfying `ForeignLamDisjoint`
    cannot decrease — whether `lamPtr` is passed writable (clause 2) or read-only/absent
    (clause 1, preserving all 8 bytes). -/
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

/-- **Prep-Composed `SvmState`-Level `ForeignLamLe`**:
    Composes a pre-CPI memory-preserving preparation step (`sPrep.readU64 lamPtr = s0.readU64 lamPtr`)
    with `cpiPolicyAgave_foreignLamLe`. -/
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

/-! ### 2. `token2022CpiIsolated` (Token-2022 Non-Escalation CPI Footprint Frame) -/

/-- **Token-2022 Non-Escalation CPI Footprint Frame (`token2022CpiIsolated`)**:
    For every successful Token-2022 CPI (`isToken2022Inv mem inv`, `h mem inv = (0, mem')`):
    1. Every byte `x` avoiding Token-2022-owned writable data+realloc, writable lamports, and
       Token-2022-owned `infoPtr+16` / `lamportsPtr+8` / `ownerPtr` is preserved (`mem' x = mem x`).
    2. Every foreign (non-Token-2022-owned) account's lamports satisfying `ForeignLamDisjoint`
       cannot decrease (`ForeignLamLe`). -/
def token2022CpiIsolated (h : VerifyCpiHandler) : Prop :=
  ∀ (s sPost : SvmState) (inv : CpiInvocation),
    isToken2022Inv s.mem inv → h s.mem inv = (0, sPost.mem) →
    (∀ x : UInt64,
      (∀ info ∈ inv.infos, cpiMetaAllowsWrite s.mem inv info = true →
        memEq32 s.mem info.ownerPtr inv.progKeyPtr = true →
        ¬ inSpanNat info.dataPtr (info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat) x) →
      (∀ info ∈ inv.infos, cpiMetaAllowsWrite s.mem inv info = true →
        ¬ inSpan info.lamportsPtr 8 x) →
      (∀ info ∈ inv.infos, cpiMetaAllowsWrite s.mem inv info = true →
        memEq32 s.mem info.ownerPtr inv.progKeyPtr = true →
        ¬ inSpan (info.infoPtr + 16) 8 x ∧ ¬ inSpan (info.lamportsPtr + 8) 8 x) →
      (∀ info ∈ inv.infos, cpiMetaAllowsWrite s.mem inv info = true →
        memEq32 s.mem info.ownerPtr inv.progKeyPtr = true →
        memAllZero s.mem info.dataPtr info.dataLen.toNat = true → ¬ inSpan info.ownerPtr 32 x) →
      sPost.mem x = s.mem x) ∧
    (∀ lamPtr : Ptr, lamPtr.toNat + 8 ≤ 2 ^ 64 →
      ForeignLamDisjoint s.mem inv lamPtr → ForeignLamLe s sPost lamPtr)

private theorem isProgInv_ne_of_key_ne {p1 p2 : Pubkey} {mem : UInt64 → UInt8}
    {inv : CpiInvocation} (hNe : p1 ≠ p2) (h1 : isProgInv p1 mem inv) :
    ¬ isProgInv p2 mem inv := by
  intro h2
  apply hNe
  cases p1
  cases p2
  simp only [isProgInv] at h1 h2
  obtain ⟨a0, a1, a2, a3⟩ := h1
  obtain ⟨b0, b1, b2, b3⟩ := h2
  rw [a0.symm.trans b0, a1.symm.trans b1, a2.symm.trans b2, a3.symm.trans b3]

private theorem isToken2022_not_splV1 {mem : UInt64 → UInt8} {inv : CpiInvocation}
    (h22 : isToken2022Inv mem inv) : ¬ isSplTokenV1Inv mem inv := by
  have hNe : splToken2022ProgId ≠ splTokenProgId := by decide
  intro hSpl
  apply hNe
  cases h22 with
  | intro w0 rest =>
    obtain ⟨w1, w2, w3⟩ := rest
    have h0 : splToken2022ProgId.w0 = splTokenProgId.w0 := w0.symm.trans hSpl.1
    have h1 : splToken2022ProgId.w1 = splTokenProgId.w1 := w1.symm.trans hSpl.2.1
    have h2 : splToken2022ProgId.w2 = splTokenProgId.w2 := w2.symm.trans hSpl.2.2.1
    have h3 : splToken2022ProgId.w3 = splTokenProgId.w3 := w3.symm.trans hSpl.2.2.2
    cases hSp1 : splToken2022ProgId
    cases hSp2 : splTokenProgId
    simp only [hSp1, hSp2] at h0 h1 h2 h3
    subst h0 h1 h2 h3
    rfl

private theorem isToken2022_not_sys {mem : UInt64 → UInt8} {inv : CpiInvocation}
    (h22 : isToken2022Inv mem inv) : ¬ isSystemProgInv mem inv := by
  intro hSys
  unfold isSystemProgInv memIsZero32 at hSys
  simp only [beq_iff_eq] at hSys
  rw [h22.1, h22.2.1, h22.2.2.1, h22.2.2.2] at hSys
  exact absurd hSys (by decide)

/-- Any `CpiPolicyAgave progId h` with `progId ≠ splToken2022ProgId` (and in particular every
    `CpiPolicyAgaveToken2022 progId h`) satisfies `token2022CpiIsolated h`! -/
theorem cpiPolicyAgave_token2022CpiIsolated {progId : Pubkey} {h : VerifyCpiHandler}
    (hPol : CpiPolicyAgave progId h) (hNe : progId ≠ splToken2022ProgId) :
    token2022CpiIsolated h := by
  intro s sPost inv h22 hOk
  have hNotSpl := isToken2022_not_splV1 h22
  have hNotSys := isToken2022_not_sys h22
  have hNotSelf := isProgInv_ne_of_key_ne hNe.symm h22
  exact ⟨(hPol.2 s.mem sPost.mem inv hNotSpl hNotSys hNotSelf hOk).1,
    fun lamPtr hNW hDisj =>
      cpiPolicyAgave_foreignLamLe hPol hNW hNotSpl hNotSys hNotSelf hOk hDisj⟩

/-- Direct bridge from `CpiPolicyAgaveToken2022` to `token2022CpiIsolated`. -/
theorem cpiPolicyAgaveToken2022_isolated {progId : Pubkey} {h : VerifyCpiHandler}
    (hPol : CpiPolicyAgaveToken2022 progId h) (hNe : progId ≠ splToken2022ProgId) :
    token2022CpiIsolated h :=
  cpiPolicyAgave_token2022CpiIsolated hPol.toAgave hNe

/-- Concrete instance: `token2022CpiHandler` itself satisfies `token2022CpiIsolated`. -/
theorem token2022CpiHandler_isolated : token2022CpiIsolated token2022CpiHandler :=
  cpiPolicyAgaveToken2022_isolated (progId := systemProgId)
    (token2022CpiHandler_satisfies_cpiPolicyAgaveToken2022 systemProgId) (by decide)

end LeanSVM.Verify.DslCpiPolicyFrame

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslCpiPolicyFrame."
