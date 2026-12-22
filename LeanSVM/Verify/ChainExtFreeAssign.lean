/-
  LeanSVM.Verify.ChainExtFreeAssign
  `CpiPolicyAgaveFreeAssign`: sibling of `CpiPolicyAgave` (in `ChainExt`, unchanged) in which a
  writable callee-owned account may have its `owner` reassigned regardless of whether its data was
  all zero at CPI entry. Real Agave checks zeroed data when `assign` runs, so a program may zero its
  own account and `assign` it mid-CPI, after which the new owner may write it.
  `CpiPolicyAgave` implies this policy.

  `SplNativeMintPolicy`: separately named SPL Token fact used alongside it.

  Strictly pure Lean 4 kernel proofs (`[propext, Classical.choice, Quot.sound]` only).
-/
import LeanSVM.Verify.ChainExt

namespace LeanSVM.Verify

/-- `CpiPolicyAgave` without the CPI-entry `memAllZero` guard on owner reassignment:
    - SPL Token v1 & System Program agree identically with `defaultCpiHandler`.
    - For any external callee returning `(0, mem')`: read-only infos are unchanged, writable
      non-callee-owned infos keep data/dataLen/owner and never lose lamports, and writable
      callee-owned infos may modify data + realloc, lamports, dataLen and `owner`.
    - Caller stack `< ACC_MEM_LO` is untouched outside writable callee-owned `infoPtr+16..+24`. -/
def CpiPolicyAgaveFreeAssign (progId : Pubkey) (h : VerifyCpiHandler) : Prop :=
  (∀ mem inv, (isSplTokenV1Inv mem inv ∨ isSystemProgInv mem inv) →
    h mem inv = defaultCpiHandler mem inv) ∧
  (∀ mem mem' inv,
    ¬ isSplTokenV1Inv mem inv → ¬ isSystemProgInv mem inv → ¬ isProgInv progId mem inv →
    h mem inv = (0, mem') →
    (∀ x : UInt64,
      (∀ info ∈ inv.infos, cpiMetaAllowsWrite mem inv info = true →
        memEq32 mem info.ownerPtr inv.progKeyPtr = true →
        ¬ inSpanNat info.dataPtr (info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat) x) →
      (∀ info ∈ inv.infos, cpiMetaAllowsWrite mem inv info = true → ¬ inSpan info.lamportsPtr 8 x) →
      (∀ info ∈ inv.infos, cpiMetaAllowsWrite mem inv info = true →
        memEq32 mem info.ownerPtr inv.progKeyPtr = true →
        ¬ inSpan (info.infoPtr + 16) 8 x ∧ ¬ inSpan (info.lamportsPtr + 8) 8 x) →
      (∀ info ∈ inv.infos, cpiMetaAllowsWrite mem inv info = true →
        memEq32 mem info.ownerPtr inv.progKeyPtr = true → ¬ inSpan info.ownerPtr 32 x) →
      mem' x = mem x) ∧
    (∀ info ∈ inv.infos,
      cpiMetaAllowsWrite mem inv info = true → memEq32 mem info.ownerPtr inv.progKeyPtr = false →
      (∀ info' ∈ inv.infos, cpiMetaAllowsWrite mem inv info' = true →
        memEq32 mem info'.ownerPtr inv.progKeyPtr = true →
        ∀ k : Nat, k < 8 →
          ¬ inSpanNat info'.dataPtr (info'.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat)
              (info.lamportsPtr + UInt64.ofNat k) ∧
          ¬ inSpan (info'.infoPtr + 16) 8 (info.lamportsPtr + UInt64.ofNat k) ∧
          ¬ inSpan (info'.lamportsPtr + 8) 8 (info.lamportsPtr + UInt64.ofNat k) ∧
          ¬ inSpan info'.ownerPtr 32 (info.lamportsPtr + UInt64.ofNat k)) →
      (∀ info' ∈ inv.infos, cpiMetaAllowsWrite mem inv info' = true →
        info'.lamportsPtr ≠ info.lamportsPtr →
        ∀ k : Nat, k < 8 → ¬ inSpan info'.lamportsPtr 8 (info.lamportsPtr + UInt64.ofNat k)) →
      (∀ info' ∈ inv.infos, cpiMetaAllowsWrite mem inv info' = true →
        info'.lamportsPtr = info.lamportsPtr → memEq32 mem info'.ownerPtr inv.progKeyPtr = false) →
      (memReadU64 mem info.lamportsPtr).toNat ≤ (memReadU64 mem' info.lamportsPtr).toNat) ∧
    ((∀ info ∈ inv.infos,
        ACC_MEM_LO.toNat ≤ info.lamportsPtr.toNat ∧ ACC_MEM_LO.toNat ≤ info.dataPtr.toNat ∧
        ACC_MEM_LO.toNat ≤ info.ownerPtr.toNat) →
      ∀ x : UInt64, x.toNat < ACC_MEM_LO.toNat →
        (∀ info ∈ inv.infos, cpiMetaAllowsWrite mem inv info = true →
          memEq32 mem info.ownerPtr inv.progKeyPtr = true → ¬ inSpan (info.infoPtr + 16) 8 x) →
        mem' x = mem x))

/-- **SPL Token native-mint fact** (named premise, independent of the frame policy): after a
    successful external CPI, a writable account that was callee-owned at entry and ends as a
    165-byte SPL Token v1 account with `isNative ≠ 0` has the native mint. Accounts the callee could
    not reassign are not mentioned, and the frame policy keeps their owner and data. -/
def SplNativeMintPolicy (progId : Pubkey) (h : VerifyCpiHandler) : Prop :=
  ∀ mem mem' inv,
    ¬ isSplTokenV1Inv mem inv → ¬ isSystemProgInv mem inv → ¬ isProgInv progId mem inv →
    h mem inv = (0, mem') →
    ∀ info ∈ inv.infos, cpiMetaAllowsWrite mem inv info = true →
      memEq32 mem info.ownerPtr inv.progKeyPtr = true →
      memReadPubkey mem' info.ownerPtr = splTokenProgId →
      memReadU64 mem' (info.lamportsPtr + 8) = SPL_TOKEN_SIZE →
      memReadU32 mem' (info.dataPtr + SPL_TOKEN_IS_NATIVE_OFF) ≠ 0 →
      memReadPubkey mem' info.dataPtr = nativeMintPubkey

/-- Every `CpiPolicyAgave progId` handler satisfies `CpiPolicyAgaveFreeAssign progId`. -/
theorem cpiPolicyAgave_implies_freeAssign {progId : Pubkey} {h : VerifyCpiHandler}
    (hp : CpiPolicyAgave progId h) : CpiPolicyAgaveFreeAssign progId h := by
  refine ⟨hp.1, fun mem mem' inv hNotSpl hNotSys hNotSelf hOk => ?_⟩
  obtain ⟨hFrame, hLam, hStack⟩ := hp.2 mem mem' inv hNotSpl hNotSys hNotSelf hOk
  refine ⟨?_, ?_, hStack⟩
  · intro x hND hNL hNDL hNO
    exact hFrame x hND hNL hNDL (fun info hIn hW hO _ => hNO info hIn hW hO)
  · intro info hIn hW hNotOwn hDisjOwn hDisjLam hAlias
    refine hLam info hIn hW hNotOwn (fun info' hIn' hW' hO' k hk => ?_) hDisjLam hAlias
    obtain ⟨h1, h2, h3, h4⟩ := hDisjOwn info' hIn' hW' hO' k hk
    exact ⟨h1, h2, h3, fun _ => h4⟩

theorem defaultCpiHandler_satisfies_cpiPolicyAgaveFreeAssign (progId : Pubkey) :
    CpiPolicyAgaveFreeAssign progId defaultCpiHandler :=
  cpiPolicyAgave_implies_freeAssign (defaultCpiHandler_satisfies_cpiPolicyAgave progId)

theorem mkSingleWritableWriterCpi_satisfies_cpiPolicyAgaveFreeAssign (progId : Pubkey)
    (off val : UInt64) : CpiPolicyAgaveFreeAssign progId (mkSingleWritableWriterCpi off val) :=
  cpiPolicyAgave_implies_freeAssign (mkSingleWritableWriterCpi_satisfies_cpiPolicyAgave progId off val)

/-- `defaultCpiHandler` rejects every external callee, so it satisfies `SplNativeMintPolicy`. -/
theorem defaultCpiHandler_satisfies_splNativeMintPolicy (progId : Pubkey) :
    SplNativeMintPolicy progId defaultCpiHandler := by
  intro mem mem' inv hNotSpl hNotSys _ hOk
  unfold defaultCpiHandler at hOk
  have hSysF : ((memReadU64 mem inv.progKeyPtr ||| memReadU64 mem (inv.progKeyPtr + 8) |||
      memReadU64 mem (inv.progKeyPtr + 16) ||| memReadU64 mem (inv.progKeyPtr + 24)) == 0) = false :=
    Bool.eq_false_iff.mpr hNotSys
  have hTokF : (memReadU64 mem inv.progKeyPtr == 0x93a165d7e1f6dd06 &&
      memReadU64 mem (inv.progKeyPtr + 8) == 0xac79ebce46e1cbd9 &&
      memReadU64 mem (inv.progKeyPtr + 16) == 0x91375b5fed85b41c &&
      memReadU64 mem (inv.progKeyPtr + 24) == 0xa900ff7e85f58c3a) = false := by
    refine Bool.eq_false_iff.mpr (fun ht => hNotSpl ?_)
    simp only [Bool.and_eq_true, beq_iff_eq] at ht
    exact ⟨ht.1.1.1, ht.1.1.2, ht.1.2, ht.2⟩
  cases hR : resolveDefaultCpiInfos mem inv with
  | none =>
    rw [hR] at hOk
    cases hOk
  | some resolved =>
    rw [hR] at hOk
    simp only [hSysF, hTokF, Bool.false_eq_true, ↓reduceIte] at hOk
    cases hOk

/-- SPL Token v1 and System Program calls behave as `defaultCpiHandler`. -/
theorem cpiPolicyAgaveFreeAssign_agree_default {progId : Pubkey} {h : VerifyCpiHandler}
    (hp : CpiPolicyAgaveFreeAssign progId h) (mem mem' : UInt64 → UInt8) (inv : CpiInvocation)
    (hProg : isSplTokenV1Inv mem inv ∨ isSystemProgInv mem inv)
    (hOk : h mem inv = (0, mem')) :
    defaultCpiHandler mem inv = (0, mem') := by
  rw [← hp.1 mem inv hProg]
  exact hOk

theorem cpiPolicyAgaveFreeAssign_splTransferChecked_ok {progId : Pubkey} {h : VerifyCpiHandler}
    (hp : CpiPolicyAgaveFreeAssign progId h) (mem mem' : UInt64 → UInt8) (inv : CpiInvocation)
    (hProg : isSplTokenV1Inv mem inv) (hOk : h mem inv = (0, mem')) :
    defaultCpiHandler mem inv = (0, mem') :=
  cpiPolicyAgaveFreeAssign_agree_default hp mem mem' inv (Or.inl hProg) hOk

theorem cpiPolicyAgaveFreeAssign_splInitializeAccount3_ok {progId : Pubkey} {h : VerifyCpiHandler}
    (hp : CpiPolicyAgaveFreeAssign progId h) (mem mem' : UInt64 → UInt8) (inv : CpiInvocation)
    (hProg : isSplTokenV1Inv mem inv) (hOk : h mem inv = (0, mem')) :
    defaultCpiHandler mem inv = (0, mem') :=
  cpiPolicyAgaveFreeAssign_agree_default hp mem mem' inv (Or.inl hProg) hOk

/-- With a single writable `info0`, every byte outside its lamports, dataLen, data + realloc,
    `infoPtr + 16 .. +24` and `owner` is unchanged. -/
theorem cpiPolicyAgaveFreeAssign_single_writable_isolation {progId : Pubkey}
    {h : VerifyCpiHandler} (hp : CpiPolicyAgaveFreeAssign progId h)
    {mem mem' : UInt64 → UInt8} {inv : CpiInvocation} {info0 : CpiAccountInfo}
    (hNotSpl : ¬ isSplTokenV1Inv mem inv)
    (hNotSys : ¬ isSystemProgInv mem inv)
    (hNotSelf : ¬ isProgInv progId mem inv)
    (hOnlyWrt : ∀ info ∈ inv.infos, cpiMetaAllowsWrite mem inv info = true → info = info0)
    (hOk : h mem inv = (0, mem')) :
    ∀ x : UInt64,
      ¬ inSpanNat info0.dataPtr (info0.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat) x →
      ¬ inSpan info0.lamportsPtr 8 x →
      ¬ inSpan (info0.lamportsPtr + 8) 8 x →
      ¬ inSpan (info0.infoPtr + 16) 8 x →
      ¬ inSpan info0.ownerPtr 32 x →
      mem' x = mem x := by
  intro x hND hNL hNDL hNI hNOwn
  exact (hp.2 mem mem' inv hNotSpl hNotSys hNotSelf hOk).1 x
    (fun info hIn hW _ => hOnlyWrt info hIn hW ▸ hND)
    (fun info hIn hW => hOnlyWrt info hIn hW ▸ hNL)
    (fun info hIn hW _ => hOnlyWrt info hIn hW ▸ ⟨hNI, hNDL⟩)
    (fun info hIn hW _ => hOnlyWrt info hIn hW ▸ hNOwn)

/-- `x` lies inside a writable byte span of `info`: lamports, or for callee-owned accounts
    data + realloc, dataLen, or owner. -/
def cpiAccountWritableByteFreeAssign (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (info : CpiAccountInfo) (x : UInt64) : Prop :=
  inSpan info.lamportsPtr 8 x ∨
  (memEq32 mem info.ownerPtr inv.progKeyPtr = true ∧
    (inSpanNat info.dataPtr (info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat) x ∨
     inSpan (info.infoPtr + 16) 8 x ∨ inSpan (info.lamportsPtr + 8) 8 x ∨
     inSpan info.ownerPtr 32 x))

/-- Frame theorem: (1) read-only accounts, (2) non-callee-owned accounts and (3) the caller stack
    are bit-identical away from the writable spans of writable accounts. -/
theorem cpi_frame_of_metas_freeAssign {progId : Pubkey} {h : VerifyCpiHandler}
    (hp : CpiPolicyAgaveFreeAssign progId h) {mem mem' : UInt64 → UInt8} {inv : CpiInvocation}
    (hNotSpl : ¬ isSplTokenV1Inv mem inv) (hNotSys : ¬ isSystemProgInv mem inv)
    (hNotSelf : ¬ isProgInv progId mem inv) (hOk : h mem inv = (0, mem')) :
    (∀ info ∈ inv.infos, cpiMetaAllowsWrite mem inv info = false →
      ∀ x : UInt64,
        (∀ w ∈ inv.infos, cpiMetaAllowsWrite mem inv w = true →
          ¬ cpiAccountWritableByteFreeAssign mem inv w x) →
        mem' x = mem x) ∧
    (∀ info ∈ inv.infos, memEq32 mem info.ownerPtr inv.progKeyPtr = false →
      ∀ x : UInt64,
        (∀ w ∈ inv.infos, cpiMetaAllowsWrite mem inv w = true → ¬ inSpan w.lamportsPtr 8 x) →
        (∀ w ∈ inv.infos, cpiMetaAllowsWrite mem inv w = true →
          memEq32 mem w.ownerPtr inv.progKeyPtr = true →
          ¬ cpiAccountWritableByteFreeAssign mem inv w x) →
        mem' x = mem x) ∧
    ((∀ info ∈ inv.infos,
        ACC_MEM_LO.toNat ≤ info.lamportsPtr.toNat ∧ ACC_MEM_LO.toNat ≤ info.dataPtr.toNat ∧
        ACC_MEM_LO.toNat ≤ info.ownerPtr.toNat) →
      ∀ x : UInt64, x.toNat < ACC_MEM_LO.toNat →
        (∀ info ∈ inv.infos, cpiMetaAllowsWrite mem inv info = true →
          memEq32 mem info.ownerPtr inv.progKeyPtr = true → ¬ inSpan (info.infoPtr + 16) 8 x) →
        mem' x = mem x) := by
  obtain ⟨hFrame, _, hStack⟩ := hp.2 mem mem' inv hNotSpl hNotSys hNotSelf hOk
  refine ⟨?_, ?_, hStack⟩
  · intro _ _ _ x hDisj
    exact hFrame x
      (fun w hw hW hO hIn => hDisj w hw hW (Or.inr ⟨hO, Or.inl hIn⟩))
      (fun w hw hW hIn => hDisj w hw hW (Or.inl hIn))
      (fun w hw hW hO =>
        ⟨fun hIn => hDisj w hw hW (Or.inr ⟨hO, Or.inr (Or.inl hIn)⟩),
         fun hIn => hDisj w hw hW (Or.inr ⟨hO, Or.inr (Or.inr (Or.inl hIn))⟩)⟩)
      (fun w hw hW hO hIn => hDisj w hw hW (Or.inr ⟨hO, Or.inr (Or.inr (Or.inr hIn))⟩))
  · intro _ _ _ x hDisjLam hDisjOwn
    exact hFrame x
      (fun w hw hW hO hIn => hDisjOwn w hw hW hO (Or.inr ⟨hO, Or.inl hIn⟩))
      hDisjLam
      (fun w hw hW hO =>
        ⟨fun hIn => hDisjOwn w hw hW hO (Or.inr ⟨hO, Or.inr (Or.inl hIn)⟩),
         fun hIn => hDisjOwn w hw hW hO (Or.inr ⟨hO, Or.inr (Or.inr (Or.inl hIn))⟩)⟩)
      (fun w hw hW hO hIn =>
        hDisjOwn w hw hW hO (Or.inr ⟨hO, Or.inr (Or.inr (Or.inr hIn))⟩))

/-- An account not owned by the callee keeps its `owner` pubkey, provided its owner field does not
    overlap any writable span. -/
theorem cpiPolicyAgaveFreeAssign_foreign_owner_kept {progId : Pubkey} {h : VerifyCpiHandler}
    (hp : CpiPolicyAgaveFreeAssign progId h) {mem mem' : UInt64 → UInt8} {inv : CpiInvocation}
    {info : CpiAccountInfo} (hNotSpl : ¬ isSplTokenV1Inv mem inv)
    (hNotSys : ¬ isSystemProgInv mem inv) (hNotSelf : ¬ isProgInv progId mem inv)
    (hOk : h mem inv = (0, mem')) (hIn : info ∈ inv.infos)
    (hForeign : memEq32 mem info.ownerPtr inv.progKeyPtr = false)
    (hNW : info.ownerPtr.toNat + 32 ≤ 2 ^ 64)
    (hDisjLam : ∀ x, inSpan info.ownerPtr 32 x →
      ∀ w ∈ inv.infos, cpiMetaAllowsWrite mem inv w = true → ¬ inSpan w.lamportsPtr 8 x)
    (hDisjOwn : ∀ x, inSpan info.ownerPtr 32 x →
      ∀ w ∈ inv.infos, cpiMetaAllowsWrite mem inv w = true →
        memEq32 mem w.ownerPtr inv.progKeyPtr = true →
        ¬ cpiAccountWritableByteFreeAssign mem inv w x) :
    memReadPubkey mem' info.ownerPtr = memReadPubkey mem info.ownerPtr := by
  have hByte : ∀ x, inSpan info.ownerPtr 32 x → mem' x = mem x := fun x hx =>
    (cpi_frame_of_metas_freeAssign hp hNotSpl hNotSys hNotSelf hOk).2.1 info hIn hForeign x
      (hDisjLam x hx) (hDisjOwn x hx)
  have hW : ∀ off : Nat, off + 8 ≤ 32 →
      memReadU64 mem' (info.ownerPtr + UInt64.ofNat off) =
        memReadU64 mem (info.ownerPtr + UInt64.ofNat off) := by
    intro off hoff
    have hB : ∀ k : Nat, k < 8 →
        mem' (info.ownerPtr + UInt64.ofNat off + UInt64.ofNat k) =
          mem (info.ownerPtr + UInt64.ofNat off + UInt64.ofNat k) := by
      intro k hk
      apply hByte
      have h1 : (info.ownerPtr + UInt64.ofNat off).toNat = info.ownerPtr.toNat + off :=
        u64_add_ofNat_toNat_noWrap (by omega)
      have h2 : (info.ownerPtr + UInt64.ofNat off + UInt64.ofNat k).toNat =
          info.ownerPtr.toNat + off + k := by
        have h3 : (info.ownerPtr + UInt64.ofNat off).toNat + k < 2 ^ 64 := by omega
        rw [u64_add_ofNat_toNat_noWrap h3, h1]
      have h32 : (32 : UInt64).toNat = 32 := rfl
      unfold inSpan
      omega
    have b0 := hB 0 (by decide)
    have b1 := hB 1 (by decide)
    have b2 := hB 2 (by decide)
    have b3 := hB 3 (by decide)
    have b4 := hB 4 (by decide)
    have b5 := hB 5 (by decide)
    have b6 := hB 6 (by decide)
    have b7 := hB 7 (by decide)
    have e0 : info.ownerPtr + UInt64.ofNat off + UInt64.ofNat 0 =
        info.ownerPtr + UInt64.ofNat off := u64_add_0 _
    rw [e0] at b0
    have e5 : info.ownerPtr + UInt64.ofNat off + 4 + 1 =
        info.ownerPtr + UInt64.ofNat off + UInt64.ofNat 5 := u64_add_assoc _ _ _
    have e6 : info.ownerPtr + UInt64.ofNat off + 4 + 2 =
        info.ownerPtr + UInt64.ofNat off + UInt64.ofNat 6 := u64_add_assoc _ _ _
    have e7 : info.ownerPtr + UInt64.ofNat off + 4 + 3 =
        info.ownerPtr + UInt64.ofNat off + UInt64.ofNat 7 := u64_add_assoc _ _ _
    unfold memReadU64 memReadU32
    rw [b0, e5, e6, e7, b5, b6, b7]
    rw [show mem' (info.ownerPtr + UInt64.ofNat off + 1) = _ from b1,
      show mem' (info.ownerPtr + UInt64.ofNat off + 2) = _ from b2,
      show mem' (info.ownerPtr + UInt64.ofNat off + 3) = _ from b3,
      show mem' (info.ownerPtr + UInt64.ofNat off + 4) = _ from b4]
    rfl
  have w0 := hW 0 (by decide)
  have e0 : info.ownerPtr + UInt64.ofNat 0 = info.ownerPtr := u64_add_0 _
  rw [e0] at w0
  unfold memReadPubkey
  rw [w0, show memReadU64 mem' (info.ownerPtr + 8) = _ from hW 8 (by decide),
    show memReadU64 mem' (info.ownerPtr + 16) = _ from hW 16 (by decide),
    show memReadU64 mem' (info.ownerPtr + 24) = _ from hW 24 (by decide)]
  rfl

/-- A writable account not owned by the callee never loses lamports (given the word's bytes are
    disjoint from every other writable span). -/
theorem cpiPolicyAgaveFreeAssign_foreign_lamports_le {progId : Pubkey} {h : VerifyCpiHandler}
    (hp : CpiPolicyAgaveFreeAssign progId h) {mem mem' : UInt64 → UInt8} {inv : CpiInvocation}
    (hNotSpl : ¬ isSplTokenV1Inv mem inv) (hNotSys : ¬ isSystemProgInv mem inv)
    (hNotSelf : ¬ isProgInv progId mem inv) (hOk : h mem inv = (0, mem')) :
    ∀ info ∈ inv.infos,
      cpiMetaAllowsWrite mem inv info = true → memEq32 mem info.ownerPtr inv.progKeyPtr = false →
      (∀ info' ∈ inv.infos, cpiMetaAllowsWrite mem inv info' = true →
        memEq32 mem info'.ownerPtr inv.progKeyPtr = true →
        ∀ k : Nat, k < 8 →
          ¬ inSpanNat info'.dataPtr (info'.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat)
              (info.lamportsPtr + UInt64.ofNat k) ∧
          ¬ inSpan (info'.infoPtr + 16) 8 (info.lamportsPtr + UInt64.ofNat k) ∧
          ¬ inSpan (info'.lamportsPtr + 8) 8 (info.lamportsPtr + UInt64.ofNat k) ∧
          ¬ inSpan info'.ownerPtr 32 (info.lamportsPtr + UInt64.ofNat k)) →
      (∀ info' ∈ inv.infos, cpiMetaAllowsWrite mem inv info' = true →
        info'.lamportsPtr ≠ info.lamportsPtr →
        ∀ k : Nat, k < 8 → ¬ inSpan info'.lamportsPtr 8 (info.lamportsPtr + UInt64.ofNat k)) →
      (∀ info' ∈ inv.infos, cpiMetaAllowsWrite mem inv info' = true →
        info'.lamportsPtr = info.lamportsPtr → memEq32 mem info'.ownerPtr inv.progKeyPtr = false) →
      (memReadU64 mem info.lamportsPtr).toNat ≤ (memReadU64 mem' info.lamportsPtr).toNat :=
  (hp.2 mem mem' inv hNotSpl hNotSys hNotSelf hOk).2.1

/-- The caller stack `< ACC_MEM_LO` is unchanged outside writable callee-owned
    `infoPtr + 16 .. +24`. -/
theorem cpiPolicyAgaveFreeAssign_stack_frame {progId : Pubkey} {h : VerifyCpiHandler}
    (hp : CpiPolicyAgaveFreeAssign progId h) {mem mem' : UInt64 → UInt8} {inv : CpiInvocation}
    (hNotSpl : ¬ isSplTokenV1Inv mem inv) (hNotSys : ¬ isSystemProgInv mem inv)
    (hNotSelf : ¬ isProgInv progId mem inv) (hOk : h mem inv = (0, mem'))
    (hAccLo : ∀ info ∈ inv.infos,
      ACC_MEM_LO.toNat ≤ info.lamportsPtr.toNat ∧ ACC_MEM_LO.toNat ≤ info.dataPtr.toNat ∧
      ACC_MEM_LO.toNat ≤ info.ownerPtr.toNat) :
    ∀ x : UInt64, x.toNat < ACC_MEM_LO.toNat →
      (∀ info ∈ inv.infos, cpiMetaAllowsWrite mem inv info = true →
        memEq32 mem info.ownerPtr inv.progKeyPtr = true → ¬ inSpan (info.infoPtr + 16) 8 x) →
      mem' x = mem x :=
  (hp.2 mem mem' inv hNotSpl hNotSys hNotSelf hOk).2.2 hAccLo

/-- A data byte of an account not owned by the callee is unchanged, provided it does not overlap
    any writable span. -/
theorem cpiPolicyAgaveFreeAssign_foreign_data_kept {progId : Pubkey} {h : VerifyCpiHandler}
    (hp : CpiPolicyAgaveFreeAssign progId h) {mem mem' : UInt64 → UInt8} {inv : CpiInvocation}
    {info : CpiAccountInfo} (hNotSpl : ¬ isSplTokenV1Inv mem inv)
    (hNotSys : ¬ isSystemProgInv mem inv) (hNotSelf : ¬ isProgInv progId mem inv)
    (hOk : h mem inv = (0, mem')) (hIn : info ∈ inv.infos)
    (hForeign : memEq32 mem info.ownerPtr inv.progKeyPtr = false)
    (hDisjLam : ∀ x, inSpanNat info.dataPtr info.dataLen.toNat x →
      ∀ w ∈ inv.infos, cpiMetaAllowsWrite mem inv w = true → ¬ inSpan w.lamportsPtr 8 x)
    (hDisjOwn : ∀ x, inSpanNat info.dataPtr info.dataLen.toNat x →
      ∀ w ∈ inv.infos, cpiMetaAllowsWrite mem inv w = true →
        memEq32 mem w.ownerPtr inv.progKeyPtr = true →
        ¬ cpiAccountWritableByteFreeAssign mem inv w x) :
    ∀ x, inSpanNat info.dataPtr info.dataLen.toNat x → mem' x = mem x :=
  fun x hx => (cpi_frame_of_metas_freeAssign hp hNotSpl hNotSys hNotSelf hOk).2.1 info hIn
    hForeign x (hDisjLam x hx) (hDisjOwn x hx)

/-- An external callee can never mutate a byte of a `progId`-owned account outside the writable
    spans of callee-owned accounts and writable lamports. -/
theorem cpiPolicyAgaveFreeAssign_no_reentrancy_progOwned {progId : Pubkey}
    {h : VerifyCpiHandler} (hp : CpiPolicyAgaveFreeAssign progId h)
    {mem mem' : UInt64 → UInt8} {inv : CpiInvocation}
    {info : CpiAccountInfo} (hNotSpl : ¬ isSplTokenV1Inv mem inv)
    (hNotSys : ¬ isSystemProgInv mem inv) (hNotSelf : ¬ isProgInv progId mem inv)
    (hOk : h mem inv = (0, mem')) (hIn : info ∈ inv.infos)
    (hOwnerProg : memReadU64 mem info.ownerPtr = progId.w0 ∧
                  memReadU64 mem (info.ownerPtr + 8) = progId.w1 ∧
                  memReadU64 mem (info.ownerPtr + 16) = progId.w2 ∧
                  memReadU64 mem (info.ownerPtr + 24) = progId.w3)
    {x : UInt64}
    (hDisjLam : ∀ w ∈ inv.infos, cpiMetaAllowsWrite mem inv w = true → ¬ inSpan w.lamportsPtr 8 x)
    (hDisjOwn : ∀ w ∈ inv.infos, cpiMetaAllowsWrite mem inv w = true →
      memEq32 mem w.ownerPtr inv.progKeyPtr = true →
      ¬ cpiAccountWritableByteFreeAssign mem inv w x) :
    mem' x = mem x :=
  (cpi_frame_of_metas_freeAssign hp hNotSpl hNotSys hNotSelf hOk).2.1 info hIn
    (progOwned_not_calleeOwned hNotSelf hOwnerProg) x hDisjLam hDisjOwn

end LeanSVM.Verify
