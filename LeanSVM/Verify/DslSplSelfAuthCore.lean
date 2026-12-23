import LeanSVM.Verify.DslSplForward

/-!
Self-authority (`auth = src`) view geometry, Token-2022 non-overlap, and `mirrorExecTransferChecked_selfAuth_fwd`.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslSplSelfAuth

open LeanSVM LeanSVM.Token2022 LeanSVM.Token2022.ExtensionType
open LeanSVM.Verify LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.SplTransferAuto
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.CpiInvokeAuto.CpiMarshalForward
open LeanSVM.Verify.Token2022Cpi LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.DslCpiEffect
open LeanSVM.Verify.DslSplForward LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.TxForward TxCommitFrame LeanSVM.Verify.WireAuto.CpiBufAuto


/-- Structural geometry for a self-authority (`auth = src`) 4-account `TransferChecked`:
    requires only 3 distinct accounts `[src, mint, dst]` instead of 4. -/
structure TransferViewsGeomSelfAuth (s0 : SvmState) (tokProg src mint dst : AccountView) : Prop where
  tokOk    : AccPtrOk tokProg
  srcOk    : AccPtrOk src
  mintOk   : AccPtrOk mint
  dstOk    : AccPtrOk dst
  caller   : ∀ a ∈ ([src, mint, dst] : List AccountView), CallerAccount s0 a
  nodup3   : ([src, mint, dst].map (accKey s0)).Nodup
  srcConW  : AgaveAuto.CallerSlotConsistent s0 src true
  srcConR  : AgaveAuto.CallerSlotConsistent s0 src false
  mintCon  : AgaveAuto.CallerSlotConsistent s0 mint false
  dstCon   : AgaveAuto.CallerSlotConsistent s0 dst true
  srcWr    : accCallerWritable s0 src = true
  dstWr    : accCallerWritable s0 dst = true
  srcSpan  : (AccountView.dataPtr src).toNat + (s0.readU64 (src + ABI.accDataLenOffset)).toNat +
    MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64
  dstSpan  : (AccountView.dataPtr dst).toNat + (s0.readU64 (dst + ABI.accDataLenOffset)).toNat +
    MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64
  lensMax  : ∀ a ∈ ([src, mint, dst] : List AccountView),
    s0.readU64 (a + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN
  disjHdr  : ∀ a ∈ ([src, mint, dst] : List AccountView),
    ∀ k : UInt64, k.toNat < 8 →
      ¬ inSpanNat (AccountView.dataPtr src + 64) 8 (a + ABI.accDataLenOffset + k) ∧
      ¬ inSpanNat (AccountView.dataPtr dst + 64) 8 (a + ABI.accDataLenOffset + k)
  txOk     : s0.txDataAllocated ≤ MAX_TX_DATA_ALLOC
  baseNone : s0.cpiBaselineMem = none
  unlinked : pubkeyToBytes (accKey s0 tokProg) ∉ s0.linkedCalleeProgs

/-- Non-overlap geometry for self-authority (`auth = src`) Token-2022 transfers:
    drops `auth` from `apartBalRo` because `auth = src` is writable and program-owned. -/
structure Token2022DataApartSelfAuth (s0 : SvmState) (tokProg src mint dst : AccountView) : Prop where
  mintSpan    : (AccountView.dataPtr mint).toNat + (s0.readU64 (mint + ABI.accDataLenOffset)).toNat < 2 ^ 64
  apartTok    : ∀ a ∈ ([src, mint, dst] : List AccountView),
    apart (AccountView.dataPtr a) (s0.readU64 (a + ABI.accDataLenOffset)).toNat (AccountView.keyPtr tokProg) 32
  apartSD     : apart (AccountView.dataPtr src) (s0.readU64 (src + ABI.accDataLenOffset)).toNat
    (AccountView.dataPtr dst) (s0.readU64 (dst + ABI.accDataLenOffset)).toNat
  apartBalHdr : ∀ target ∈ ([src, dst] : List AccountView), ∀ a ∈ ([src, mint, dst] : List AccountView),
    apart (AccountView.dataPtr target + 64) 8 (a + ABI.accLamportsOffset) 16 ∧
    apart (AccountView.dataPtr target + 64) 8 (AccountView.ownerPtr a) 32 ∧
    apart (AccountView.dataPtr target + 64) 8 (AccountView.keyPtr a) 32
  apartBalMint : ∀ target ∈ ([src, dst] : List AccountView),
    apart (AccountView.dataPtr target + 64) 8 (AccountView.dataPtr mint)
      (s0.readU64 (mint + ABI.accDataLenOffset)).toNat

/-! ### 2. Self-Authority CPI Privilege & Forward Execution Engine -/

theorem nodup3_ne {α : Type} {a0 a1 a2 : α}
    (h : ([a0, a1, a2] : List α).Nodup) : a0 ≠ a1 ∧ a0 ≠ a2 ∧ a1 ≠ a2 := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  exact ⟨h.1.1, h.1.2, h.2.1⟩

private theorem callerSlotConsistent_above {s0 sA : SvmState} {a : AccountView} {flag : Bool}
    (hALens : sA.callerSlotOrigDataLens = s0.callerSlotOrigDataLens)
    (hAbvA : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → sA.mem x = s0.mem x)
    (hc : AgaveAuto.CallerSlotConsistent s0 a flag) :
    AgaveAuto.CallerSlotConsistent sA a flag := by
  unfold AgaveAuto.CallerSlotConsistent at hc ⊢
  rw [hALens]
  rcases hc with ⟨_, hEmp⟩ | ⟨cs, _, hFl, hK, hL, hFind⟩
  · exact Or.inl ⟨hEmp sA.mem hAbvA, fun mem hm => hEmp mem fun x hx => (hm x hx).trans (hAbvA x hx)⟩
  · exact Or.inr ⟨cs, hFind sA.mem hAbvA, hFl, hK, hL, fun mem hm =>
      hFind mem fun x hx => (hm x hx).trans (hAbvA x hx)⟩

private theorem cpiPrivilegesValid_selfAuth_4 {sA u : SvmState} {inv : CpiInvocation}
    {buf signersPtr : Ptr} {src mint dst : AccountView}
    (hBufPos : 0 < buf.toNat) (hBufHi : buf.toNat + 344 ≤ STACK_MEM_HI.toNat)
    (hMPtr : inv.metasPtr = buf + 40) (hMLen : inv.metasLen = 4)
    (hInfos : inv.infos = expectedCpiInfosList sA (buf + 104) [src, mint, dst, src])
    (hMetas : decodeCpiMetas u.mem inv.metasPtr 4 =
      expectedCpiMetasList [(src, 1, 0), (mint, 0, 0), (dst, 1, 0), (src, 0, 1)])
    (hPriv : inv.callerSlotPrivileges = sA.callerSlotPrivileges)
    (hCallerP : inv.callerProgramId = u.callerProgramId)
    (hSeedsEq : inv.seedsPtr = signersPtr ∧ inv.seedsLen = if signersPtr == 0 then 0 else 1)
    (hSlotsEq : inv.callerSlots = decodeCpiCallerSlots u.mem sA.callerSlotOrigDataLens)
    (hSeedsVal : cpiSignerSeedsValid u.mem inv = true)
    (hFlags : cpiMetaFlagsValid u.mem inv.metasPtr 4 = true)
    (hAbv : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → u.mem x = sA.mem x)
    (hSrcOk : AccPtrOk src) (hMintOk : AccPtrOk mint) (hDstOk : AccPtrOk dst)
    (hNd3 : ([src, mint, dst].map (accKey sA)).Nodup)
    (hSrcConW : AgaveAuto.CallerSlotConsistent sA src true)
    (hSrcConR : AgaveAuto.CallerSlotConsistent sA src false)
    (hMintCon : AgaveAuto.CallerSlotConsistent sA mint false)
    (hDstCon : AgaveAuto.CallerSlotConsistent sA dst true)
    (hSrcWr : accCallerWritable sA src = true) (hDstWr : accCallerWritable sA dst = true)
    (hAuth : accCallerSigner sA src = true ∨
      cpiSignedBySeeds u.mem u.callerProgramId (AccountView.keyPtr src)
        signersPtr (if signersPtr == 0 then 0 else 1) = true) :
    cpiPrivilegesValid u.mem inv = true := by
  have hStackLtAcc : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hAbvAcc : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → u.mem x = sA.mem x := fun x hx =>
    hAbv x (by omega)
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have hMNz : (inv.metasPtr == 0) = false := by
    rw [hMPtr]
    exact decide_eq_false (buf_add_ne_zero hBufPos (by omega))
  have hSelfEq : ∀ a, AccPtrOk a → memEq32 u.mem (AccountView.keyPtr a) (AccountView.keyPtr a) = true :=
    fun a ha => by
      have hK := accPtr_key_bounds ha
      rw [memEq32_of_above hK.1 hK.2 hK.1 hK.2 hAbvAcc, decide_eq_true rfl]
  have hNeEq : ∀ a b, AccPtrOk a → AccPtrOk b → accKey sA a ≠ accKey sA b →
      memEq32 u.mem (AccountView.keyPtr a) (AccountView.keyPtr b) = false := fun a b ha hb hNe => by
    have hKa := accPtr_key_bounds ha
    have hKb := accPtr_key_bounds hb
    rw [memEq32_of_above hKa.1 hKa.2 hKb.1 hKb.2 hAbvAcc]
    exact decide_eq_false hNe
  obtain ⟨hNeSM, hNeSD, hNeMD⟩ := nodup3_ne hNd3
  have hFind0 : inv.infos.find? (fun info => memEq32 u.mem info.keyPtr (AccountView.keyPtr src)) =
      some (expectedCpiInfo sA (buf + 104) src) := by
    rw [hInfos]
    simp [expectedCpiInfosList, expectedCpiInfo, hSelfEq src hSrcOk]
  have hFind1 : inv.infos.find? (fun info => memEq32 u.mem info.keyPtr (AccountView.keyPtr mint)) =
      some (expectedCpiInfo sA (buf + 104 + 56) mint) := by
    rw [hInfos]
    simp [expectedCpiInfosList, expectedCpiInfo, hNeEq src mint hSrcOk hMintOk hNeSM, hSelfEq mint hMintOk]
  have hFind2 : inv.infos.find? (fun info => memEq32 u.mem info.keyPtr (AccountView.keyPtr dst)) =
      some (expectedCpiInfo sA (buf + 104 + 56 + 56) dst) := by
    rw [hInfos]
    simp [expectedCpiInfosList, expectedCpiInfo, hNeEq src dst hSrcOk hDstOk hNeSD,
      hNeEq mint dst hMintOk hDstOk hNeMD, hSelfEq dst hDstOk]
  have hAuthB : (accCallerSigner sA src ||
      cpiSignedBySeeds u.mem inv.callerProgramId (AccountView.keyPtr src) inv.seedsPtr inv.seedsLen) = true := by
    rw [hCallerP, hSeedsEq.1, hSeedsEq.2]
    exact (Bool.or_eq_true _ _).mpr hAuth
  have hCheckMeta : ∀ (a : AccountView) (ip : Ptr) (w sg : UInt8),
      AccPtrOk a →
      inv.infos.find? (fun info => memEq32 u.mem info.keyPtr (AccountView.keyPtr a)) =
        some (expectedCpiInfo sA ip a) →
      AgaveAuto.CallerSlotConsistent sA a (w != 0) →
      (w ≠ 0 → accCallerWritable sA a = true) →
      (sg ≠ 0 → (accCallerSigner sA a ||
        cpiSignedBySeeds u.mem inv.callerProgramId (AccountView.keyPtr a) inv.seedsPtr inv.seedsLen) = true) →
      (if inv.callerSlots.isEmpty then
        match inv.infos.find? (fun info => memEq32 u.mem info.keyPtr (AccountView.keyPtr a)) with
        | none => false
        | some info =>
          let (origSigner, origWritable) := cpiCallerPrivileges inv.callerSlotPrivileges u.mem info
          (!(w != 0) || origWritable) &&
          (!(sg != 0) || origSigner ||
            cpiSignedBySeeds u.mem inv.callerProgramId info.keyPtr inv.seedsPtr inv.seedsLen)
      else
        match cpiCallerSlotLookup u.mem inv (AccountView.keyPtr a) with
        | none => false
        | some cs =>
          let hasInfo := cs.isExecutable ||
            (inv.infos.find? (fun info => memEq32 u.mem info.keyPtr (AccountView.keyPtr a))).isSome
          let (origSigner, origWritable) := cpiCallerPrivileges inv.callerSlotPrivileges u.mem cs.info
          hasInfo && (!(w != 0) || (origWritable && !cs.isExecutable)) &&
          (!(sg != 0) || origSigner ||
            cpiSignedBySeeds u.mem inv.callerProgramId cs.info.keyPtr inv.seedsPtr inv.seedsLen)) = true := by
    intro a ip w sg hAOk hFind hCon hWr hSg
    have hCP := cpiCallerPrivileges_expected (ip := ip) hAOk hAbvAcc
    rcases hCon with ⟨_, hEmp⟩ | ⟨cs, _, hFl, hK, hL, hFindCs⟩
    · simp only [hSlotsEq, hEmp u.mem hAbv, List.isEmpty_nil, ↓reduceIte, hFind]
      rw [hPriv, hCP]
      simp only [expectedCpiInfo, Bool.and_eq_true, Bool.or_eq_true]
      constructor
      · by_cases hw : w = 0
        · exact Or.inl (by simp [hw])
        · exact Or.inr (hWr hw)
      · by_cases hsg : sg = 0
        · exact Or.inl (Or.inl (by simp [hsg]))
        · rcases (Bool.or_eq_true _ _).mp (hSg hsg) with h1 | h2
          · exact Or.inl (Or.inr h1)
          · exact Or.inr h2
    · have hLookup : cpiCallerSlotLookup u.mem inv (AccountView.keyPtr a) = some cs := by
        unfold cpiCallerSlotLookup
        rw [hSlotsEq]
        exact hFindCs u.mem hAbv
      have hNotEmp : inv.callerSlots.isEmpty = false := by
        unfold cpiCallerSlotLookup at hLookup
        cases hCs : inv.callerSlots with
        | nil =>
          rw [hCs] at hLookup
          cases hLookup
        | cons _ _ => rfl
      have hInfoEq : cs.info.keyPtr = AccountView.keyPtr a ∧
          cs.info.lamportsPtr = a + ABI.accLamportsOffset := ⟨hK, hL⟩
      have hCsPriv : cpiCallerPrivileges inv.callerSlotPrivileges u.mem cs.info =
          (accCallerSigner sA a, accCallerWritable sA a) := by
        rw [hPriv, ← hCP]
        unfold cpiCallerPrivileges expectedCpiInfo
        rw [hInfoEq.1, hInfoEq.2]
      simp only [hNotEmp, Bool.false_eq_true, ↓reduceIte, hLookup, hFind, hCsPriv, hInfoEq.1,
        Option.isSome_some, Bool.or_true, Bool.true_and, Bool.and_eq_true, Bool.or_eq_true]
      constructor
      · by_cases hw : w = 0
        · exact Or.inl (by simp [hw])
        · rw [show (w != 0) = true from bne_iff_ne.mpr hw] at hFl
          simp only [Bool.not_true, Bool.false_or] at hFl
          exact Or.inr ⟨hWr hw, hFl⟩
      · by_cases hsg : sg = 0
        · exact Or.inl (Or.inl (by simp [hsg]))
        · rcases (Bool.or_eq_true _ _).mp (hSg hsg) with h1 | h2
          · exact Or.inl (Or.inr h1)
          · exact Or.inr h2
  unfold cpiPrivilegesValid
  rw [hSeedsVal, hMLen, hMNz, show (4 : UInt64).toNat = 4 from rfl, hFlags, hMetas]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    show decide ((4 : UInt64) > 255) = false by decide,
    show ((4 : UInt64) != 0) = true by decide,
    show ((4 : UInt64) == 0) = false by decide,
    Bool.true_and, Bool.or_self, expectedCpiMetasList, expectedCpiMeta,
    List.all_cons, List.all_nil, Bool.and_true]
  refine (Bool.and_eq_true _ _).mpr ⟨hCheckMeta src (buf + 104) 1 0 hSrcOk hFind0 hSrcConW
      (fun _ => hSrcWr) (fun h => absurd rfl h),
    (Bool.and_eq_true _ _).mpr ⟨hCheckMeta mint (buf + 104 + 56) 0 0 hMintOk hFind1 hMintCon
      (fun h => absurd rfl h) (fun h => absurd rfl h),
    (Bool.and_eq_true _ _).mpr ⟨hCheckMeta dst (buf + 104 + 56 + 56) 1 0 hDstOk hFind2 hDstCon
      (fun _ => hDstWr) (fun h => absurd rfl h),
    hCheckMeta src (buf + 104) 0 1 hSrcOk hFind0 hSrcConR
      (fun h => absurd rfl h) (fun _ => hAuthB)⟩⟩⟩

private theorem resolveKey_selfAuth_0 (s : SvmState) (ip : Ptr) (src mint dst : AccountView) :
    resolveKey (cpiInfoKey s.mem) (expectedCpiInfosList s ip [src, mint, dst, src]) (accKey s src) =
      some (expectedCpiInfo s ip src) := by
  have hK : cpiInfoKey s.mem (expectedCpiInfo s ip src) = accKey s src := memReadPubkey_eq_readPubkey s _
  simp [expectedCpiInfosList, resolveKey, hK]

private theorem resolveKey_selfAuth_2 (s : SvmState) (ip : Ptr) (src mint dst : AccountView)
    (h02 : accKey s src ≠ accKey s dst) (h12 : accKey s mint ≠ accKey s dst) :
    resolveKey (cpiInfoKey s.mem) (expectedCpiInfosList s ip [src, mint, dst, src]) (accKey s dst) =
      some (expectedCpiInfo s (ip + 112) dst) := by
  have hK : ∀ a p, cpiInfoKey s.mem (expectedCpiInfo s p a) = accKey s a := fun a p =>
    memReadPubkey_eq_readPubkey s _
  unfold resolveKey
  simp only [expectedCpiInfosList, List.find?, hK, u64_add_assoc, UInt64.reduceAdd]
  have hB0 : @BEq.beq Pubkey instBEqOfDecidableEq (accKey s src) (accKey s dst) = false := decide_eq_false h02
  have hB1 : @BEq.beq Pubkey instBEqOfDecidableEq (accKey s mint) (accKey s dst) = false := decide_eq_false h12
  have hB2 : @BEq.beq Pubkey instBEqOfDecidableEq (accKey s dst) (accKey s dst) = true := decide_eq_true rfl
  simp only [hB0, hB1, hB2]

private theorem cpiDataLensValid_selfAuth_4 {s0 sA u : SvmState} {inv : CpiInvocation}
    {prop : UInt64 → UInt8} {buf : Ptr} {src mint dst : AccountView} {amt : UInt64}
    (hBufHi : buf.toNat + 344 ≤ STACK_MEM_HI.toNat)
    (hInfos : inv.infos = expectedCpiInfosList sA (buf + 104) [src, mint, dst, src])
    (hAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → u.mem x = sA.mem x)
    (hSrcOk : AccPtrOk src) (hMintOk : AccPtrOk mint) (hDstOk : AccPtrOk dst)
    (hLensMax : ∀ a ∈ ([src, mint, dst] : List AccountView),
      sA.readU64 (a + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN)
    (hDisjHdr : ∀ a ∈ ([src, mint, dst] : List AccountView),
      ∀ k : UInt64, k.toNat < 8 →
        ¬ inSpanNat (AccountView.dataPtr src + 64) 8 (a + ABI.accDataLenOffset + k) ∧
        ¬ inSpanNat (AccountView.dataPtr dst + 64) 8 (a + ABI.accDataLenOffset + k))
    (hProp : TransferBalanceProposal s0 src dst amt u prop)
    (hStackPres : ∀ x, x.toNat < STACK_MEM_HI.toNat → prop x = u.mem x)
    (hDec : decodeCpiInfos u.mem (buf + 104) 4 =
      expectedCpiInfosList sA (buf + 104) [src, mint, dst, src]) :
    cpiDataLensValid u.mem prop inv (cpiActiveInfos u.mem inv) = true := by
  have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hDL4 : memReadU64 u.mem (buf + 104 + 16) = sA.readU64 (src + ABI.accDataLenOffset) ∧
      memReadU64 u.mem (buf + 104 + 56 + 16) = sA.readU64 (mint + ABI.accDataLenOffset) ∧
      memReadU64 u.mem (buf + 104 + 112 + 16) = sA.readU64 (dst + ABI.accDataLenOffset) ∧
      memReadU64 u.mem (buf + 104 + 168 + 16) = sA.readU64 (src + ABI.accDataLenOffset) := by
    simp only [decodeCpiInfos, expectedCpiInfosList, expectedCpiInfo, u64_add_assoc,
      UInt64.reduceAdd, List.cons.injEq] at hDec
    obtain ⟨h0, h1, h2, h3, _⟩ := hDec
    refine ⟨by simpa [u64_add_assoc, UInt64.reduceAdd] using congrArg CpiAccountInfo.dataLen h0, ?_, ?_, ?_⟩
    · simpa [u64_add_assoc, UInt64.reduceAdd] using congrArg CpiAccountInfo.dataLen h1
    · simpa [u64_add_assoc, UInt64.reduceAdd] using congrArg CpiAccountInfo.dataLen h2
    · simpa [u64_add_assoc, UInt64.reduceAdd] using congrArg CpiAccountInfo.dataLen h3
  have hDL4' : memReadU64 u.mem (buf + 104 + 16) = sA.readU64 (src + ABI.accDataLenOffset) ∧
      memReadU64 u.mem (buf + 160 + 16) = sA.readU64 (mint + ABI.accDataLenOffset) ∧
      memReadU64 u.mem (buf + 216 + 16) = sA.readU64 (dst + ABI.accDataLenOffset) ∧
      memReadU64 u.mem (buf + 272 + 16) = sA.readU64 (src + ABI.accDataLenOffset) := by
    refine ⟨hDL4.1, ?_, ?_, ?_⟩
    · simpa [u64_add_assoc, UInt64.reduceAdd] using hDL4.2.1
    · simpa [u64_add_assoc, UInt64.reduceAdd] using hDL4.2.2.1
    · simpa [u64_add_assoc, UInt64.reduceAdd] using hDL4.2.2.2
  apply cpiDataLensValid_active
  unfold cpiDataLensValid
  apply List.all_eq_true.mpr
  intro info hInfo
  suffices full : (info.dataLen == memReadU64 u.mem (info.lamportsPtr + 8) &&
      decide (info.dataLen ≤ MAX_ACCOUNT_DATA_LEN) &&
      memReadU64 prop (info.infoPtr + 16) == memReadU64 prop (info.lamportsPtr + 8) &&
      decide ((memReadU64 prop (info.infoPtr + 16)).toNat ≤
        info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat) &&
      decide (memReadU64 prop (info.infoPtr + 16) ≤ MAX_ACCOUNT_DATA_LEN)) = true by
    have len : (info.dataLen == memReadU64 u.mem (info.lamportsPtr + 8)) = true := by
      simp only [Bool.and_eq_true] at full
      exact full.1.1.1.1
    cases cpiMetaAllowsWrite u.mem inv info <;> cases memEq32 u.mem info.ownerPtr inv.progKeyPtr <;>
      simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    all_goals first | exact len | exact full
  have hCheckOne : ∀ (a : AccountView) (ip : Ptr), a ∈ ([src, mint, dst] : List AccountView) →
      AccPtrOk a → ip.toNat + 56 ≤ STACK_MEM_HI.toNat →
      memReadU64 u.mem (ip + 16) = sA.readU64 (a + ABI.accDataLenOffset) →
      info = expectedCpiInfo sA ip a →
      (info.dataLen == memReadU64 u.mem (info.lamportsPtr + 8) &&
        decide (info.dataLen ≤ MAX_ACCOUNT_DATA_LEN) &&
        memReadU64 prop (info.infoPtr + 16) == memReadU64 prop (info.lamportsPtr + 8) &&
        decide ((memReadU64 prop (info.infoPtr + 16)).toNat ≤
          info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat) &&
        decide (memReadU64 prop (info.infoPtr + 16) ≤ MAX_ACCOUNT_DATA_LEN)) = true := by
    intro a ip ha ma hIpHi hUInfo rfl
    have hLamp8 : a + ABI.accLamportsOffset + 8 = a + ABI.accDataLenOffset := by
      rw [u64_add_assoc]
      rfl
    have hOrig : memReadU64 u.mem (a + ABI.accLamportsOffset + 8) = sA.readU64 (a + ABI.accDataLenOffset) := by
      rw [hLamp8]
      exact memReadU64_add_eq_of_above (k := 80) rfl ma.1 (by
        have := ma.2
        omega) hAbv
    have hSlot : memReadU64 prop (a + ABI.accLamportsOffset + 8) = sA.readU64 (a + ABI.accDataLenOffset) := by
      rw [← hOrig]
      apply Token2022Cpi.read_congr
      intro k hk
      rw [hLamp8]
      exact hProp.2.2 _ (hDisjHdr a ha k hk).1 (hDisjHdr a ha k hk).2
    have hInfoLen : memReadU64 prop (ip + 16) = sA.readU64 (a + ABI.accDataLenOffset) := by
      rw [← hUInfo]
      apply Token2022Cpi.read_congr
      intro k hk
      have h16 : (16 : UInt64).toNat = 16 := rfl
      have hNW1 := u64_add_toNat_noWrap (a := ip) (b := 16) (by omega)
      have hNW2 := u64_add_toNat_noWrap (a := ip + 16) (b := k) (by omega)
      exact hStackPres _ (by omega)
    simp only [expectedCpiInfo, hOrig, hSlot, hInfoLen, beq_self_eq_true,
      decide_eq_true (Nat.le_add_right _ _), Bool.and_true, Bool.true_and]
    exact (Bool.and_eq_true _ _).mpr ⟨decide_eq_true (hLensMax a ha), decide_eq_true (hLensMax a ha)⟩
  have hSlotHi : ∀ k : UInt64, k.toNat + 56 ≤ 344 → (buf + k).toNat + 56 ≤ STACK_MEM_HI.toNat := by
    intro k hk
    rw [u64_add_toNat_noWrap (by omega)]
    omega
  rw [hInfos] at hInfo
  simp only [expectedCpiInfosList, List.mem_cons, List.not_mem_nil, or_false, u64_add_assoc,
    UInt64.reduceAdd] at hInfo
  rcases hInfo with rfl | rfl | rfl | rfl
  · exact hCheckOne src (buf + 104) (by simp) hSrcOk (hSlotHi 104 (by decide)) hDL4'.1 rfl
  · exact hCheckOne mint (buf + 160) (by simp) hMintOk (hSlotHi 160 (by decide)) hDL4'.2.1 rfl
  · exact hCheckOne dst (buf + 216) (by simp) hDstOk (hSlotHi 216 (by decide)) hDL4'.2.2.1 rfl
  · exact hCheckOne src (buf + 272) (by simp) hSrcOk (hSlotHi 272 (by decide)) hDL4'.2.2.2 rfl

/-- Constructive forward execution of `mirrorExecTransferChecked` for self-authority (`auth = src`)
    without requiring 4-account `nodup`! -/
theorem mirrorExecTransferChecked_selfAuth_fwd
    {tokProg src mint dst : AccountView} {accs4Ptr signersPtr : Ptr}
    {amt : UInt64} {decimals : UInt8} {s0 sA : SvmState}
    (geom : TransferViewsGeomSelfAuth s0 tokProg src mint dst)
    (hAH : sA.cpiHandler = s0.cpiHandler) (hAC : sA.callerProgramId = s0.callerProgramId)
    (hAPriv : sA.callerSlotPrivileges = s0.callerSlotPrivileges)
    (hASlot : sA.slot = s0.slot) (hATx : sA.txDataAllocated = s0.txDataAllocated)
    (hABase : sA.cpiBaselineMem = s0.cpiBaselineMem)
    (hALink : sA.linkedCalleeProgs = s0.linkedCalleeProgs)
    (hATrace : sA.cpiTrace = s0.cpiTrace)
    (hALens : sA.callerSlotOrigDataLens = s0.callerSlotOrigDataLens)
    (hALo : 345 ≤ sA.stackSp.toNat) (hAHi : sA.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAbvA : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → sA.mem x = s0.mem x)
    (hA0 : sA.readU64 accs4Ptr = src) (hA1 : sA.readU64 (accs4Ptr + 8) = mint)
    (hA2 : sA.readU64 (accs4Ptr + 16) = dst) (hA3 : sA.readU64 (accs4Ptr + 24) = src)
    (hSrcOwn : accOwner s0 src = accKey s0 tokProg)
    (hDstOwn : accOwner s0 dst = accKey s0 tokProg)
    (hSrcLen : 165 ≤ (s0.readU64 (src + ABI.accDataLenOffset)).toNat)
    (hDstLen : 165 ≤ (s0.readU64 (dst + ABI.accDataLenOffset)).toNat)
    (hSpSub : s0.stackSp - (s0.stackSp - (sA.stackSp - 344)) = sA.stackSp - 344)
    (hSeeds : ∀ u, CpiScratchFrame (sA.stackSp - 344) sA.stackSp sA u →
      let L := metasFirstLayout (sA.stackSp - 344)
        [(src, 1, 0), (mint, 0, 0), (dst, 1, 0), (src, 0, 1)]
        [src, mint, dst, src] signersPtr (if signersPtr == 0 then 0 else 1)
      cpiSignerSeedsValid u.mem (L.call.inv u) = true ∧
      (accCallerSigner s0 src = true ∨
        cpiSignedBySeeds u.mem u.callerProgramId src.keyPtr signersPtr
          (if signersPtr == 0 then 0 else 1) = true))
    (hCallee : TransferCalleeAdmits s0 tokProg src mint dst src amt decimals) :
    ∃ sPost, mirrorExecTransferChecked tokProg accs4Ptr amt decimals signersPtr sA = .ok () sPost ∧
      SplTransferFwdPost s0 sPost src dst amt (s0.stackSp - (sA.stackSp - 344)) := by
  have hStackLtAcc : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hAbvAcc : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sA.mem x = s0.mem x := fun x hx =>
    hAbvA x (by omega)
  let buf := sA.stackSp - 344
  have h344Val : (344 : UInt64).toNat = 344 := rfl
  have hBufSub : buf.toNat = sA.stackSp.toNat - 344 := u64_sub_toNat_noWrap (by omega)
  let entries : List MetaEntry := [(src, 1, 0), (mint, 0, 0), (dst, 1, 0), (src, 0, 1)]
  let views : List AccountView := [src, mint, dst, src]
  let sgCount : UInt64 := if signersPtr == 0 then 0 else 1
  let L := metasFirstLayout buf entries views signersPtr sgCount
  have hViewsOk : ∀ a ∈ views, AccPtrOk a := by
    intro a ha
    simp only [views, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact geom.srcOk
    · exact geom.mintOk
    · exact geom.dstOk
    · exact geom.srcOk
  have hViewsWin : ∀ a ∈ views, AccWindow a := fun a ha => (hViewsOk a ha).toWindow
  obtain ⟨u, hStepExec, wire, scU, mPtrEq, mLen4, hDataLen10, hFlags4, hOp12, hAmtU, hDecU,
      hUBaseA, hULinkA, hIxNz⟩ :=
    mirrorExec_stage_and_marshal (tokProg := tokProg) (src := src) (mint := mint) (dst := dst)
      (auth := src) (accs4Ptr := accs4Ptr) (signersPtr := signersPtr) (buf := buf) (amt := amt)
      (decimals := decimals) rfl hALo hAHi hA0 hA1 hA2 hA3 hViewsWin
  have hKeyEqA : ∀ a, AccPtrOk a → accKey sA a = accKey s0 a := fun a ma => key_eq_abv a ma.1 ma.2 hAbvAcc
  have hOwnEqA : ∀ a, AccPtrOk a → accOwner sA a = accOwner s0 a := fun a ma => owner_eq_abv a ma.1 ma.2 hAbvAcc
  have hLenEqA : ∀ a, AccPtrOk a →
      sA.readU64 (a + ABI.accDataLenOffset) = s0.readU64 (a + ABI.accDataLenOffset) := fun a ma =>
    (accHeader_eq_of_above ma.1 ma.2 hAbvAcc).1
  have hNd3A : ([src, mint, dst].map (accKey sA)).Nodup := by
    rw [List.map_congr_left fun a ha => hKeyEqA a (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl
      · exact geom.srcOk
      · exact geom.mintOk
      · exact geom.dstOk)]
    exact geom.nodup3
  have hCallerA : ∀ a ∈ views, CallerAccount sA a := fun a ha => by
    have hMem3 : a ∈ ([src, mint, dst] : List AccountView) := by
      simp only [views, List.mem_cons, List.not_mem_nil, or_false] at ha ⊢
      rcases ha with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl rfl
    have hC := geom.caller a hMem3
    have ma := hViewsOk a ha
    refine ⟨hC.1, hC.2.1, ?_⟩
    rw [hAPriv]
    simpa [hKeyEqA a ma, hOwnEqA a ma, hLenEqA a ma] using hC.2.2
  have hWrA : ∀ a, AccPtrOk a → accCallerWritable s0 a = true → accCallerWritable sA a = true :=
    fun a ma hw => (accCallerWritable_eq_of_above hAPriv ma.1 ma.2 hAbvAcc).trans hw
  have hSgA : ∀ a, AccPtrOk a → accCallerSigner s0 a = true → accCallerSigner sA a = true :=
    fun a ma hs => (accCallerSigner_eq_of_above hAPriv ma.1 ma.2 hAbvAcc).trans hs
  have hBufPos : 0 < buf.toNat := by omega
  have h104Nat : (104 : UInt64).toNat = 104 := rfl
  have hInfosNz : L.infosPtr ≠ 0 := buf_add_ne_zero hBufPos (by
    change buf.toNat + (104 : UInt64).toNat < 2 ^ 64
    omega)
  have hMLenNat : (L.call.inv u).metasLen.toNat = 4 := congrArg UInt64.toNat mLen4
  have hMetas4 : decodeCpiMetas u.mem (L.call.inv u).metasPtr 4 = expectedCpiMetasList entries := by
    have hM0 := wire.metas
    rw [hMLenNat] at hM0
    exact hM0
  have hPriv : cpiPrivilegesValid u.mem (L.call.inv u) = true :=
    cpiPrivilegesValid_selfAuth_4 (sA := sA) (u := u) (inv := L.call.inv u) (buf := buf)
      (signersPtr := signersPtr) hBufPos (by omega) mPtrEq mLen4 wire.infos hMetas4
      wire.privileges rfl ⟨rfl, rfl⟩ (by
        change decodeCpiCallerSlots u.mem u.callerSlotOrigDataLens =
          decodeCpiCallerSlots u.mem sA.callerSlotOrigDataLens
        rw [scU.origDataLens]) (hSeeds u scU).1 hFlags4
      (fun x hx => wire.above x (by omega)) geom.srcOk geom.mintOk geom.dstOk hNd3A
      (callerSlotConsistent_above hALens hAbvA geom.srcConW)
      (callerSlotConsistent_above hALens hAbvA geom.srcConR)
      (callerSlotConsistent_above hALens hAbvA geom.mintCon)
      (callerSlotConsistent_above hALens hAbvA geom.dstCon)
      (hWrA src geom.srcOk geom.srcWr) (hWrA dst geom.dstOk geom.dstWr)
      ((hSeeds u scU).2.elim (fun hs => Or.inl (hSgA src geom.srcOk hs)) Or.inr)
  have hAccInfosValid : cpiAccountInfosValid u.mem (L.call.inv u) = true := by
    refine cpiAccountInfosValid_of_all u.mem (L.call.inv u) ?_ ?_
    · rw [wire.infos]
      simp only [expectedCpiInfosList, List.all_cons, List.all_nil, Bool.and_true]
      exact (Bool.and_eq_true _ _).mpr ⟨expectedCpiInfo_pinned sA _ src (hCallerA src (by simp [views])),
        (Bool.and_eq_true _ _).mpr ⟨expectedCpiInfo_pinned sA _ mint (hCallerA mint (by simp [views])),
        (Bool.and_eq_true _ _).mpr ⟨expectedCpiInfo_pinned sA _ dst (hCallerA dst (by simp [views])),
          expectedCpiInfo_pinned sA _ src (hCallerA src (by simp [views]))⟩⟩⟩
    · have hInvPriv : (L.call.inv u).callerSlotPrivileges = sA.callerSlotPrivileges := wire.privileges
      rw [wire.infos, hInvPriv]
      simp only [expectedCpiInfosList, expectedCpiInfo, List.all_cons, List.all_nil, Bool.and_true]
      exact (Bool.and_eq_true _ _).mpr ⟨(hCallerA src (by simp [views])).2.2,
        (Bool.and_eq_true _ _).mpr ⟨(hCallerA mint (by simp [views])).2.2,
        (Bool.and_eq_true _ _).mpr ⟨(hCallerA dst (by simp [views])).2.2,
          (hCallerA src (by simp [views])).2.2⟩⟩⟩
  have hExpEq : ∀ a p, AccPtrOk a → expectedCpiInfo sA p a = expectedCpiInfo s0 p a := fun a p ma => by
    have hH := accHeader_eq_of_above ma.1 ma.2 hAbvAcc
    simp only [expectedCpiInfo, hH.1, hH.2.1, hH.2.2]
  have hInfosS0 : (L.call.inv u).infos = expectedCpiInfosList s0 (buf + 104) views := by
    rw [wire.infos]
    change expectedCpiInfosList sA (buf + 104) [src, mint, dst, src] =
      expectedCpiInfosList s0 (buf + 104) [src, mint, dst, src]
    simp only [expectedCpiInfosList, hExpEq src _ geom.srcOk,
      hExpEq mint _ geom.mintOk, hExpEq dst _ geom.dstOk]
  obtain ⟨prop, hCall0, hProp⟩ := hCallee u buf signersPtr (by omega) hBufPos
    (fun x hx => (wire.above x (by omega)).trans (hAbvAcc x hx))
    (scU.caller.trans hAC) (scU.privileges.trans hAPriv) wire.programPtr mPtrEq mLen4 wire.dataPtr
    hDataLen10 hInfosS0 hMetas4 hOp12 hAmtU hDecU hAccInfosValid hPriv (hSeeds u scU).2
  have hSrcSpan := geom.srcSpan
  have hDstSpan := geom.dstSpan
  have hInSpanAcc : ∀ acc : AccountView, AccPtrOk acc →
      (AccountView.dataPtr acc).toNat + 165 + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 →
      ∀ x, inSpanNat (AccountView.dataPtr acc + 64) 8 x → ACC_MEM_LO.toNat ≤ x.toNat := by
    intro acc ma hSp x hIn
    have hLo := ma.1
    have hHi := ma.2
    have hD : (AccountView.dataPtr acc).toNat = acc.toNat + 88 := dataPtr_toNat_of_lt (by omega)
    have h64 : (64 : UInt64).toNat = 64 := rfl
    have hNW := u64_add_toNat_noWrap (a := AccountView.dataPtr acc) (b := 64) (by omega)
    unfold inSpanNat at hIn
    omega
  have hStackPres : ∀ x, x.toNat < STACK_MEM_HI.toNat → prop x = u.mem x := fun x hx =>
    hProp.2.2 x (fun hin => absurd (hInSpanAcc src geom.srcOk (by omega) x hin) (by omega))
      (fun hin => absurd (hInSpanAcc dst geom.dstOk (by omega) x hin) (by omega))
  have hDL : cpiDataLensValid u.mem prop (L.call.inv u) (cpiActiveInfos u.mem (L.call.inv u)) = true :=
    cpiDataLensValid_selfAuth_4 (by omega) wire.infos (fun x hx => wire.above x (by omega))
      geom.srcOk geom.mintOk geom.dstOk
      (fun a ha => (hLenEqA a (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl
        · exact geom.srcOk
        · exact geom.mintOk
        · exact geom.dstOk)).symm ▸ geom.lensMax a ha)
      geom.disjHdr hProp hStackPres wire.infos
  have hCallA : sA.cpiHandler u.mem (L.call.inv u) = (0, prop) := hAH ▸ hCall0
  obtain ⟨prop', hDL', hCall', hBud⟩ := budget_of_stackPreserved wire prop hCallA hDL
    (hATx ▸ geom.txOk) hStackPres
  have hPropEq : prop' = prop := congrArg Prod.snd (hCall'.symm.trans hCallA)
  subst prop'
  have hCommit : cpiModeOf u (L.call.inv u) == .committed →
      cpiCommittedWritebackOk u.mem prop (L.call.inv u) = true := fun hCom => by
    have hProgBytes : memReadBytes u.mem (L.call.inv u).progKeyPtr 32 = pubkeyToBytes (accKey s0 tokProg) := by
      rw [wire.programPtr, memReadBytes_32_eq_pubkeyToBytes_mem]
      exact congrArg pubkeyToBytes (key_eq_abv tokProg geom.tokOk.1 geom.tokOk.2
        fun x hx => (wire.above x (by omega)).trans (hAbvAcc x hx))
    have hNotMem : memReadBytes u.mem (L.call.inv u).progKeyPtr 32 ∉ u.linkedCalleeProgs := by
      rw [hProgBytes, hULinkA, hALink]
      exact geom.unlinked
    have hDirect : cpiModeOf u (L.call.inv u) = .direct := by
      unfold cpiModeOf
      have hF : u.linkedCalleeProgs.contains (memReadBytes u.mem (L.call.inv u).progKeyPtr 32) = false := by
        cases hC : u.linkedCalleeProgs.contains (memReadBytes u.mem (L.call.inv u).progKeyPtr 32)
        · rfl
        · exact absurd (List.contains_iff_mem.mp hC) hNotMem
      rw [hF]
      rfl
    rw [hDirect] at hCom
    cases hCom
  have hBudU : let inv := L.call.inv u
      let used := u.txDataAllocated + cpiTotalDataIncrease u.mem prop inv (cpiActiveInfos u.mem inv)
      u.txDataAllocated ≤ used ∧ used ≤ MAX_TX_DATA_ALLOC := by
    dsimp only
    rw [scU.txAlloc]
    exact hBud
  have hVLenLe : views.length ≤ 255 := show 4 ≤ 255 by decide
  obtain ⟨sPost, hSys, ok⟩ := exec_forward (callerSlots := hCallerA) (err := id)
    wire hIxNz (fun _ => hInfosNz) hVLenLe hPriv hDL'
    (fun hSome => by
      rw [hUBaseA, hABase, geom.baseNone] at hSome
      cases hSome)
    hCall' hCommit hBudU
  have hFrameStep : AccountFrameAuto.StepFrame (writableByte L.call u) 344 sA sPost := by
    refine ⟨?_, ?_, ok.frame.slotEq.trans scU.slot⟩
    · intro x outside
      have above : sA.stackSp.toNat ≤ x.toNat := Nat.le_of_not_gt fun h => outside (Or.inl h)
      exact (ok.frame.mem x fun h => h.elim
        (fun h => by
          rw [scU.sp] at h
          omega)
        (fun hw => outside (Or.inr hw))).trans (wire.above x above)
    · have hs := ok.frame.stack
      change sA.stackSp.toNat - 344 ≤ sPost.stackSp.toNat ∧ sPost.stackSp.toNat ≤ sA.stackSp.toNat
      change u.stackSp.toNat ≤ sPost.stackSp.toNat ∧ sPost.stackSp.toNat ≤ u.stackSp.toNat at hs
      rw [scU.sp] at hs
      omega
  let spec : CpiForwardSpec sA u sPost L.call tokProg ⟨buf + 328, 10⟩ entries views 344 :=
    ⟨wire, ok, hFrameStep⟩
  have hPropSpec : proposal L.call u = prop := spec.handler_prop hCallA
  have h64Nat : (64 : UInt64).toNat = 64 := rfl
  have hSrcBalPost : splBalance sPost src = splBalance s0 src - amt := by
    have hWb := spec.writeback_view_owned_u64 (b := src) (i := 0) (w := 1) (sg := 0)
      (infoPtr := L.call.infosPtr) (off := 64) hAHi geom.srcOk.toWindow geom.tokOk.toWindow hViewsWin rfl
      (resolveKey_selfAuth_0 sA L.call.infosPtr src mint dst) (by decide)
      (hWrA src geom.srcOk geom.srcWr)
      ((hOwnEqA src geom.srcOk).trans (hSrcOwn.trans (hKeyEqA tokProg geom.tokOk).symm))
      ((hLenEqA src geom.srcOk).symm ▸ geom.srcSpan) ((hLenEqA src geom.srcOk).symm ▸ by omega)
    rw [hPropSpec] at hWb
    exact hWb.trans hProp.1
  obtain ⟨_, hNeSD, hNeMD⟩ := nodup3_ne hNd3A
  have hDstBalPost : splBalance sPost dst = splBalance s0 dst + amt := by
    have hWb := spec.writeback_view_owned_u64 (b := dst) (i := 2) (w := 1) (sg := 0)
      (infoPtr := L.call.infosPtr + 112) (off := 64) hAHi geom.dstOk.toWindow geom.tokOk.toWindow hViewsWin rfl
      (resolveKey_selfAuth_2 sA L.call.infosPtr src mint dst hNeSD hNeMD) (by decide)
      (hWrA dst geom.dstOk geom.dstWr)
      ((hOwnEqA dst geom.dstOk).trans (hDstOwn.trans (hKeyEqA tokProg geom.tokOk).symm))
      ((hLenEqA dst geom.dstOk).symm ▸ geom.dstSpan) ((hLenEqA dst geom.dstOk).symm ▸ by omega)
    rw [hPropSpec] at hWb
    exact hWb.trans hProp.2.1
  have hFramePost : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpanNat (AccountView.dataPtr src + 64) 8 x →
      ¬ inSpanNat (AccountView.dataPtr dst + 64) 8 x → sPost.mem x = s0.mem x := fun x hx hNS hND => by
    rw [spec.ok.writeback x, hPropSpec, hProp.2.2 x hNS hND, ite_self]
    exact (wire.above x (by omega)).trans (hAbvAcc x hx)
  have hTrace : sPost.cpiTrace.length = s0.cpiTrace.length + 1 := by
    rw [spec.ok.trace, scU.trace.trans hATrace, List.length_append]
    rfl
  obtain ⟨rc, sPost', hSys0, hReq⟩ := (bind_ok_iff ..).mp hSys
  obtain ⟨hRc, hEqPost⟩ := (require_ok_iff ..).mp hReq
  have hRc0 : rc = 0 := beq_iff_eq.mp hRc
  subst hRc0
  subst hEqPost
  obtain ⟨_, _, _, _, _, hSpEq, hHEq, hCEq, hSlEq, _, _, _⟩ :=
    sysInvokeSignedC_ok0_elim _ _ _ _ _ _ _ hSys0
  exact ⟨sPost, hStepExec.trans hSys, ⟨hSrcBalPost, hDstBalPost, hFramePost, hTrace,
    hSpEq.trans (scU.sp.trans hSpSub.symm), hHEq.trans (scU.handler.trans hAH),
    hCEq.trans (scU.caller.trans hAC), hSlEq.trans (scU.slot.trans hASlot)⟩⟩


end LeanSVM.Verify.DslSplSelfAuth
