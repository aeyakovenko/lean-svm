import LeanSVM.Verify.DslSplForwardCall

/-!
A token account that is its own authority pays. The proofs are those of `DslSplForward*`, where the authority is a
fourth account or the source (`TransferKeys`). Here they are stated for the source.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslSplSelfAuth

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.SplTransferAuto
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.CpiInvokeAuto.CpiMarshalForward
open LeanSVM.Verify.Token2022Cpi LeanSVM.Verify.DslSplForward LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.TxForward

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
  /-- A program recorded under the mint's key is the mint. -/
  mintRec  : OwnRecord s0 mint
  srcWr    : accCallerWritable s0 src = true
  dstWr    : accCallerWritable s0 dst = true
  srcSpan  : (AccountView.dataPtr src).toNat + (s0.readU64 (src + ABI.accDataLenOffset)).toNat +
    MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64
  dstSpan  : (AccountView.dataPtr dst).toNat + (s0.readU64 (dst + ABI.accDataLenOffset)).toNat +
    MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64
  lensMax  : ∀ a ∈ ([src, mint, dst] : List AccountView),
    s0.readU64 (a + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN
  disjHdr  : ∀ a ∈ ([src, mint, dst] : List AccountView),
    ∀ k : UInt64, k.toNat < 16 →
      ¬ inSpanNat (AccountView.dataPtr src + 64) 8 (a + ABI.accLamportsOffset + k) ∧
      ¬ inSpanNat (AccountView.dataPtr dst + 64) 8 (a + ABI.accLamportsOffset + k)
  txOk     : s0.txDataAllocated ≤ MAX_TX_DATA_ALLOC
  baseNone : s0.cpiBaselineMem = none
  unlinked : pubkeyToBytes (accKey s0 tokProg) ∉ s0.linkedCalleeProgs

theorem TransferViewsGeomSelfAuth.accounts {s0 : SvmState} {tokProg src mint dst : AccountView}
    (geom : TransferViewsGeomSelfAuth s0 tokProg src mint dst) : TransferAccounts s0 tokProg src mint dst src :=
  have listed (a : AccountView) (ha : a ∈ ([src, mint, dst, src] : List AccountView)) :
      a ∈ ([src, mint, dst] : List AccountView) := by
    simpa [or_comm, or_left_comm] using ha
  { geom with
    authOk := geom.srcOk
    caller := fun a ha => geom.caller a (listed a ha)
    srcCon := geom.srcConW
    authCon := geom.srcConR
    authRec := .of_noProgramRecord geom.srcConW.plain.2
    lensMax := fun a ha => geom.lensMax a (listed a ha)
    disjHdr := fun a ha => geom.disjHdr a (listed a ha) }

theorem nodup3_ne {α : Type} {a0 a1 a2 : α}
    (h : ([a0, a1, a2] : List α).Nodup) : a0 ≠ a1 ∧ a0 ≠ a2 ∧ a1 ≠ a2 := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  exact ⟨h.1.1, h.1.2, h.2.1⟩

/-- Constructive forward execution of `mirrorExecTransferChecked` for self-authority (`auth = src`). -/
theorem mirrorExecTransferChecked_selfAuth_fwd
    {tokProg src mint dst : AccountView} {accs4Ptr signersPtr : Ptr}
    {amt : UInt64} {decimals : UInt8} {s0 sA : SvmState}
    (geom : TransferViewsGeomSelfAuth s0 tokProg src mint dst)
    (hAH : sA.cpiHandler = s0.cpiHandler) (hAC : sA.callerProgramId = s0.callerProgramId)
    (hAPriv : sA.callerSlotPrivileges = s0.callerSlotPrivileges)
    (hASlot : sA.slot = s0.slot) (hATx : sA.txDataAllocated = s0.txDataAllocated)
    (hABase : sA.cpiBaselineMem = s0.cpiBaselineMem)
    (_hALink : sA.linkedCalleeProgs = s0.linkedCalleeProgs)
    (hATrace : sA.cpiTrace = s0.cpiTrace)
    (hALens : sA.callerSlots = s0.callerSlots)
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
      SplTransferFwdPost s0 sPost src dst amt (s0.stackSp - (sA.stackSp - 344)) :=
  mirrorExecTransferChecked_fwd_keys geom.accounts (.self geom.nodup3) hAH hAC hAPriv hASlot hATx hABase _hALink hATrace
    hALens hALo hAHi hAbvA hA0 hA1 hA2 hA3 hSrcOwn hDstOwn hSrcLen hDstLen hSpSub hSeeds hCallee

/-- Constructive forward execution of 3-seed PDA-signed `CPI.tokenTransferCheckedSigned`
    for self-authority (`auth = src`). -/
theorem tokenTransferCheckedSigned_selfAuth_fwd_core
    {tokProg src mint dst : AccountView} {amt : UInt64} {decimals : UInt8}
    {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8} {s0 : SvmState}
    (geom : TransferViewsGeomSelfAuth s0 tokProg src mint dst)
    (hSpLo : 449 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSeedLo : ACC_MEM_LO.toNat ≤ keySeedPtr.toNat) (hSeedNW : keySeedPtr.toNat + 32 < 2 ^ 64)
    (hProgLen : s0.callerProgramId.length = 32)
    (hSrcOwn : accOwner s0 src = accKey s0 tokProg)
    (hDstOwn : accOwner s0 dst = accKey s0 tokProg)
    (hSrcLen : 165 ≤ (s0.readU64 (src + ABI.accDataLenOffset)).toNat)
    (hDstLen : 165 ≤ (s0.readU64 (dst + ABI.accDataLenOffset)).toNat)
    (hDer : pdaDerive (pda3SeedsBytes tagU32 (readPubkey s0 keySeedPtr) bump) s0.callerProgramId =
      pubkeyToBytes (accKey s0 src))
    (hOff : ConcreteIsOffCurvePda (accKey s0 src))
    (hCallee : TransferCalleeAdmits s0 tokProg src mint dst src amt decimals) :
    ∃ sPost, CPI.tokenTransferCheckedSigned tokProg src mint dst src amt decimals tagU32
      keySeedPtr bump s0 = .ok () sPost ∧ SplTransferFwdPost s0 sPost src dst amt 448 :=
  tokenTransferCheckedSigned_fwd_core_keys geom.accounts (.self geom.nodup3) hSpLo hSpHi hSeedLo hSeedNW
    hProgLen hSrcOwn hDstOwn hSrcLen hDstLen hDer hOff hCallee

/-- Semantic preconditions for classic SPL Token v1 self-authority (`auth = src`) `TransferChecked`.
    Drops `srcNoDel`: allows any delegate as long as `delegate ≠ src.key`. -/
structure SplV1SelfAuthPre (s0 : SvmState) (tokProg src mint dst : AccountView)
    (amt : UInt64) (decimals : UInt8) : Prop where
  tokKey        : accKey s0 tokProg = splTokenProgId
  srcOwn        : accOwner s0 src = splTokenProgId
  dstOwn        : accOwner s0 dst = splTokenProgId
  mintOwn       : accOwner s0 mint = splTokenProgId
  srcLen        : s0.readU64 (src + ABI.accDataLenOffset) = 165
  dstLen        : s0.readU64 (dst + ABI.accDataLenOffset) = 165
  mintLen       : s0.readU64 (mint + ABI.accDataLenOffset) = 82
  mintSpan      : (AccountView.dataPtr mint).toNat + 82 < 2 ^ 64
  mintInit      : s0.mem (AccountView.dataPtr mint + 45) = 1
  mintDec       : s0.mem (AccountView.dataPtr mint + 44) = decimals
  srcState      : s0.mem (AccountView.dataPtr src + 108) = 1
  dstState      : s0.mem (AccountView.dataPtr dst + 108) = 1
  srcNotNative  : s0.readU32 (AccountView.dataPtr src + 109) = 0
  dstNotNative  : s0.readU32 (AccountView.dataPtr dst + 109) = 0
  srcMint       : readPubkey s0 (AccountView.dataPtr src) = accKey s0 mint
  dstMint       : readPubkey s0 (AccountView.dataPtr dst) = accKey s0 mint
  srcSelfAuth   : readPubkey s0 (AccountView.dataPtr src + 32) = accKey s0 src
  srcNotDelAuth : s0.readU32 (AccountView.dataPtr src + 72) = 1 →
    readPubkey s0 (AccountView.dataPtr src + 76) ≠ accKey s0 src
  balLe         : amt.toNat ≤ (splBalance s0 src).toNat
  noOv          : (splBalance s0 dst).toNat + amt.toNat < 2 ^ 64
  disjBal       : apart (AccountView.dataPtr src + 64) 8 (AccountView.dataPtr dst + 64) 8

theorem not_matching_delegate {u s0 : SvmState} {src : AccountView}
    (hSrcD : ACC_MEM_LO.toNat ≤ (AccountView.dataPtr src).toNat ∧
      (AccountView.dataPtr src).toNat + 165 < 2 ^ 64)
    (hSrcK : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr src).toNat ∧
      (AccountView.keyPtr src).toNat + 32 < 2 ^ 64)
    (hAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → u.mem x = s0.mem x)
    (hNotDel : s0.readU32 (AccountView.dataPtr src + 72) = 1 →
      readPubkey s0 (AccountView.dataPtr src + 76) ≠ accKey s0 src) :
    (memReadU32 u.mem (AccountView.dataPtr src + 72) == 1 &&
      memEq32 u.mem (AccountView.dataPtr src + 76) (AccountView.keyPtr src)) = false :=
  no_matching_delegate hSrcD hSrcK hAbv (Decidable.not_or_of_imp hNotDel)

/-- Classic SPL Token v1 self-authority (`auth = src`) callee obligation under `defaultCpiHandler`
    OR `token2022CpiHandler` (no `srcNoDel` required!). -/
theorem splV1_selfAuth_callee_admits {s0 : SvmState} {tokProg src mint dst : AccountView}
    {amt : UInt64} {decimals : UInt8}
    (hHand : s0.cpiHandler = defaultCpiHandler ∨ s0.cpiHandler = token2022CpiHandler)
    (geom : TransferViewsGeomSelfAuth s0 tokProg src mint dst)
    (pre : SplV1SelfAuthPre s0 tokProg src mint dst amt decimals) :
    TransferCalleeAdmits s0 tokProg src mint dst src amt decimals :=
  splV1_callee_admits_keys (fun mem inv modelled => by
      rcases hHand with hD | h22
      · rw [hD]
      · rw [h22]
        refine token2022CpiHandler_agree_default mem inv fun hT22 => ?_
        have other := Token2022Cpi.distinctPrograms hT22
        exact modelled.elim (fun system => other.2 system.1) fun token => other.1 token.1)
    geom.accounts (.self geom.nodup3)
    { pre with srcAuth := pre.srcSelfAuth, noDelegate := Decidable.not_or_of_imp pre.srcNotDelAuth }

theorem TxSlotBundle.transferViewsGeomSelfAuth_of_mid {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} {n : Nat}
    (b : TxSlotBundle c ms sg ix pid n) {dirty : List Nat} {mid : SvmState}
    {iTok iSrc iMint iDst : Fin n}
    (hPre : MemStackOr b.sPre mid (b.inDirtyDataSlots dirty))
    (hPriv : mid.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (hOrig : mid.callerSlots = b.sPre.callerSlots)
    (hNdTok : b.nonDup iTok = true) (hNdSrc : b.nonDup iSrc = true)
    (hNdMint : b.nonDup iMint = true) (hNdDst : b.nonDup iDst = true)
    (hNodup3 : ([iSrc, iMint, iDst] : List (Fin n)).Nodup)
    (hSrcWr : metaIsWritable ms (b.key iSrc) = true)
    (hDstWr : metaIsWritable ms (b.key iDst) = true)
    (hSrcNonExec : (b.acct iSrc).executable = false)
    (hDstNonExec : (b.acct iDst).executable = false)
    (hLensMax : ∀ j ∈ ([iSrc, iMint, iDst] : List (Fin n)), (b.acct j).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat)
    (hTxOk : mid.txDataAllocated ≤ MAX_TX_DATA_ALLOC)
    (hBaseNone : mid.cpiBaselineMem = none)
    (hUnlinked : pubkeyToBytes (b.key iTok) ∉ mid.linkedCalleeProgs) :
    TransferViewsGeomSelfAuth mid (b.slotPtr iTok.val) (b.slotPtr iSrc.val)
      (b.slotPtr iMint.val) (b.slotPtr iDst.val) :=
  have accounts := TxSlotBundle.transferAccounts_of_mid b (iAuth := iSrc) hPre hPriv hOrig hNdTok hNdSrc hNdMint hNdDst
    hNdSrc hSrcWr hDstWr hSrcNonExec hDstNonExec (fun j hj => hLensMax j (by simpa [or_comm, or_left_comm] using hj))
    hTxOk hBaseNone hUnlinked
  have listed (a : AccountView) (ha : a ∈ ([b.slotPtr iSrc.val, b.slotPtr iMint.val, b.slotPtr iDst.val] :
      List AccountView)) := List.mem_append_left [b.slotPtr iSrc.val] ha
  { accounts with
    caller := fun a ha => accounts.caller a (listed a ha)
    nodup3 := slot_keys_nodup_mid b hPre (is := [iSrc, iMint, iDst]) (by simp [hNdSrc, hNdMint, hNdDst]) hNodup3
    srcConW := accounts.srcCon
    srcConR := accounts.authCon
    lensMax := fun a ha => accounts.lensMax a (listed a ha)
    disjHdr := fun a ha => accounts.disjHdr a (listed a ha) }

end LeanSVM.Verify.DslSplSelfAuth
