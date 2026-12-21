import LeanSVM.Svm.Spec
import LeanSVM.Svm.WitnessKit
import LeanSVM.Verify.Query
import LeanSVM.Verify.VerifiedHandler
import LeanSVM.Verify.VerifiedCpiHandler
import LeanSVM.Verify.DslArith
import LeanSVM.Verify.DslEvent
import LeanSVM.Verify.DslLoop
import LeanSVM.Verify.DslMultiWrite
import LeanSVM.Verify.DslBranch
import LeanSVM.Verify.DslCpiEffect
import LeanSVM.Verify.DslCpiEffectExt
import LeanSVM.Verify.DslLifecycle
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.DslLedger
import LeanSVM.Verify.DslLedgerExt
import LeanSVM.Verify.DslTrailAndMatcher
import LeanSVM.Verify.DslTrailAndMatcherExt
import LeanSVM.Verify.DslCpiTraceErr
import LeanSVM.Verify.DslLiveness
import LeanSVM.Verify.DslPdaAndDelta
import LeanSVM.Verify.DslSplForward
import LeanSVM.Verify.DslSubWordAndSize
import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.Simd0460Bridge
import LeanSVM.Verify.DslFeeds
import LeanSVM.Verify.DslFeedsChainlink
import LeanSVM.Verify.DslCpiBind
import LeanSVM.Verify.DslIxSysvar
import LeanSVM.Verify.DslIxOpt
import LeanSVM.Verify.DslSpecN
import LeanSVM.Verify.DslPlanRefine

/-!
# LeanSVM.Svm.Decl

Thin declarative handler and query surface for `lean-svm` programs (`lean-svm#124`).

## Audit Boundary
- **Audited surface (statements and declarations):** programs using the declarative DSL in
  `<Prog>.Impl.*` and `<Prog>.Audit.*` import `LeanSVM.Svm.Decl` to write `Query`,
  `VerifiedHandler`, `VerifiedHandler2`, `VerifiedCpiHandler2`, and `VerifiedCloseHandler`
  declarations without pulling in tactical proof automation or compiler validators.
- **Kernel-checked proof bodies:** soundness theorems inside `LeanSVM.Verify.Query`,
  `LeanSVM.Verify.VerifiedHandler`, and `LeanSVM.Verify.VerifiedCpiHandler` are checked by the
  Lean 4 kernel under `[propext, Classical.choice, Quot.sound]` and do not expand the statement
  audit surface.
-/

set_option autoImplicit false

namespace LeanSVM.Svm.Decl

/-! ### Declarative Query Surface -/

abbrev QueryInputs := LeanSVM.Verify.Query.Inputs
abbrev QueryCursor := LeanSVM.Verify.Query.Cursor
abbrev QueryDecodes := @LeanSVM.Verify.Query.Decodes
abbrev QueryScalar := LeanSVM.Verify.Query.Scalar
abbrev QueryFits := @LeanSVM.Verify.Query.Fits

export LeanSVM.Verify (Query)

/-! ### Verified Local Handler Surface -/

export LeanSVM.Verify.VerifiedHandler (AccountSpec VerifiedHandler VerifiedHandler2)

/-! ### Verified CPI & Account-Close Handler Surface -/

export LeanSVM.Verify.VerifiedCpiHandler
  (VerifiedCpiHandler2 VerifiedCloseHandler guardContract ofExcept Exact
   SplAuthKind SplTransferCall splAfter)

/-! ### Declarative DSL Kits (`DslArith`, `DslEvent`, `DslLoop`, `DslMultiWrite`, `DslBranch`,
        `DslCpiEffect`, `DslLifecycle`, `DslGenericEntry`, `DslLedger`, `DslTrailAndMatcher`) -/

export LeanSVM.Verify.DslArith
  (BPS_DENOM checkedAdd checkedSub checkedMul checkedDiv mulDivFloor mulDivCeil
   bpsFloor bpsCeil satSub requireLe requireLt requireEq requireNe requirePos
   pubkeyEq4 pubkeyEq4_eq_beq pubkeyEq4_eq_true_iff requirePubkeyEq4)

export LeanSVM.Verify.DslEvent
  (DeclEvent UpdateEv VerifiedHandlerEv verifiedBody verifiedBody_eq
   slot2 slot3 slot4 slot5)

export LeanSVM.Verify.DslLoop (SlotTable verifiedLoop verifiedLoop_eq)

export LeanSVM.Verify.DslMultiWrite
  (UpdateN VerifiedHandlerN UpdateNEv VerifiedHandlerNEv
   Update3 Update4 VerifiedHandler3 VerifiedHandler4 vec3 vec4)

export LeanSVM.Verify.DslBranch
  (BranchUpdateN BranchHandlerN BranchUpdateNEv BranchHandlerNEv
   BranchHandler1 BranchHandler2 BranchHandler3 BranchHandler4
   condWrites whenWrites appendWrites condEvent condDeclEvent condScalar vec1 vec2)

export LeanSVM.Verify.DslCpiEffect
  (TOKEN2022_ATA_SIZE requirePubkeyEq requireTokenAccount2022 requireSafeCollateralMint
   CalleePostSpec CpiEffect VerifiedCpiEffectHandler)

export LeanSVM.Verify.DslCpiEffectExt
  (allSlotsClockPred VerifiedCpiClockHandler)

export LeanSVM.Verify.DslLifecycle
  (MAX_REALLOC_INCREASE VerifiedCreateHandler VerifiedReallocHandler)

export LeanSVM.Verify.DslGenericEntry (parsePrefixFlat withPrefixFlat)

export LeanSVM.Verify.DslLedger (KeyedLedger LedgerSpec SvmLedgerSpec vaultSplBalance)

export LeanSVM.Verify.DslLedger.MultiOpLedger
  (SvmOpVc VaultPdaGuarded AllProgOwned ChainLedgerInv SvmContribProtected)

export LeanSVM.Verify.DslLedgerExt
  (handlerNFootprint handlerNEvFootprint branchNFootprint DslLedgerStep DslLedgerReach
   verifiedHandlerN_preserves_solvency verifiedHandlerNEv_preserves_solvency
   branchHandlerN_preserves_solvency verifiedCpiEffect_spl2022_preserves_solvency
   verifiedCpiClock_spl2022_preserves_solvency token2022_cpi_vault_solvency_step
   dslLedgerReach_preserves_solvency)

export LeanSVM.Verify.DslTrailAndMatcher
  (DupRole withPrefixWithDup parsePrefixWithDup
   TrailCursor TrailCheck TrailPred trailAllFreshWord trailFindByKeyPtr
   CounterpartySpec MatcherAssumption MatcherQuote MatcherCpiRead)

export LeanSVM.Verify.DslTrailAndMatcherExt
  (matcherReadQuote matcherCpi_backward_with_assumption matcherCpi_forward_with_assumption
   verifiedHandlerN_entryWithDup_backward_ok)

export LeanSVM.Verify.DslCpiTraceErr
  (PreservesCpiTraceErr PreservesCpiTraceBoth PureErr PureBoth
   CpiTraceBothSafe CpiTraceErrSafe CpiEffectErrTraceSafe)

export LeanSVM.Verify.DslLiveness
  (ReachChain LivenessStage TxStepSpec LivenessEvent DslChainStep DslChainReach SvmStep
   composeLiveness composeLiveness2 composeLiveness3 composeLiveness4 composeLivenessN
   slotAdvanceStep dslStep dslCpiStep dslContractStep
   delayedExitLiveness delayedExitLiveness_exact delayedExitLiveness_after_external
   chainStep_of_dslChainStep chainTrace_of_dslChainReach)

export LeanSVM.Verify.DslPdaAndDelta
  (PdaSpec expectedPdaBytes writePdaMarker requirePdaEq
   expectedPdaBytes_eq_crypto requirePdaEq_ok_iff requirePdaEq_ok_frame
   optAccountWhen optAccountWhen_ok_iff optAccountWhenCheck optAccountWhenCheck_ok_iff
   cpiReadBeforeAfter cpiReadBeforeAfter_ok_iff
   balanceDeltaAcrossCpi balanceDeltaAcrossCpi_ok_iff
   balanceDeltaAcrossCpi_eq_token2022_transferChecked)

export LeanSVM.Verify.DslSplForward
  (SafeDistinct verify_cpi_state_distinct
   SplChainPreV1 ChainAcct2022Layout SplChainPre2022 SplModelPred
   verifiedCpiHandler2_spl_iff verifiedCpiEffect_spl_iff verifiedCpiEffect_spl2022_iff)

export LeanSVM.Verify.DslSubWordAndSize
  (requireExactSize requireMaxSize ExactAccountSpec requireExactSizes
   withExactSizes withExactSizesEv withExactSizesCpi2
   patchWordU8 patchWordU16 patchWordU32 putU8 putU16 putU32
   patchU8_byte putU8_read_self putU8_read_other_byte
   patchU16_byte putU16_read_self putU16_read_other_byte
   patchU32_byte putU32_read_self putU32_read_other_byte
   apply_putU8_byte apply_putU16_read_self apply_putU32_read_self)

export LeanSVM.Verify.DslPubkeyQuery
  (pubkeyField argPubkey argPubkeyAt
   pubkeyFieldEqConst pubkeyFieldIsZero pubkeyFieldNonZero
   keyEqConst keyIsZero keyNonZero
   requirePubkeyFieldEqConst requirePubkeyFieldIsZero requirePubkeyFieldNonZero
   requireKeyEqConst requireKeyIsZero requireKeyNonZero
   putPubkey putPubkey_fits apply_putPubkey_read_self apply_putPubkey_read_other_byte
   apply_putPubkey_preserves_other_u64 apply_putPubkey_preserves_other_pubkey)

export LeanSVM.Verify.Simd0460
  (StrictError StrictState StrictStep StrictM
   runStrictDataReads StrictDataReadSafe
   strictDataReadSafe_of_ok strictDataReadSafe_of_programError
   not_strictDataReadSafe_of_accessViolation
   loadWith_accessViolation_of_past_end loadU64_accessViolation_of_past_end
   loadU8_accessViolation_of_past_end
   storeU64_grows_single_region storeU64_shared_txDelta_two_regions
   storeU64_accessViolation_of_not_writable
   StrictDecodes StrictQuery
   mem_regionsOfTx_of_nonDup mem_regionsOfTx_iff
   poisonSlotGrowthReserve GrowthReserveIndependent
   decodeSlots_poisonSlotGrowthReserve)

abbrev strictDecodesOfTxSlotBundle := @LeanSVM.Verify.Simd0460.StrictDecodes.ofTxSlotBundle
abbrev verifiedHandlerSimd0460ReadSafe := @LeanSVM.Verify.Simd0460.VerifiedHandler.simd0460_read_safe
abbrev verifiedHandlerEvSimd0460ReadSafe := @LeanSVM.Verify.Simd0460.VerifiedHandlerEv.simd0460_read_safe
abbrev verifiedHandlerStrictDataReadSafe :=
  @LeanSVM.Verify.Simd0460.VerifiedHandler.strictDataReadSafe_of_strictQuery
abbrev verifiedHandlerEvStrictDataReadSafe :=
  @LeanSVM.Verify.Simd0460.VerifiedHandlerEv.strictDataReadSafe_of_strictQuery

export LeanSVM.Verify.DslFeeds
  (u64ToI64 u32ToI32 u128ToI128 isPosI64 isNonNegI64 isPosI128
   FeedFreshSlot requireFreshSlot FeedFreshTimeSkew requireFreshTimeSkew
   FeedFreshTime requireFreshTime PythConfBpsOk requirePythConfBps ViewDataMatches
   PYTH_V2_DISCRIMINATOR PYTH_V2_VER_FULL PythV2Layout pythV2FullLayout PythV2Reading
   decodePythV2 readPythV2View queryPythV2 PythV2Valid requireValidPythV2
   CHAINLINK_HEADER_TOTAL CHAINLINK_ENTRY_SIZE CHAINLINK_VERSION_OFF CHAINLINK_VERSION_OCR2
   CHAINLINK_DECIMALS_OFF CHAINLINK_LATEST_ROUND_OFF CHAINLINK_LIVE_LENGTH_OFF
   CHAINLINK_LIVE_CURSOR_OFF CHAINLINK_ENTRY_SLOT_OFF CHAINLINK_ENTRY_TIMESTAMP_OFF
   CHAINLINK_ENTRY_ANSWER_LO_OFF CHAINLINK_ENTRY_ANSWER_HI_OFF
   chainlinkRingIndex chainlinkEntryOff ChainlinkReading ChainlinkOcr2Fits
   decodeChainlinkOcr2 readChainlinkOcr2View queryChainlinkOcr2 ChainlinkValid requireValidChainlink
   SwitchboardV2AggregatorLayout switchboardV2AggregatorLayout
   SwitchboardV2Reading SwitchboardV2AggregatorReading
   decodeSwitchboardV2Aggregator readSwitchboardV2AggregatorView querySwitchboardV2Aggregator
   SwitchboardV2Valid requireValidSwitchboardV2
   SwitchboardOnDemandLayout switchboardOnDemandLayout SwitchboardOnDemandReading
   decodeSwitchboardOnDemand querySwitchboardOnDemand)

export LeanSVM.Verify.DslCpiBind
  (BoundMetaEntry invokeBoundSigned BoundCpiTrace BoundCpiSpec SeedPartsValid
   invokeBoundSigned_spec invokeBoundSigned_rejects_wrong_target)

export LeanSVM.Verify.DslIxSysvar
  (sysvarInstructionsId byteArrayReadU16 requireIxSysvar queryU16
   ixSysvarNumInstructions ixSysvarCurrentIndex ixSysvarEntryOffset
   IxSysvarEntry decodeIxSysvarEntry decodeIxSysvarDataByte decodeIxSysvarDataWord
   IxSysvarEntryFits IxSysvarCurrentProgEq IxSysvarSiblingProgEq
   queryIxSysvarNumInstructions queryIxSysvarCurrentIndex queryIxSysvarEntry
   queryIxSysvarCurrentEntry queryIxSysvarDataByte queryIxSysvarDataWord
   readViewU16 readIxSysvarNumInstructionsView readIxSysvarEntryOffsetView)

export LeanSVM.Verify.DslIxOpt
  (ixOptU64 ixOptPubkey ixOptU8 IxSliceMatches IxReader)

export LeanSVM.Verify.DslSpecN
  (slot6 slot7 slot8 unpack6 unpack7 unpack8 specs6 specs7 specs8 specsFin
   KeysDistinct SafeDistinctUpdate2 SafeDistinctUpdateN
   runFlat6 runFlat7 runFlat8 keysDistinct_of_prefix_nodup)

export LeanSVM.Verify.DslPlanRefine
  (VerifiedTailHandler)

/-- Declarative `Query.Inputs` over the canonical `n`-account transaction prefix. -/
def prefixInputs {n : Nat} (c : LeanSVM.Verify.Chain) (metas : List LeanSVM.Verify.TxAccMeta)
    (signers : List LeanSVM.Verify.Pubkey) (ix : ByteArray) (pid : LeanSVM.Verify.Pubkey)
    (hLen : n ≤ metas.length) : QueryInputs (Fin n) :=
  LeanSVM.Verify.Query.inputs c metas signers ix pid
    (LeanSVM.Verify.VerifiedHandler.prefixIndex n hLen)

/-- Declarative safety predicate (`distinct` targets, writable, program-owned, in-bounds writes)
    for a `VerifiedCpiHandler2`. -/
def VerifiedCpiHandler2.isSafe {ι α β : Type} {len : UInt64}
    (h : VerifiedCpiHandler2 ι len α β) : Prop :=
  h.toCpiUpdate2.Safe

/-- Declarative serialized-transaction execution predicate for a `VerifiedCpiHandler2` on a
    canonical `n`-account prefix: runs `h.entry` from `serializeTx c metas signers ix pid` with
    constant clock `slot` and returns the committed `Chain` via `commitTx`. -/
def VerifiedCpiHandler2.execPrefixOk {n : Nat} {len : UInt64} {α β : Type}
    (h : VerifiedCpiHandler2 (Fin n) len α β) (slot dupErr : UInt64)
    (c cPost : LeanSVM.Verify.Chain) (metas : List LeanSVM.Verify.TxAccMeta)
    (signers : List LeanSVM.Verify.Pubkey) (ix : ByteArray) (pid : LeanSVM.Verify.Pubkey) : Prop :=
  ∃ post : LeanSVM.SvmState,
    h.entry (pure slot) dupErr LeanSVM.Verify.ACC_MEM_LO
      (LeanSVM.Verify.serializeTx c metas signers ix pid) = .ok () post ∧
    cPost = LeanSVM.Verify.commitTx c metas signers post

/-! ### Semantic Witness & Trace-Invariant Combinators -/

export LeanSVM.Svm (Witnessed Witnessed.of_promise Reach.preserves_inv)

/-! ### Fast Concrete Witness Builders -/

export LeanSVM.Svm.WitnessKit
  (mkZeroBytes u16ToLeBytes u32ToLeBytes u64ToLeBytes pubkeyToBytes
   patchBytes patchU8 patchU16 patchU32 patchU64 patchPubkey patchFieldList
   size_mkZeroBytes size_patchBytes size_patchFieldList byteArrayRead_patchFieldList
   succeeded_of_run failed_of_run mkChain mkChain_lookup)

end LeanSVM.Svm.Decl
