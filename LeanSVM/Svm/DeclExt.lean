import LeanSVM.Svm.Decl
import LeanSVM.Verify.DslSplSelfAuth
import LeanSVM.Verify.DslCpiPostCheck
import LeanSVM.Verify.DslCloseSilent
import LeanSVM.Verify.DslStageCheckKit
import LeanSVM.Verify.DslFootprintFrame
import LeanSVM.Verify.DslCpiPolicyFrame
import LeanSVM.Verify.DslForLegs

/-!
# LeanSVM.Svm.DeclExt

Opt-in extended declarative handler and verification combinator surface (`lean-svm#128`).

Programs that only need the core `LeanSVM.Svm.Decl` surface do NOT import this module (keeping
downstream allowlists and transitive imports minimal). Programs that opt into:
- `#34`: self-authority (`auth = src`) forward & `iff` SPL Token v1 / Token-2022 170B ATA CPI
  transfers (`DslSplSelfAuth`),
- `#33`: post-CPI `dataLen` & `owner` re-checks and `MatcherAssumption` bridge (`DslCpiPostCheck`),
- `#35`: zero-log silent close (`VerifiedCloseHandlerSilent`),
- `#36`: generic `zeroFillWrites`, `condQuery`, `whenQuery`, and `putPubkey` (`DslCloseSilent` /
  `DslPubkeyQuery`),

import `LeanSVM.Svm.DeclExt` explicitly.
-/

set_option autoImplicit false

namespace LeanSVM.Svm.DeclExt

/-! ### `#34` Self-Authority (`auth = src`) SPL Token v1 & Token-2022 170B ATA Forward/`iff` -/

export LeanSVM.Verify.DslSplSelfAuth
  (SplV1SelfAuthPre Token2022Ata170SelfAuthPre
   SplChainPreV1SelfAuth SplChainPre2022SelfAuth SplChainPreDynSelfAuth
   SplClockModelPred
   splCall_run_fwd_v1_selfAuth splCall_run_fwd_2022_selfAuth splCall_run_fwd_dyn_selfAuth
   verifiedCpiHandler2_spl_selfAuth_iff verifiedCpiEffect_spl_selfAuth_iff
   verifiedCpiEffect_splDyn_selfAuth_iff verifiedCpiEffect_spl2022_selfAuth_iff
   verifiedCpiClock_splDyn_selfAuth_iff verifiedCpiClock_splDyn_selfAuth_prefix_iff)

/-! ### `#33` Post-CPI `fits` & Owner Re-Check + `MatcherAssumption` Bridge -/

export LeanSVM.Verify.DslCpiPostCheck
  (requirePostCpiAccount requirePostCpiAccount_ok_iff
   requirePostCpiAccount_reject_owner requirePostCpiAccount_reject_len
   PostCpiFits postCpiFits_of_check postCpiContractFits_of_check
   readPostCpiU64 readPostCpiU64_ok_iff
   readPostCpiMatcherQuote readPostCpiMatcherQuote_ok_iff
   PostCpiMatcherStep)

/-! ### `#35` Silent Close & `#36` Generic DSL Building Blocks -/

export LeanSVM.Verify.DslCloseSilent
  (VerifiedCloseHandlerSilent
   zeroFillWrites zeroFillWrites_fits apply_zeroFillWrites_byte
   apply_zeroFillWrites_word apply_zeroFillWrites_other_byte
   condQuery condQuery_bounded condQuery_eval
   whenQuery whenQuery_bounded whenQuery_eval)

export LeanSVM.Verify.DslPubkeyQuery
  (putPubkey putPubkey_fits apply_putPubkey_read_self apply_putPubkey_read_other_byte
   apply_putPubkey_preserves_other_u64 apply_putPubkey_preserves_other_pubkey)

/-! ### `#149` Per-Combinator Run-Level Kit & Byte-Level `wordStores` Read-After-Write -/

export LeanSVM.Verify.DslStageCheckKit
  (Query.run_ok_iff_eval Query.run_err_iff_eval
   Query.check_run_iff Query.check_run_err_iff
   AccountSpec.check_run_iff AccountSpec.check_run_mid_iff
   checkSpecs_run_iff checkSpecs_run_mid_iff
   checkDistinct_run_iff guardedRead_run_iff
   findMapList_run_iff findMapList_run_state_iff
   findSlot_run_iff findSlotOrFail_run_iff findSlotIdx_run_iff findSlotIdxOrFail_run_iff
   allSlots_run_iff allSlotsPred_run_iff foldList_run_iff foldSlots_run_iff
   writeU64_mem_at writeU64_mem_byte
   writeWords_mem_outside writeWords_readU64_outside writeWords_readU64_last
   wordStores_run_eq wordStores_pure_run_iff
   wordStores_readU64_mem wordStores_readU64_outside wordStores_mem_outside)

/-! ### `#150` Generic Commit & CPI Frame by Footprint -/

export LeanSVM.Verify.DslFootprintFrame
  (writableKeys mem_writableKeys_iff
   commitTx_unchanged_of_not_writable
   executeChainTxn_unchanged_of_not_writable executeChainTxnWithCpi_unchanged_of_not_writable
   signerWritable mem_signerWritable_iff
   cpi_data_owner_unchanged_of_owner cpi_outcome_preserves_of_owner cpi_unchanged_of_owner
   externalTx_preserves_of_owner_ne
   Footprint
   vhFootprint vh_nonTarget_unchanged
   vh2Footprint vh2_nonTarget_unchanged
   vhEvFootprint vhEv_nonTarget_unchanged
   vhNFootprint vhN_nonTarget_unchanged
   vhNEvFootprint vhNEv_nonTarget_unchanged
   localContract_footprint localContract_apply_other localContract_apply_lamports
   vhCpi2LocalFootprint vhCpi2Footprint vhCpi2_nonTarget_unchanged
   vhCloseFootprint vhClose_nonTarget_unchanged)

export LeanSVM
  (decodeCpiInfoAt decodeCpiInfos_mem_iff
   cpiWritebackDataLen_le_max cpiWritebackDataLen_le_realloc
   cpiAccountWritable_false_of_disjoint_info)

export LeanSVM.Verify.DslCpiPolicyFrame
  (ForeignLamLe ForeignLamDisjoint
   cpiPolicyAgave_foreignLamLe cpiPolicyAgave_foreignLamLe_after_prep
   cpiWriteback_credit_word cpiWriteback_preserve_word
   cpiPolicyAgave_writeback_foreignLamLe sysInvokeSignedC_foreignLamLe
   token2022CpiIsolated finish_token2022CpiIsolated
   cpiPolicyAgaveToken2022_isolated token2022CpiHandler_isolated
   token2022CpiIsolated_writeback)

/-! ### `#139` `Query.forLegs` with Per-Leg Trailing Accounts & Read-After-Write -/

export LeanSVM.Verify.DslForLegs
  (TrailRole forLegStep forLegs forLegsAll forLegsSum
   forLegs_bounded forLegs_eval_foldlM forLegs_eval
   forLegsAll_eval_ok_iff forLegs_run_iff forLegsSum_eval
   writesForLegs writesForLegs_fits
   runForLegsWriteList runForLegsWrite
   runForLegsWriteList_eq_writeWords runForLegsWrite_eq_writeWords
   forLegsWrite_step_preserves_other_slot
   writesForLegs_readAfterWrite writesForLegs_memStackOr
   runForLegsMutList runForLegsMut
   runForLegsMutList_append runForLegsMutList_err_of_step_err
   runForLegsMutList_inv_frame runForLegsMut_inv_frame
   runForLegsMutList_slot_preserves_other)

end LeanSVM.Svm.DeclExt
