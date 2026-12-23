import LeanSVM.Svm.Decl
import LeanSVM.Svm.AccountsMacro
import LeanSVM.Verify.DslSplSelfAuth
import LeanSVM.Verify.DslCpiPostCheck
import LeanSVM.Verify.DslCloseSilent
import LeanSVM.Verify.DslStageCheckKit
import LeanSVM.Verify.DslFootprintFrame
import LeanSVM.Verify.DslCpiPolicyFrame
import LeanSVM.Verify.DslForLegs
import LeanSVM.Verify.MemBytes
import LeanSVM.Verify.DslArithU128
import LeanSVM.Verify.DslIdTable
import LeanSVM.Verify.DslBoundCpiExt
import LeanSVM.Verify.DslPdaStoredBump
import LeanSVM.Verify.DslPdaExt
import LeanSVM.Verify.DslCalleeComp
import LeanSVM.Verify.DslCalleeCompIff
import LeanSVM.Verify.Transaction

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
- `#145`: `IdTable` copy / contains / index / subset / no-dup over `[count, u64 × N]`
  (`DslIdTable`),
- `#146`: 128-bit scalar arithmetic (`mulHi`, `divU128`, `mulDiv64Sat`, `scaleE6`,
  `scaleU128ToE6`, `DslArithU128`),
- `#137`: address checks: `PdaCheck` (searches the bump, the default), `PdaCheck.storedBump` (a bump from an account
  of the program, for hot paths), `entryWithPda`,
- `#151`: byte-congruence, read-after-write, zero-of-mem-zero, and fixed-stride slot-array
  disjoint-write memory lemma kit (`MemBytes`),
- `#185`: the key of account `j` of an instruction in the Instructions sysvar (`queryIxSysvarAccountKey`,
  `DslIxSysvar`),
- `#185`: `Transactions`, the relation for promises about any sequence of whole transactions (several
  instructions each, all or nothing, empty accounts removed at the end) and its proof rules (`Transaction`),
- `#179`: `accounts <Name> := <id1>, <id2>, ...` command generating `count : Nat` and
  `@[reducible]` `Fin n` account-index constants (`LeanSVM.Svm.AccountsMacro`),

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

/-! ### `#145` `IdTable` Over `[count, u64 × N]` Fields (`.u8` / `.u64` Count Widths) -/

export LeanSVM.Verify.DslIdTable
  (IdCountWidth IdTable idContains idContains_bounded idContains_eval_iff
   idIndex idIndex_bounded idIndex_eval idIndex_eval_found_iff idIndex_eval_miss_iff
   idIndexOrFail idIndexOrFail_bounded idIndexOrFail_eval_ok_iff idIndexOrFail_eval_err_iff
   idSubset idSubset_bounded idSubset_eval_iff
   idNoDup idNoDup_bounded idNoDup_eval_iff
   ixIdList idWriteList idCopyFromIxWrites idCopyFromIx idCopyFromIx_eval_ok
   idCopyFromIxBytes idCopyFromIxByte idCopyFromIxByte_eval_ok
   idCopyFromIxExec idCopyFromIxState idCopyFromIxExecLoop_eq_state idCopyFromIxState_spec
   idCopyFromIxExec_err_cap idCopyFromIxExec_ok_spec
   idCopyFromIxExec_ok_eq_writeWords idCopyFromIxExec_ok_eq_writeBytes)

/-! ### `#185` Account keys of an instruction in the Instructions sysvar (`DslIxSysvar`) -/

export LeanSVM.Verify.DslIxSysvar
  (decodeIxSysvarAccountKey queryIxSysvarAccountKey queryIxSysvarAccountKey_bounded
   queryIxSysvarAccountKey_eval_ok_iff queryIxSysvarAccountKey_of_fits)

/-! ### `#146` `DslArithU128` (`mulHi`, `divU128`, `scaleE6`, `scaleU128ToE6`) -/

export LeanSVM.Verify.DslArithU128
  (mulHi64 mulHi64_mul_exact mulHi64_toNat mulHi mulHi_eval mulHi_eval_ok_iff mulHi_exact
   divU128Quot divU128Quot_toNat divU128Pure divU128Exec divU128 divU128Floor divU128Ceil
   divU128_eval_ok_iff
   mulDiv64Sat mulDiv64Sat_eval_ok_iff mulDiv64CeilSat mulDiv64CeilSat_eval_ok_iff
   pow10U64 pow10U64_toNat i32Val scaleE6Pure_eq_spec
   scaleE6 scaleE6_eval_ok_iff scaleU128ToE6 scaleU128ToE6_eval_ok_iff)

/-! ### `#151` `MemBytes` Byte-Congruence & Read-After-Write Memory Kit -/

export LeanSVM.Verify.MemBytes
  (byteArrayReadU8_congr byteArrayReadU16_congr byteArrayReadU32_congr
   byteArrayReadU64_congr byteArrayReadPubkey_congr
   byteArrayRead_eq_of_bytes byteArrayReadU16_eq_of_bytes byteArrayReadU32_eq_of_bytes
   byteArrayReadU64_eq_of_bytes byteArrayReadPubkey_eq_of_bytes
   readU8_byteArray_of_mem readU16_byteArray_of_mem readU32_byteArray_of_mem
   readU64_byteArray_of_mem readPubkey_byteArray_of_mem
   readU8_congr readU16_congr readU32_congr readU64_congr readPubkey_congr
   readU16_of_mem_eq readU32_of_mem_eq readU64_of_mem_eq readPubkey_of_mem_eq
   writeU8_mem_byte writeU16_mem_byte writeU32_mem_byte writeU64_mem_byte
   readU8_mem_byte readU16_mem_byte readU32_mem_byte readU64_mem_byte
   writeU8_mem_outside writeU16_mem_outside writeU32_mem_outside
   writeU64_mem_outside writePubkey_mem_outside
   writeU8_readU8_self writeU16_readU16_self writeU32_readU32_self
   writeU64_readU64_self writePubkey_readPubkey_self
   readU8_writeU8_self readU16_writeU16_self readU32_writeU32_self
   readU64_writeU64_self readPubkey_writePubkey_self
   readU16_zero_of_mem_zero readU32_zero_of_mem_zero
   readU64_zero_of_mem_zero readPubkey_zero_of_mem_zero
   readU64_writeU64_disj readU64_writeU8_disj readU8_writeU64_disj readU32_writeU64_disj
   stride_field_toNat stride_slots_fields_disj stride_slots_or_fields_disj
   readU64_writeU64_stride_ne readU64_writeU8_stride_ne
   readU8_writeU64_stride_ne readU32_writeU64_stride_ne
   readU64_writeU64_stride_field_ne readU64_writeU8_stride_field_ne
   readU64_writeU64_stride_disj readU64_writeU8_stride_disj
   readU8_writeU64_stride_disj readU32_writeU64_stride_disj)

/-! ### `#138` Extended Runtime-Target / Unsigned / Declarative-Ix `BoundCpiSpecExt` -/

export LeanSVM.Verify.DslBoundCpiExt
  (TargetKey CpiTarget CpiTarget.storedKey keyPtrExt
   requireProgTarget requireProgTarget_ok_iff requireProgTarget_reject
   IxAtom IxBytes IxDataSpec writeIxAtoms ixAtomsByteLen ixAtomsToBytes
   PdaSpecN pdaWrite_spec BoundEntries invokeBoundExt invokeBoundExt_spec
   invokeBoundExt_rejects_wrong_target BoundCpiSpecExt only_invokes_bound_target)

/-! ### `#137` PDA checks -/

export LeanSVM.Verify.DslPdaExt (PdaCheck PdaSeeds PdaSeedItem PdaGate entryWithPda runWithPda)

/-! ### `#128 #3` Named Callee Contracts & Two-Program Interleaved Composition -/

export LeanSVM.Verify.DslCalleeComp
  (serializeTxWithLinkedCpi executeChainTxnWithLinkedCpi
   executeChainTxnWithLinkedCpi_nil executeChainTxnWithCpi_slot executeChainTxnWithLinkedCpi_slot
   executeChainTxnWithLinkedCpi_preserves executeChainTxnWithLinkedCpi_unchanged_of_not_writable
   executeChainTxnWithLinkedCpi_err_eq
   readPubkey_writeWords_disj TargetKey.field_read_preserved_of_disj
   CalleeAuditSpec NamedCalleeContract CalleeChainBridge
   CallerAuditSpec ComposedChainStep
   compose_caller_callee_chain_step compose_verifiedCpi_callee_step
   compose_verifiedCpi_callee_audit_step
   TwoProgStep TwoProgReachable
   twoProg_step_preserves_inv twoProg_trace_preserves_inv twoProg_trace_preserves_joint
   NamedMatcherContract)

/-! ### `#170` Bidirectional `composedStep_iff`, `twoProg_composeLiveness`, & `twoProg_trace` -/

export LeanSVM.Verify.DslCalleeCompIff
  (CalleeIffContract CallerPhaseSpec composedStep_iff composedStep_forward
   TwoProgTag twoProgLabeledStep reachChain_to_star_twoProg
   twoProg_composeLiveness twoProg_composeLiveness3 callerStage_of_composedStep
   CalleeStepOf CallerStepOf twoProg_trace)

/-! ### `#185` Sequences of Whole Transactions -/

export LeanSVM.Verify
  (Deployment Deployment.anyone TxEntry TxEntry.ours TxEntry.other EntryStep TransactionStep Transactions
   Transactions.induct Transactions.preserves Transactions.live
   Transactions.fromInside EntryStep.split)

end LeanSVM.Svm.DeclExt
