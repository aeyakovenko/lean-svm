import LeanSVM.Svm.Decl
import LeanSVM.Verify.DslSplSelfAuth
import LeanSVM.Verify.DslCpiPostCheck
import LeanSVM.Verify.DslCloseSilent
import LeanSVM.Verify.DslSplSpecs
import LeanSVM.Verify.DslMultiPda
import LeanSVM.Verify.DslCloseStep
import LeanSVM.Verify.DslSplMintBurn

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
- `#144`: declarative SPL Token / Token-2022 account & mint specs (`DslSplSpecs`),
- `#137`: multi-seed `PdaSpecN` with `requirePda`, `findPda`, and `signerGroup` (`DslMultiPda`),
- `#141`: dup-aliased close destination (`DestRole`, `VerifiedCloseDupHandler`) and composable
  `closeTo` / `Writes.closeTo` / `closeToAfter` step (`DslCloseStep`),
- `#143`: `SplMintBurnCall` (PDA-signed & user-signed `MintTo` / `Burn` CPI effects, `DslSplMintBurn`),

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

/-! ### `#144` Declarative SPL Token & Mint Account Specs -/

export LeanSVM.Verify.DslSplSpecs
  (TokOpts ExtPolicy MintOpts wsolMintPubkey
   SplTokenSat splToken splToken_bounded splToken_eval_ok_iff
   SplMintSat splMint_bounded splMint_eval_ok_iff
   isNativeMint isNativeMint_eval
   mkSplChainPreV1_of_specs mkSplChainPre2022_of_specs)

abbrev splMintSpec := @LeanSVM.Verify.DslSplSpecs.splMint

/-! ### `#137` Multi-Seed `PdaSpecN` (`requirePda` / `findPda` / `signerGroup`) -/

export LeanSVM.Verify.DslMultiPda
  (SeedSrc PdaSpecN byteArraySlice constBytesTotal
   requirePda_exec requirePda_ok_iff requirePda_ok_frame
   findPda_exec findPda_ok_iff signerGroup_exec)

/-! ### `#141` Dup-Aliased Close & Close-As-A-Step (`Writes.closeTo`) -/

export LeanSVM.Verify.DslCloseStep
  (DestRole closeTo closeToAfter closeToState closeToEnabled CloseToGeom
   closeTo_exec closeTo_ok_iff closeTo_effect closeToAfter_ok_iff
   VerifiedCloseDupHandler
   commitAcctsGo_eq_of_no_nonDup_match commitAcctsGo_unique_nonDup
   commitTx_reaped_of_zero_slot commitTx_live_of_nonzero_slot)

/-! ### `#143` `SplMintBurnCall`: PDA-Signed & User-Signed `MintTo` / `Burn` CPI Effects -/

export LeanSVM.Verify.DslSplMintBurn
  (SplMintBurnCall firstAcct secondAcct mintBurnEntries mintBurnViews mintBurnLayout
   invokeMintBurnCpi invokeMintBurnCpi_stage
   burnUpdate BurnReady)

end LeanSVM.Svm.DeclExt
