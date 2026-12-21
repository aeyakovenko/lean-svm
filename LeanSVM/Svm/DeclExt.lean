import LeanSVM.Svm.Decl
import LeanSVM.Verify.DslSplSelfAuth
import LeanSVM.Verify.DslCpiPostCheck
import LeanSVM.Verify.DslCloseSilent
import LeanSVM.Verify.DslBoundCpiExt
import LeanSVM.Verify.DslCpiWithDelta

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

/-! ### `#138` Extended Runtime-Target / Unsigned / Declarative-Ix `BoundCpiSpecExt` -/

export LeanSVM.Verify.DslBoundCpiExt
  (TargetKey keyPtrExt requireProgTarget requireProgTarget_ok_iff requireProgTarget_reject
   IxAtom IxBytes writeIxAtoms ixAtomsByteLen ixAtomsToBytes
   PdaSpecN pdaWrite_spec BoundEntries invokeBoundExt invokeBoundExt_spec
   invokeBoundExt_rejects_wrong_target BoundCpiSpecExt)

/-! ### `#147` `CpiUpdate2.withDelta` / `VerifiedCpiHandler2.withDelta` Measured-Credit CPI -/

export LeanSVM.Verify.DslCpiWithDelta
  (deltaAfter deltaAfter_ok_iff deltaAfter_rejects_bad_owner deltaAfter_rejects_truncated
   deltaAfter_rejects_underflow measured_delta_net_of_fee)

end LeanSVM.Svm.DeclExt
