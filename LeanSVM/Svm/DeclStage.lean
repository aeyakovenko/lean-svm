import LeanSVM.Verify.DslPostStage
import LeanSVM.Verify.DslStageRunKit

/-!
# LeanSVM.Svm.DeclStage

Opt-in declarative stage-composition and mid-pipeline run-kit surface (`lean-svm#128` Blockers
`#37` and `#38`). Kept separate from `LeanSVM.Svm.Decl` so programs that do not need multi-stage
composition or mid-pipeline lifting pay zero import/allowlist overhead, while programs that opt in
receive full `SvmAud` accounting via `svmDeclSurfaceMods` in `LeanSVM.Svm.Checker`.
-/
set_option autoImplicit false

namespace LeanSVM.Svm.DeclStage

export LeanSVM.Verify.DslPostStage
  (StageMetaEq VerifiedPostStageN VerifiedPostStage)

export LeanSVM.Verify.DslStageRunKit
  (midAcct midInputs midInputsWith
   decodeSlots_of_unchanged decodeSlots_of_avoids decodeSlots_dirty decodeSlots_dirty_with
   midAcct_unchanged_of_not_mem midAcct_unchanged_of_avoids
   VhNEvRunOk vhnev_run_ok_elim vhnev_run_of_eval_ok vhnev_run_err_of_eval_err
   VhRunOk vh_run_ok_elim vh_run_of_eval_ok vh_run_err_of_eval_err
   VhEvRunOk vhev_run_ok_elim vhev_run_of_eval_ok vhev_run_err_of_eval_err
   postStage_run_ok_elim postStage_run_of_eval_ok postStage_run_err_of_eval_err
   vh_memStackOr vhev_memStackOr vhnev_memStackOr
   commitTx_slotReadback_composed commitTx_clean_key_composed commitTx_prefix_slot_preserved
   commitTx_readU64_of_slotReadback commitTx_untouched_slot_composed)

end LeanSVM.Svm.DeclStage
