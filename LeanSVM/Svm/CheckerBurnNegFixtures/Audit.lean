import LeanSVM.Svm.CheckerBurnFixtures.Impl
import LeanSVM.Verify.DslCpiBurnCommit

/-!
# LeanSVM.Svm.CheckerBurnNegFixtures.Audit

Negative fixture: a promise that is stated with `NoDelegate` from the proof module `DslCpiBurnCommit`.
That module is not on the audited declaration surface, so the audit check must reject it.
-/

set_option autoImplicit false

namespace LeanSVM.Svm.CheckerBurnNegFixtures.Audit

open LeanSVM LeanSVM.Verify LeanSVM.Svm.CheckerBurnFixtures.Impl

def usesProofModule (x : Query.Inputs (Fin 6)) : Prop := burnCall.NoDelegate x

end LeanSVM.Svm.CheckerBurnNegFixtures.Audit
