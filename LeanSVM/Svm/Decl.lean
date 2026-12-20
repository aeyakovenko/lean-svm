import LeanSVM.Svm.Spec
import LeanSVM.Verify.Query
import LeanSVM.Verify.VerifiedHandler
import LeanSVM.Verify.VerifiedCpiHandler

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

/-! ### Semantic Witness & Trace-Invariant Combinators -/

export LeanSVM.Svm (Witnessed Witnessed.of_promise Reach.preserves_inv)

end LeanSVM.Svm.Decl
