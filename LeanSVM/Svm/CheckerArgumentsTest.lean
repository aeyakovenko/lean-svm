import LeanSVM.Svm.Checker
import LeanSVM.Svm.CheckerArgumentsNegFixtures.Audit

/-!
# LeanSVM.Svm.CheckerArgumentsTest

`#audit_check` refuses a promise that reads the instruction data by offset where the call declares `arguments`, and the
message names the field (`lean-svm#246`).
-/

set_option autoImplicit false

open Lean Elab Command LeanSVM.Svm.Checker in
run_cmd do
  let pfx := `LeanSVM.Svm.CheckerArgumentsNegFixtures
  let report ← collectAuditReport pfx false
  let mine := report.errors.filter (·.startsWith "ARGUMENT RULE")
  let line (page : String) (rest : String) :=
    s!"ARGUMENT RULE [{pfx}]: {pfx}.Audit.{page} reads d.ix at offset {rest}"
  let expected :=
    [ line "Start" "1, which is the argument `amount`: write `d.amount`",
      line "Element" "18, which is the argument `price`: write `d.price 1`",
      line "Inside" "3, which is inside the argument `amount`",
      line "Outside" "40, where no argument is declared" ]
  unless mine.length == expected.length && expected.all mine.contains do
    throwError s!"ARGUMENT RULE: {mine}"
