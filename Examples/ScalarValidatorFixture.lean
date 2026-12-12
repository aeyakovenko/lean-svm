import LeanSVM.Compiler.ScalarTranslationValidator

-- A real Lean declaration, not a hand-built IR fixture.
def entry (_ : UInt64) : UInt64 := 42

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  match LeanSVM.Compiler.ScalarTranslationValidator.checkedLower env `entry with
  | .ok _ => logInfo "Production literal lowering accepted by scalar validator"
  | .error msg => throwError "Production literal lowering not accepted: {msg}"
