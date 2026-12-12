import Examples.ScalarValidatorAddInput
import LeanSVM.Compiler.ScalarTranslationValidator

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  match LeanSVM.Compiler.ScalarTranslationValidator.checkedLower env `entry with
  | .ok (m, p) =>
    logInfo "Production input-dependent addition lowering accepted by scalar validator"
    -- This changes the actual accepted raw program, not a reference fixture.
    let blocks := p.entry.blocks.map fun b =>
      { b with stmts := b.stmts.map fun s =>
        match s with
        | .constImm dst v => .constImm dst (v + 1)
        | other => other }
    let changed := { p with entry := { p.entry with blocks := blocks } }
    if LeanSVM.Compiler.ScalarTranslationValidator.check m changed then
      throwError "Changed production raw IR was accepted"
    else
      logInfo "Changed production raw IR rejected"
  | .error msg => throwError "Production literal lowering not accepted: {msg}"
