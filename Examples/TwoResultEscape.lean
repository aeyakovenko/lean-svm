import LeanSVM

/-!
# A pointer to a stack buffer as the word of a two-result call (lean-svm#173)

A helper that can fail returns a tag and a word. The stack-escape analysis follows a pointer in that
word as it did through the out-slot: the buffer keeps its size in the caller, so an access past it is
refused. The checks are on the lowering, which runs the analysis.
-/

open LeanSVM

namespace Examples.TwoResultEscape

@[noinline] def mk40 (x : UInt64) : SolanaM Ptr := do
  SolanaM.require (x != 0) Err.invalidArgument
  let buf ← stackAlloc 40
  storeU64 buf 0 x
  pure buf

def inside (input : Ptr) : SolanaM Unit := do
  let (outAcc, ix, _) ← Input.parse1 input
  let p ← mk40 ix.len
  AccountView.writeDataU64 outAcc 0 (← loadU64 p 32)

def past (input : Ptr) : SolanaM Unit := do
  let (outAcc, ix, _) ← Input.parse1 input
  let p ← mk40 ix.len
  AccountView.writeDataU64 outAcc 0 (← loadU64 p 40)

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  match LeanSVM.Compiler.lowerEntrypoint env ``inside with
  | .error e => throwError s!"REGRESSION: inside refused: {e}"
  | .ok prog =>
    let twoWords := (prog.entry :: prog.helpers.toList).any fun f => f.blocks.any fun b =>
      b.stmts.any fun s => s matches .callTagWord ..
    unless twoWords do throwError "the helper is not called with two result words"
  match LeanSVM.Compiler.lowerEntrypoint env ``past with
  | .ok _ => throwError "REGRESSION: past compiled"
  | .error e =>
    unless (e.splitOn "stackAlloc-derived pointer").length > 1 do
      throwError s!"REGRESSION: past refused for another reason: {e}"

end Examples.TwoResultEscape
