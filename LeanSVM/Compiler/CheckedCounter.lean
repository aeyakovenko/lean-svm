import LeanSVM.Compiler.LowerTraceToExpr

namespace LeanSVM.Compiler.LowerTrace

open LeanSVM LowerSource LowerSemantics LowerCertificate LowerEndToEnd LowerValue

/-- Real state-threading counter with a checked overflow path. -/
def checkedCounter (input : Ptr) : SolanaM Unit := fun s =>
  match rawLoadU64 input s with
  | .ok v t =>
    if v == 0xFFFFFFFFFFFFFFFF then
      .err 0x0000001800000000 t
    else rawStoreU64 input (v + 1) t
  | .err e t => .err e t

/- The elaborator reifies data only. Acceptance below is proved by kernel reduction of
   the independent validator, with no trusted evaluation of a proposition. -/

open Lean Elab Term in
elab "checked_counter_result" : term => do
  let env ← getEnv
  let result ← match lowerEntrypointWithCert env ``checkedCounter with
    | .ok (p, .ok ev) => pure (p, ev)
    | .ok (_, .error msg) => throwError "counter evidence: {msg}"
    | .error msg => throwError "counter lowering: {msg}"
  let compiled ← match compileEntrypoint env ``checkedCounter with
    | .ok c => pure c
    | .error msg => throwError "counter compilation: {msg}"
  unless compiled.elfBytes.size == 408 do throwError "counter ELF size changed"
  unless result.2.lowerCert.nodes.size == 13 do throwError "counter replay shape changed"
  return toExpr result

/-- Actual successful production output and emitted evidence, regenerated from the real
    environment on every build. The elaborator fails if either nested result is an error. -/
def checkedCounterResult : Program × LowerEvidence := checked_counter_result

def checkedCounterProgram : Program := checkedCounterResult.1
def checkedCounterEvidence : LowerEvidence := checkedCounterResult.2

end LeanSVM.Compiler.LowerTrace
