import LeanSVM.Compiler.LowerTrace

/-!
Programs with stack buffers pass the checks of `replay_with_cell` (lean-svm#173): the replayed certificate has the
root check and every node passes.
-/

set_option autoImplicit false

namespace LeanSVM.Compiler.LowerStackCellTest
open LeanSVM

/-- A buffer in the entry's frame. -/
def bufferEntry (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input
  let buf ← stackAlloc 16
  storeU64 buf 0 n
  let v ← loadU64 buf
  log64 v n 0 0 0

/-- Two buffers in the entry's frame, the second behind a condition. -/
def twoEntry (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input
  let a ← stackAlloc 16
  storeU64 a 8 n
  let v ← loadU64 a 8
  if v < 7 then SolanaM.fail 3
  let b ← stackAlloc 24
  storeU64 b 16 v
  let w ← loadU64 b 16
  log64 v w 0 0 0

@[noinline] def mix (x y : UInt64) : UInt64 := x + y + x

@[noinline] def note (x : UInt64) : SolanaM Unit := log64 x (mix x 1) 0 0 0

/-- A buffer in the entry's frame, then functions that stay calls, inside and after a join. -/
def callsEntry (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input
  let buf ← stackAlloc 16
  storeU64 buf 0 n
  let v ← loadU64 buf
  let mut k := v
  if v < 7 then
    note (mix v 2)
    k := mix k 3
  else
    k := mix k 5
  let w := mix k n
  note w
  note (mix w k)

partial def sumLoop (i n acc : UInt64) : UInt64 :=
  if i < n then sumLoop (i + 1) n (acc + i) else acc

/-- A buffer and a loop. -/
def loopEntry (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input
  let buf ← stackAlloc 16
  storeU64 buf 0 (sumLoop 0 n 0)
  let v ← loadU64 buf
  log64 v n 0 0 0

open Lean Elab Command LowerCertificate LowerStackCell in
private def check (name : Name) : CommandElabM Unit := do
  let env ← getEnv
  let .ok p := lowerEntrypoint env name | throwError "{name}: lowering failed"
  let .ok (m, ro) := LowerExtract.extractForLower env name | throwError "{name}: extraction failed"
  let ev ← match LowerTrace.emitRaw name p m ro with
    | .ok ev => pure ev
    | .error e => throwError "{name}: replay failed: {e}"
  let ctx : LowerCtx := ⟨ev.monoProg, ev.rodata, p, ev.lowerCert⟩
  unless LowerABIEndToEnd.checkRootBindingABI ctx.source ctx.rodata ctx.target ctx.cert do
    throwError "{name}: root check failed"
  unless checkCellNodes (LowerRegFacts.computeRegFacts p) (LowerNarrowMask.computeNarrowFacts p) ctx do
    throwError "{name}: node check failed"
  -- The other fields of `LowerProgramReplay`.
  unless LowerSource.checkMonoProgram ctx.source && LeanSVM.Compiler.checkProgramCFG p &&
      OptimizeProofs.certifyLoweredProg p && LeanSVM.Compiler.checkRodataCert p p.rodataTables &&
      LowerHelperABI.checkNodeLinksABI ctx do
    throwError "{name}: program check failed"

run_cmd check ``bufferEntry
run_cmd check ``twoEntry
run_cmd check ``callsEntry
run_cmd check ``loopEntry

end LeanSVM.Compiler.LowerStackCellTest
