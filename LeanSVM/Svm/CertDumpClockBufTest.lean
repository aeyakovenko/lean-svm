/-
  LeanSVM.Svm.CertDumpClockBufTest (`lean-svm#127`):
  The entry hashes a slice vector held in its own `rawStackAlloc` buffer and then calls a helper
  that reads `Clock` into a 40-byte buffer at its own `r10 - 40`. The compiled program's
  synthesized `CursorReplayBundle` passes `checkCursorReplayBundleWith`.
-/
import LeanSVM.Input
import LeanSVM.Compiler.CertDumpCursor
import LeanSVM.Compiler.CertifyBase

set_option autoImplicit false

namespace LeanSVM.Svm.CertDumpClockBufTest

open Lean LeanSVM LeanSVM.Input Compiler LowerCertificate LowerReachEndToEnd LowerReachClock CertDumpCursor

@[noinline] def clockSlotPlus (bump : UInt64) : SolanaM UInt64 := do
  let slot ← getClockSlot
  return slot + bump

def shaThenClockEntry (input : Ptr) : SolanaM UInt64 := do
  let buf ← stackAlloc 48
  storeU64 buf 0 input
  storeU64 buf 8 8
  let _ ← sha256 buf 1 (buf + 16)
  let digest ← loadU64 buf 16
  clockSlotPlus digest

/-- The `-40` buffer passes the per-node check but not the stricter layout-witness check. -/
example : checkClockNodeBuf 4096 (-40) = true ∧ checkClockBuf 4096 (-40) = false := by decide

#eval show Elab.Command.CommandElabM Unit from do
  let env ← getEnv
  let .ok res := compileEntrypointCertifiedStrict env ``shaThenClockEntry
    | throwError "compile failed"
  let some ev := res.lowerEvidence? | throwError "missing lowering evidence"
  let ctx : LowerCtx := ⟨ev.monoProg, ev.rodata, res.rawProg, ev.lowerCert⟩
  let rf := LowerRegFacts.computeRegFacts res.rawProg
  let bundle := inferCursorAuto rf ctx (ReplayLayout.inferFrame res.rawProg)
  let nodes := ctx.cert.nodes.toList
  unless nodes.any (LowerCursorDisplaced.displacedClockOff? ctx · == some (-40)) do
    throwError "expected a displaced clock buffer at -40"
  if bundle.loads.allowedStackShaNodes.isEmpty || bundle.loads.allowedStackLoadNodes.isEmpty then
    throwError "expected stack sha and load sites: {reprStr bundle.loads}"
  unless checkCursorReplayBundleWith rf bundle ctx do
    throwError "bundle rejected: {reprStr bundle}"

end LeanSVM.Svm.CertDumpClockBufTest
