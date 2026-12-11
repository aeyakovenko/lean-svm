/-
  Examples.Issue64Regression
  Regression for lean-svm#64: an indirect stack access through a pointer loaded
  from a stack descriptor at a run-time offset must be rejected in the
  entrypoint (`layoutOnly` mode) exactly as it is in a helper-owned frame.
-/
import LeanSVM
import LeanSVM.Compiler.Certify

open LeanSVM

namespace Examples.Issue64Regression

/-- Reads through a pointer stored in `desc`, at a run-time offset. -/
@[noinline] def readVia (desc off : UInt64) : SolanaM UInt64 := do
  let p ← loadU64 desc 0
  loadU64 p off

/-- Reads through a pointer stored in `desc`, at a constant in-bounds offset. -/
@[noinline] def readViaConst (desc : UInt64) : SolanaM UInt64 := do
  let p ← loadU64 desc 0
  loadU64 p 0

/-- Helper reading through an arbitrary pointer at a run-time offset. -/
@[noinline] def readParam (p off : UInt64) : SolanaM UInt64 :=
  loadU64 p off

/-- Helper performing double indirection (`d -> p -> q -> q[off]`). -/
@[noinline] def readDeep (d off : UInt64) : SolanaM UInt64 := do
  let p ← loadU64 d 0
  let q ← loadU64 p 0
  loadU64 q off

@[noinline] def ownerHelper (off : UInt64) : SolanaM UInt64 := do
  let a ← stackAlloc 8
  let b ← stackAlloc 8
  let d ← stackAlloc 8
  storeU64 a 0 0x1111
  storeU64 b 0 0x2222
  storeU64 d 0 a
  readVia d off

/-- Rejected: the buffers belong to an outlined helper. -/
def entryBHelper (input : Ptr) : SolanaM Unit := do
  let off ← loadU64 input 16
  let x ← ownerHelper off
  log64 x 0 0 0 0

/-- Accepted before the fix, must be rejected: buffers in the entrypoint. -/
def entryBDiverge (input : Ptr) : SolanaM Unit := do
  let off ← loadU64 input 16
  let sel ← loadU64 input 24
  let a ← stackAlloc 8
  if sel == 0 then
    let pad ← stackAlloc 8
    storeU64 pad 0 0x3333
  else
    let pad ← stackAlloc 64
    storeU64 pad 0 0x4444
  let b ← stackAlloc 8
  let d ← stackAlloc 8
  storeU64 a 0 0x1111
  storeU64 b 0 0x2222
  storeU64 d 0 a
  let x ← readVia d off
  log64 x 0 0 0 0

/-- Helper reading through a pointer at a constant shifted offset. -/
@[noinline] def readShifted (p : UInt64) : SolanaM UInt64 :=
  loadU64 (p + 1000) 0

/-- Audit PDD regression: indirect access with a shifted constant offset
    (`lim + 1000` where `slo == shi != 0`) must be rejected. -/
def entryScaleOffsetBypass (input : Ptr) : SolanaM Unit := do
  let lim ← loadU64 input 16
  let a ← stackAlloc 8
  storeU64 a 0 0x1111
  let x ← readShifted (a + 1000)
  log64 (x + lim) 0 0 0 0

/-- Audit PDD regression: mixing `param 0` (`input`) with a stack/frame
    address in `layoutOnly` mode must be rejected. -/
def entryInputLaunder (input : Ptr) : SolanaM Unit := do
  let off ← loadU64 input 16
  let a ← stackAlloc 8
  let d ← stackAlloc 8
  storeU64 a 0 0x1111
  storeU64 d 0 a
  let p ← loadU64 d 0
  let x ← readParam (input + p) off
  log64 x 0 0 0 0

/-- Audit PDD regression: nested indirect pointer chain hitting
    `.reachAt` / `.deep` divergence must be rejected. -/
def entryReachAtDiverge (input : Ptr) : SolanaM Unit := do
  let off ← loadU64 input 16
  let sel ← loadU64 input 24
  let a ← stackAlloc 8
  if sel == 0 then
    let pad ← stackAlloc 8
    storeU64 pad 0 0x3333
  else
    let pad ← stackAlloc 64
    storeU64 pad 0 0x4444
  let p ← stackAlloc 8
  let d ← stackAlloc 8
  storeU64 a 0 0x1111
  storeU64 p 0 a
  storeU64 d 0 p
  let x ← readDeep d off
  log64 x 0 0 0 0

/-- Audit PDD regression: laundering a stack pointer through `sol_sha256`
    / `.scalar` XOR must be rejected. -/
def entryShaXorBypass (input : Ptr) : SolanaM Unit := do
  let off ← loadU64 input 16
  let a ← stackAlloc 8
  let desc ← stackAlloc 16
  let out ← stackAlloc 32
  storeU64 a 0 0x1111
  storeU64 desc 0 a
  storeU64 desc 8 32
  let rc ← sha256 desc 1 out
  let p := a ^^^ 0
  let x ← readParam p off
  log64 (x + rc) 0 0 0 0

/-- Same indirect access without the branch pad. -/
def entryBEntry (input : Ptr) : SolanaM Unit := do
  let off ← loadU64 input 16
  let a ← stackAlloc 8
  let b ← stackAlloc 8
  let d ← stackAlloc 8
  storeU64 a 0 0x1111
  storeU64 b 0 0x2222
  storeU64 d 0 a
  let x ← readVia d off
  log64 x 0 0 0 0

/-- The indirect access inlined in the entrypoint itself. -/
def entryBDirect (input : Ptr) : SolanaM Unit := do
  let off ← loadU64 input 16
  let a ← stackAlloc 8
  let b ← stackAlloc 8
  let d ← stackAlloc 8
  storeU64 a 0 0x1111
  storeU64 b 0 0x2222
  storeU64 d 0 a
  let p ← loadU64 d 0
  let x ← loadU64 p off
  log64 x 0 0 0 0

/-- Constant-offset indirect read through the descriptor: in bounds, exact. -/
def entryBConst (_input : Ptr) : SolanaM Unit := do
  let a ← stackAlloc 8
  let d ← stackAlloc 8
  storeU64 a 0 0x1111
  storeU64 d 0 a
  let x ← readViaConst d
  log64 x 0 0 0 0

/-- Audit PDD regression: bitwise `xor` produces an `IvFact.scalar`, which must
    never clear stack provenance when passed to an outlined helper. -/
def entryXorBypass (input : Ptr) : SolanaM Unit := do
  let off ← loadU64 input 16
  let a ← stackAlloc 8
  storeU64 a 0 0x1111
  let p := a ^^^ 0
  let x ← readParam p off
  log64 x 0 0 0 0

/-- Helper with a scaled index read (`ptr + idx * 2`), guarded by `lim`. -/
@[noinline] def scaledIdxRead (ptr idx lim : UInt64) : SolanaM UInt64 :=
  if idx < lim then loadU64 (ptr + idx * 2) 0 else pure 0

/-- Audit PDD regression: passing a shifted stack pointer as the scaled index
    must be rejected in `layoutOnly` mode (`sm.scaledAccesses`). -/
def entryScaledBypass (input : Ptr) : SolanaM Unit := do
  let off ← loadU64 input 16
  let lim ← loadU64 input 24
  let a ← stackAlloc 8
  storeU64 a 0 0x1111
  let x ← scaledIdxRead off (a >>> 1) lim
  log64 x 0 0 0 0

/-- Audit PDD regression: double indirection through a branch-divergent layout
    must be rejected (`.reachAt` / `.deep` fallback in `layoutOnly` mode). -/
def entryDeepDiverge (input : Ptr) : SolanaM Unit := do
  let off ← loadU64 input 16
  let sel ← loadU64 input 24
  let a ← stackAlloc 8
  if sel == 0 then
    let pad ← stackAlloc 8
    storeU64 pad 0 0x3333
  else
    let pad ← stackAlloc 64
    storeU64 pad 0 0x4444
  let p ← stackAlloc 8
  let d ← stackAlloc 8
  storeU64 a 0 0x1111
  storeU64 p 0 a
  storeU64 d 0 p
  let x ← readDeep d off
  log64 x 0 0 0 0

section SoundnessChecks
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let expectReject (nm : Name) : CommandElabM Unit := do
    match LeanSVM.Compiler.compileEntrypointCertified env nm with
    | .ok _ => throwError s!"lean-svm#64 REGRESSION: `{nm}` passed --certify but must be rejected"
    | .error _ => pure ()
  let expectAccept (nm : Name) : CommandElabM Unit := do
    match LeanSVM.Compiler.compileEntrypointCertified env nm with
    | .ok _ => pure ()
    | .error e => throwError s!"lean-svm#64 REGRESSION: `{nm}` failed --certify: {e}"
  expectReject ``entryBHelper
  expectReject ``entryBDiverge
  expectReject ``entryBEntry
  expectReject ``entryBDirect
  expectReject ``entryXorBypass
  expectReject ``entryScaledBypass
  expectReject ``entryDeepDiverge
  expectReject ``entryScaleOffsetBypass
  expectReject ``entryInputLaunder
  expectReject ``entryReachAtDiverge
  expectReject ``entryShaXorBypass
  expectAccept ``entryBConst
end SoundnessChecks

end Examples.Issue64Regression
