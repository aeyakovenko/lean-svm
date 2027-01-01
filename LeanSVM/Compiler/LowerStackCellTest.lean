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

/-- Copies the first `n` bytes of a buffer, 32 at most. -/
def copyEntry (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input
  let buf ← stackAlloc 32
  SolanaM.require (n <= 32) 3
  memcpy (input + 8) buf n

/-- The same without the bound: the copy may read past the buffer. -/
def unboundedCopyEntry (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input
  let buf ← stackAlloc 32
  memcpy (input + 8) buf n

/-- Compares the first `n` bytes of a buffer, 32 at most. -/
def compareEntry (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input
  let buf ← stackAlloc 32
  let res ← stackAlloc 8
  SolanaM.require (n <= 32) 3
  sysMemcmp (input + 8) buf n res
  let r ← loadU32 res 0
  storeU64 input 40 r.toUInt64

/-- No buffer: a copy and a comparison of a fixed length, then the log of the compute units. -/
def fixedEntry (input : Ptr) : SolanaM Unit := do
  memcpy (input + 32) input 16
  sysMemcmp input (input + 32) 16 (input + 48)
  sysLogComputeUnits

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
run_cmd check ``copyEntry
run_cmd check ``compareEntry
run_cmd check ``fixedEntry

open Lean Elab Command in
/-- The node check refuses the replayed certificate of `name` once `change` has changed the symbol or the arguments of
the call to `sym`. -/
private def refuses (name : Name) (sym : String) (change : String × Array VReg → String × Array VReg) :
    CommandElabM Unit := do
  let env ← getEnv
  let .ok p := lowerEntrypoint env name | throwError "{name}: lowering failed"
  let .ok (m, ro) := LowerExtract.extractForLower env name | throwError "{name}: extraction failed"
  let .ok ev := LowerTrace.emitRaw name p m ro | throwError "{name}: replay failed"
  let stmt : Stmt → Stmt
    | .syscall d s args => if s == sym then let c := change (s, args); .syscall d c.1 c.2 else .syscall d s args
    | s => s
  let func (f : Func) : Func := { f with blocks := f.blocks.map fun b => { b with stmts := b.stmts.map stmt } }
  let q := { p with entry := func p.entry, helpers := p.helpers.map func }
  if q.entry.blocks == p.entry.blocks && q.helpers.map (·.blocks) == p.helpers.map (·.blocks) then
    throwError "{name}: nothing changed"
  let ctx : LowerCertificate.LowerCtx := ⟨ev.monoProg, ev.rodata, q, ev.lowerCert⟩
  if LowerStackCell.checkCellNodes (LowerRegFacts.computeRegFacts q) (LowerNarrowMask.computeNarrowFacts q) ctx then
    throwError "{name}: a changed {sym} passes"

-- The destination, the source, the length, their order and the symbol are those of the source call.
run_cmd refuses ``copyEntry "sol_memcpy_" fun (s, a) => (s, a.set! 0 a[2]!)
run_cmd refuses ``copyEntry "sol_memcpy_" fun (s, a) => (s, a.set! 1 a[2]!)
run_cmd refuses ``copyEntry "sol_memcpy_" fun (s, a) => (s, a.set! 2 a[1]!)
run_cmd refuses ``copyEntry "sol_memcpy_" fun (s, a) => (s, #[a[1]!, a[0]!, a[2]!])
run_cmd refuses ``copyEntry "sol_memcpy_" fun (s, a) => (s, a.pop)
run_cmd refuses ``copyEntry "sol_memcpy_" fun (_, a) => ("sol_memset_", a)
run_cmd refuses ``compareEntry "sol_memcmp_" fun (s, a) => (s, a.set! 0 a[1]!)
run_cmd refuses ``compareEntry "sol_memcmp_" fun (s, a) => (s, a.set! 1 a[0]!)
run_cmd refuses ``compareEntry "sol_memcmp_" fun (s, a) => (s, a.set! 2 a[3]!)
run_cmd refuses ``compareEntry "sol_memcmp_" fun (s, a) => (s, a.set! 3 a[1]!)

-- A copy that may read past its buffer does not compile.
run_cmd do
  if let .ok _ := lowerEntrypoint (← Lean.getEnv) ``unboundedCopyEntry then
    throwError "a copy of unbounded length from a buffer is compiled"

end LeanSVM.Compiler.LowerStackCellTest
