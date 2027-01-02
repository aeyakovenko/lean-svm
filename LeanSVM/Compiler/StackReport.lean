import LeanSVM.Compiler.CertifyBase
import LeanSVM.Compiler.CellCheck
import LeanSVM.Compiler.CpiPriv
import LeanSVM.Compiler.ReplayLayout
import LeanSVM.Compiler.SpillCertSynth

/-!
# Do loads, stores and memory calls stay off the private words of the stack? (lean-svm#273)

The gate of `build --certify` looks at stores only. A load through an address that the program did not check can read the
stack cell or a saved register, where the source reads something else. `certify --kernel-proof` refuses such a program,
and `certify --check-spill` runs the same check without the proof. A refusal means "not shown": correct programs are
refused too.
-/

set_option autoImplicit false

namespace LeanSVM.Compiler.StackReport

open RuntimeFrameSafety SpillReachability ProgramRefinement

/-- For a message only: where `checkSpillProgFrame` refuses, as the first function with a block it refuses, the block,
and its first refused statement, or the jump or return that ends it. -/
def spillRefusal (layout : FrameLayoutCert) (ec : FuncCert) (hs : List FuncCert) (sp : Int)
    (cert : SpillProgCert) (p : Program) : String := Id.run do
  for u in [:p.helpers.size + 1] do
    let some (d, fc, f) := spillNodeInfo layout ec hs sp cert p u | continue
    if (depthsOfNode p layout.maxDepth u).isEmpty then continue
    let place := s!"function `{f.name}`"
    for b in f.blocks do
      if spillNodeBlock cert p u d fc f b then continue
      let some entry := lookupKey fc.blocks b.id | return s!"{place}, block {b.id}, which has no certificate"
      let mut st : SpillState := (entry, blockWritten fc b.id, !cert.useAccWalk || b.id ∈ d.clean)
      for s in b.stmts do
        let some next := spillNodeRun cert p u d f st [s]
          | return s!"{place}, block {b.id}, statement `{(formatStmt s).trimAscii}`"
        st := next
      return s!"{place}, block {b.id}, the jump or return at its end"
    unless spillNodeHead cert p u d fc f do return s!"{place}, the summary of its calls"
  return "the bounds of the whole program"

/-- The first place in `p` where no check shows that an access stays off the private words of the stack. -/
private def refusalIn (p : Program) (layout : FrameLayoutCert) (ec : FuncCert) (hs : List FuncCert) : Option String :=
  let sp : Int := ExecutionContract.sbpfInitStackSp.toNat
  if layout.maxDepth > callDepthCpi then
    some s!"the program nests more than {callDepthCpi} calls"
  else if !(checkFrameLayout layout p && checkCertFrames layout ec hs) then
    some "a stack frame is too large, or calls are nested too deeply"
  else
    let cert := SpillCertSynth.synthSpillProgCert p sp layout.maxDepth true
    if checkSpillProgFrame layout ec hs sp cert p then none else some (spillRefusal layout ec hs sp cert p)

/-- The first place where the check of `certify --kernel-proof` refuses a load, a store or a memory call. The
optimized program must stay
off the saved registers and, if it has stack buffers, the rewrite of the raw program off the stack cell. -/
def refusal (res : CertifiedCompileResult) : Option String :=
  let raw := res.rawProg
  let inCell : Option String :=
    if raw.allocates then
      let (norm, facts) := CellNormal.normalize raw
      if CellNormal.checkNormal facts raw norm && norm.allocates then
        refusalIn norm (ReplayLayout.inferFrame norm) (CellCheck.noSpill norm.entry)
          (norm.helpers.toList.map CellCheck.noSpill)
      else some "the rewrite of a program with a stack buffer"
    else none
  inCell.orElse fun _ => refusalIn res.optProg (ReplayLayout.inferFrame raw) res.entryCert res.helperCerts

end LeanSVM.Compiler.StackReport
