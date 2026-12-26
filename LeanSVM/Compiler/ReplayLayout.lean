/- Derive a common frame layout for raw IR, optimized IR and machine certificates.
   The rank computation supplies a candidate only. All conclusions use the existing checkers. -/
import LeanSVM.Compiler.SpillReachability
import LeanSVM.Compiler.LowerReachSafety

set_option autoImplicit false
namespace LeanSVM.Compiler.ReplayLayout
open LeanSVM ProgramRefinement ProgramMachine CertifiedAdmissibility ExecutionContract
open RuntimeFrameSafety SpillReachability LowerReachSafety LowerCertificate LowerObservation

/-- Longest outgoing path by bounded relaxation on the raw call graph. Node 0 is the entry.
    Optimizer pruning can remove edges. Both graphs are checked with the same ranks. -/
def inferFrame (p : Program) : FrameLayoutCert := Id.run do
  let edges := (#[p.entry] ++ p.helpers).map (directCalleesOfFunc p)
  let mut ranks := Array.replicate edges.size 0
  for _ in [:min edges.size LeanSVM.Compiler.maxCallDepth] do
    let next := edges.map fun es => es.foldl (fun r i => max r (ranks[i]! + 1)) 0
    if next == ranks then break
    ranks := next
  let labels := p.helpers.toList.zip ranks.toList.tail
  return ⟨ranks.foldl max 0, 4096, ranks[0]!, labels.map fun (f, r) => (f.labelPrefix, r)⟩

/-- The static frame check: the layout covers both programs and every call site of the lowering. -/
def check (ctx : LowerCtx) (p : Program) (ec : FuncCert) (hs : List FuncCert) (layout : FrameLayoutCert) : Bool :=
  checkFrameLayout layout ctx.target && checkCertCallDepths layout ctx &&
    checkFrameLayout layout p && checkCertFrames layout ec hs

theorem inferred_depth_two : inferFrame RuntimeFrameSafety.witnessProg =
    { RuntimeFrameSafety.witnessCert with maxFrameBytes := 4096 } := by decide +kernel

end LeanSVM.Compiler.ReplayLayout
open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.ReplayLayout.")
