import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.DslLoop

/-! The unrollers unfold a constant in the `Decidable` instance of a condition as well as in the condition, so
no later rewrite of the condition meets an instance for the old one (lean-svm#286). -/

set_option autoImplicit false

namespace LeanSVM.Verify.UnrollInstancesTest
open LeanSVM

def limit : UInt64 := 7

@[inline] def guarded (x : UInt64) : SolanaM UInt64 := do
  if x > limit then return 1
  if decide (x = limit) then return 2 else return 0

def viaHandler (x : UInt64) : SolanaM UInt64 := unroll_handler [guarded, limit] (guarded x)
def viaEntry (x : UInt64) : SolanaM UInt64 := unroll_entry_flat [guarded, limit] (guarded x)
def viaLoop (x : UInt64) : SolanaM UInt64 := unroll_loop [guarded, limit] (guarded x)

open Lean Meta in
/-- `n` is `verifiedBody` or `verifiedLoop` of the body that is compiled and its spec. Only the spec may name `limit`. -/
def checkUnfolded (n : Name) : MetaM Unit := do
  let some value := (← getConstInfo n).value? | throwError "{n} has no value"
  lambdaTelescope value fun _ body => do
    let #[_, compiled, spec, _] := body.getAppArgs | throwError "{n}: not a verified body"
    let names (e : Expr) : Bool := (e.find? (·.isConstOf ``limit)).isSome || (e.find? (·.isConstOf ``guarded)).isSome
    unless names spec do throwError "{n}: the spec does not name `limit`, so this test shows nothing"
    if names compiled then throwError "{n}: the compiled body still names `limit`"

#eval checkUnfolded ``viaHandler
#eval checkUnfolded ``viaEntry
#eval checkUnfolded ``viaLoop

end LeanSVM.Verify.UnrollInstancesTest
