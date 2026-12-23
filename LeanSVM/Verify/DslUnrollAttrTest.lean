/-
  `@[dsl_unroll]`: a marked combinator is unfolded without being listed, an unmarked one is not.
-/
import LeanSVM.Verify.DslEvent

set_option autoImplicit false

namespace LeanSVM.Verify.DslUnrollAttrTest

open LeanSVM LeanSVM.Verify.DslEvent

@[inline, dsl_unroll] def marked (x : UInt64) : SolanaM UInt64 := Pure.pure (x + 1)
@[inline] def unmarked (x : UInt64) : SolanaM UInt64 := Pure.pure (x + 2)

def both (x : UInt64) : SolanaM UInt64 :=
  unroll_handler (marked x >>= fun y => unmarked y)

open Lean in
/-- The unrolled term of `both`. -/
private def unrolled : CoreM (Array Name) := do
  let .defnInfo d ← getConstInfo ``both | throwError "both is not a definition"
  let some app := d.value.find? fun e => e.isAppOfArity ``verifiedBody 4 | throwError "not unrolled"
  return (app.getArg! 1).getUsedConstants

#eval show Lean.CoreM Unit from do
  let used ← unrolled
  if used.contains ``marked then throwError "the marked combinator was not unfolded"
  unless used.contains ``unmarked do throwError "the unmarked definition was unfolded"

end LeanSVM.Verify.DslUnrollAttrTest
