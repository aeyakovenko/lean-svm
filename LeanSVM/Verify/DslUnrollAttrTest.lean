/-
  `@[dsl_unroll]`: a marked combinator is unfolded without being listed, an unmarked one is not.
  A constant in a condition is unfolded in the condition's `Decidable` instance too (lean-svm#286).
-/
import LeanSVM.Verify.DslGenericEntry

set_option autoImplicit false

namespace LeanSVM.Verify.DslUnrollAttrTest

open LeanSVM LeanSVM.Verify.DslEvent

@[inline, dsl_unroll] def marked (x : UInt64) : SolanaM UInt64 := Pure.pure (x + 1)
@[inline] def unmarked (x : UInt64) : SolanaM UInt64 := Pure.pure (x + 2)

def both (x : UInt64) : SolanaM UInt64 :=
  unroll_handler (marked x >>= fun y => unmarked y)

open Lean in
/-- The constants in the unrolled term of `name`. -/
private def unrolled (name : Name) : CoreM (Array Name) := do
  let .defnInfo d ← getConstInfo name | throwError "{name} is not a definition"
  let some app := d.value.find? fun e => e.isAppOfArity ``verifiedBody 4 | throwError "not unrolled"
  return (app.getArg! 1).getUsedConstants

#eval show Lean.CoreM Unit from do
  let used ← unrolled ``both
  if used.contains ``marked then throwError "the marked combinator was not unfolded"
  unless used.contains ``unmarked do throwError "the unmarked definition was unfolded"

@[dsl_unroll] def limit : UInt64 := 10

def atMostLimit (x : UInt64) : SolanaM UInt64 :=
  unroll_handler (if x ≤ limit then marked x else SolanaM.fail 7)

def atMostLimitEntry (x : UInt64) : SolanaM UInt64 :=
  unroll_entry (if x ≤ limit then marked x else SolanaM.fail 7)

#eval show Lean.CoreM Unit from do
  for name in [``atMostLimit, ``atMostLimitEntry] do
    if (← unrolled name).contains ``limit then throwError "{name}: the constant is left in the condition's instance"

end LeanSVM.Verify.DslUnrollAttrTest
