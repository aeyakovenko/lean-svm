/-
  LeanSVM.Compiler.SourceRefuses (#173):
  the source run reaches a syscall that refuses (a failing CPI, a null slice, a failing
  address derivation). In `SolanaM` this is an error result; on chain it ends the
  transaction. `EndToEndRefusal` shows that the machine then has no successful run.
-/
import LeanSVM.Compiler.LowerSemantics

set_option autoImplicit false

namespace LeanSVM.Compiler.LowerSemantics

open LeanSVM.Compiler.LowerSource LeanSVM.Compiler.LowerObservation

/-- The source state is at a syscall whose evaluation traps. -/
def Refusing (m : MonoProgram) (ro : MonoRodata) (s : MonoState) : Prop :=
  ∃ v sym args body e k mc,
    s = .running (.letBind v (.externCall sym args) body) e k mc ∧
    evalRhs m ro e mc (.externCall sym args) = .trap

/-- Some run of the source reaches a refused syscall. -/
def SourceRefuses (m : MonoProgram) (ro : MonoRodata) (x : Input) : Prop :=
  ∃ v sym args body e k mc,
    MonoStepStar m ro (MonoState.init m x)
      (.running (.letBind v (.externCall sym args) body) e k mc) ∧
    evalRhs m ro e mc (.externCall sym args) = .trap

end LeanSVM.Compiler.LowerSemantics
