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

/-- A run that halts meets no refused syscall. -/
theorem not_sourceRefuses_of_monoHalts {m : MonoProgram} {ro : MonoRodata} {x : Input} {y : Output}
    (halts : MonoHalts m ro x y) : ¬ SourceRefuses m ro x := by
  rintro ⟨_, _, _, _, _, _, _, reach, trap⟩
  unfold MonoHalts at halts
  generalize MonoState.init m x = a at halts reach
  generalize hb : MonoState.halted y = b at halts
  induction halts with
  | refl =>
    subst hb
    cases reach with
    | step h _ => cases h
  | step h rest ih =>
    cases reach with
    | refl =>
      cases monoStep_deterministic h (.letTrap trap)
      subst hb
      cases rest with
      | step h' _ => cases h'
    | step h' reach' =>
      cases monoStep_deterministic h h'
      exact ih reach' hb

end LeanSVM.Compiler.LowerSemantics
