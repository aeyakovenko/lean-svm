/-
  LeanSVM.Compiler.SyscallErrorTrap (`lean-svm#173`): what a failing syscall means for the lowered
  program, as a statement about whole runs.

  `SolanaM` short-circuits to `.err code` while every lowered layer traps, because `IRSyscallSem`
  has no abort-with-code outcome. A run that reaches a failing syscall therefore never halts. So
  `ChainRefines.errRefines`, which asks for a halt with `retCode = code`, cannot be proved for a
  program with a reachable failing CPI. Both sides still leave the chain unchanged
  (`ExecutionContract.syscall_error_semantics`).
-/
import LeanSVM.Compiler.ExecutionContract

set_option autoImplicit false

namespace LeanSVM.Compiler.SyscallErrorTrap

open LeanSVM LeanSVM.Compiler LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.LowerSemantics
open LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.LowerSource

/-- A state one step from `trapped` rules out every halting run through it. -/
theorem no_halt_through_trap {m : MonoProgram} {ro : MonoRodata} {a s : MonoState} {y : Output}
    (hReach : MonoStepStar m ro a s) (hTrap : MonoStep m ro s .trapped) :
    ¬ MonoStepStar m ro a (.halted y) := by
  intro hHalt
  induction hReach with
  | refl s =>
    cases hHalt with
    | refl => exact monoStep_halted_stuck hTrap
    | step h rest =>
      cases monoStep_deterministic hTrap h
      cases rest with
      | step h' _ => cases h'
  | step h _ ih =>
    cases hHalt with
    | refl => exact monoStep_halted_stuck h
    | step h' rest =>
      cases monoStep_deterministic h h'
      exact ih hTrap rest

/-- A lowered run that reaches a failing `sol_invoke_signed_c` has no halting outcome. -/
theorem failing_cpi_never_halts {m : MonoProgram} {ro : MonoRodata} {x : Input} {e : MonoEnv}
    {k : MonoKont} {mc : MonoMach} {v : MonoVar} {args : List MonoAtom} {body : MonoCode}
    {a1 a2 a3 a4 a5 rc : UInt64} {sErr : SvmState}
    (hReach : MonoStepStar m ro (MonoState.init m x)
      (.running (.letBind v (.externCall "sol_invoke_signed_c" args) body) e k mc))
    (hArgs : evalAtoms e args =
      some [.scalar a1, .scalar a2, .scalar a3, .scalar a4, .scalar a5])
    (hFail : sysInvokeSignedC a1 a2 a3 a4 a5 (SvmState.ofMemMeta mc.mem mc.host) = .err rc sErr) :
    ∀ y, ¬ MonoHalts m ro x y := by
  intro y
  have hNone :
      solanaSyscallSem.call "sol_invoke_signed_c" (a1, a2, a3, a4, a5) mc.mem mc.host = none := by
    simp [solanaSyscallSem, hFail]
  exact no_halt_through_trap hReach
    (ExecutionContract.externCall_none_traps m ro e k mc v "sol_invoke_signed_c" args body
      [.scalar a1, .scalar a2, .scalar a3, .scalar a4, .scalar a5] (a1, a2, a3, a4, a5)
      hArgs rfl hNone)

end LeanSVM.Compiler.SyscallErrorTrap

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.SyscallErrorTrap."
