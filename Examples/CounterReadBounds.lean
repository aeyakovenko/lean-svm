/-
  Examples.CounterReadBounds
  Kernel-checked read-bounds VC on the compiled `Examples.Counter.entrypoint`
  (`aeyakovenko/lean-svm#136`).  The program is the optimized `SbfIR` that
  `lean-svm certify` checks: it is compiled from the source declaration while this module
  elaborates, not transcribed by hand.
-/
import Examples.Counter
import LeanSVM.Compiler.CertifyDriver
import LeanSVM.Compiler.LowerTraceToExpr
import LeanSVM.Svm.ChainExt

set_option autoImplicit false

namespace Examples.CounterReadBounds

open LeanSVM LeanSVM.SBPF LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.DataLenBounds LeanSVM.Svm

open Lean Elab Command in
run_cmd do
  match diagnoseStrict (← getEnv) `Examples.Counter.entrypoint {} with
  | .error err => throwError "compiling Examples.Counter.entrypoint failed: {repr err}"
  | .ok res =>
    liftTermElabM <| addDecl <| .defnDecl
      { name := `Examples.CounterReadBounds.counterProg
        levelParams := []
        type := mkConst ``LeanSVM.Compiler.Program
        value := toExpr res.optProg
        hints := .abbrev
        safety := .safe }

/-- The synthesized certificate is accepted.  It needs one account, has no helper calls and uses
    the one-argument entry.  `certifyReadBounds` returns only certificates that
    `checkDataLenBounds` accepts. -/
theorem counter_read_bounds_certified :
    (certifyReadBounds counterProg).map (fun c => (c.minSlots, c.entry.rank, usesIxParam c)) =
      some (1, 0, false) := by
  decide +kernel

/-- Every memory access of the compiled counter stays within live account data, on every
    transaction without duplicate accounts that has at least one account. -/
theorem counter_read_bounds_safe (rodataBytes : ByteArray) (rodataBase : UInt64)
    (cpiTcb : VerifyCpiHandler → Prop) (cert : DataLenBoundsCert)
    (h : certifyReadBounds counterProg = some cert) :
    ReadBoundsSafe rodataBytes rodataBase cpiTcb cert counterProg := by
  have hShape := counter_read_bounds_certified
  rw [h] at hShape
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hShape
  exact readBoundsSafe_of_check (certifyReadBounds_checks h) (by omega) hShape.2.2

#eval LeanSVM.Verify.Hygiene.auditNamespace "Examples.CounterReadBounds."

end Examples.CounterReadBounds
