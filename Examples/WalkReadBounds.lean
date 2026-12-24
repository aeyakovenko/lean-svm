/-
  Examples.WalkReadBounds
  Kernel-checked read-bounds VC on compiled handlers that reach the instruction data behind the
  account walk in a helper (`Input.skipAccounts`, `aeyakovenko/lean-svm#136`).

  `skipRest` walks from the second account over the other `n - 1`.  The variants that walk one
  account too many or one too few are rejected.
-/
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Compiler.CertifyDriver
import LeanSVM.Compiler.LowerTraceToExpr
import LeanSVM.Svm.ChainExt

set_option autoImplicit false

namespace Examples.WalkReadBounds

open LeanSVM LeanSVM.SBPF LeanSVM.Verify LeanSVM.Verify.DslGenericEntry LeanSVM.Compiler
open LeanSVM.Compiler.Proofs LeanSVM.Compiler.DataLenBounds LeanSVM.Svm

/-- Read the first byte of the instruction data after walking over `skip` accounts from the
    second one. -/
@[inline] def ixBehind (skip : UInt64 → UInt64) (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input 0
  let second ← AccountView.nextCursor (input + 8)
  let afterAccounts ← Input.skipAccounts second (skip n)
  let len ← loadU64 afterAccounts 0
  SolanaM.require (len ≥ 1) Err.invalidInstructionData
  let tag ← loadU8 afterAccounts 8
  SolanaM.require (tag == 0) Err.invalidInstructionData

def skipRest (input : Ptr) : SolanaM Unit := ixBehind (· - 1) input

def skipOneTooMany (input : Ptr) : SolanaM Unit := ixBehind (·) input

def skipOneTooFew (input : Ptr) : SolanaM Unit := ixBehind (· - 2) input

/-- Four declared accounts and whatever follows them. -/
def fourAccounts (input : Ptr) : SolanaM Unit :=
  unroll_entry (withPrefixFlat 4 input Err.invalidAccountData fun _ => pure ())

open Lean Elab Command in
run_cmd do
  for (src, name) in [(``skipRest, `skipRestProg), (``skipOneTooMany, `skipOneTooManyProg),
      (``skipOneTooFew, `skipOneTooFewProg), (``fourAccounts, `fourAccountsProg)] do
    match diagnoseStrict (← getEnv) src {} with
    | .error err => throwError "compiling {src} failed: {repr err}"
    | .ok res =>
      liftTermElabM <| addDecl <| .defnDecl
        { name := `Examples.WalkReadBounds ++ name
          levelParams := []
          type := mkConst ``LeanSVM.Compiler.Program
          value := toExpr res.optProg
          hints := .abbrev
          safety := .safe }

theorem skipRest_certified : (certifyReadBounds skipRestProg).isSome = true := by
  decide +kernel

theorem skipOneTooMany_rejected : certifyReadBounds skipOneTooManyProg = none := by
  decide +kernel

theorem skipOneTooFew_rejected : certifyReadBounds skipOneTooFewProg = none := by
  decide +kernel

theorem fourAccounts_certified : (certifyReadBounds fourAccountsProg).isSome = true := by
  decide +kernel

end Examples.WalkReadBounds
