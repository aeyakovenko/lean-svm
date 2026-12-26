import LeanSVM.Compiler.CertifyDriver

/-!
# The checker on an address read from data (lean-svm#173)

A test of the checker, not an example to copy: the address comes out of the instruction data. With `inputAddr` the
checker knows that the address is in the input, so a store through it cannot reach the program's stack. The same store
without the check is refused. It has to be a store: a load through an unchecked address is accepted.
-/

set_option autoImplicit false

namespace LeanSVM.Compiler.InputAddrTest

open LeanSVM

def entry (input : Ptr) : SolanaM Unit := do
  let (_, ix, _) ← Input.parse1 input
  let p ← loadU64 ix.ptr 0
  let q ← inputAddr p 8
  storeU64 q 0 1

def unchecked (input : Ptr) : SolanaM Unit := do
  let (_, ix, _) ← Input.parse1 input
  let p ← loadU64 ix.ptr 0
  storeU64 p 0 1

open Lean Elab Command in
#eval show CommandElabM Unit from do
  match Compiler.compileEntrypointCertifiedStrict (← getEnv) ``entry with
  | .error e => throwError s!"InputAddrTest must certify: {e}"
  | .ok _ => pure ()
  match Compiler.compileEntrypointCertifiedStrict (← getEnv) ``unchecked with
  | .error _ => pure ()
  | .ok _ => throwError "InputAddrTest: the unchecked program certified, so this test tests nothing"

end LeanSVM.Compiler.InputAddrTest
