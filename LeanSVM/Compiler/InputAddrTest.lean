import LeanSVM.Compiler.CertifyDriver

/-!
# The checker on an address read from data (lean-svm#173)

A test of the checkers, not an example to copy: the address comes out of the instruction data. With `inputAddr` they
know that the address is in the input, so an access through it cannot reach the program's stack.

The strict compile runs the trace gate, which looks at stores only: that pair is checked below. The certificate
checker also refuses the load without the check: `load` and `uncheckedLoad` are run through `certify --kernel-proof`
by `scripts/check-certify-kernel.sh`, which also runs `entry`.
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

def load (input : Ptr) : SolanaM Unit := do
  let (acc, ix, _) ← Input.parse1 input
  let p ← loadU64 ix.ptr 0
  let q ← inputAddr p 8
  storeU64 (AccountView.dataPtr acc) 0 (← loadU64 q 0)

def uncheckedLoad (input : Ptr) : SolanaM Unit := do
  let (acc, ix, _) ← Input.parse1 input
  let p ← loadU64 ix.ptr 0
  storeU64 (AccountView.dataPtr acc) 0 (← loadU64 p 0)

/-! With no room asked for, an address in the input passes and one below it is refused. -/

example (s : SvmState) : inputAddr ACC_MEM_LO 0 s = .ok ACC_MEM_LO s := inputAddr_ok (by decide) (by decide) s

example (s : SvmState) : inputAddr (ACC_MEM_LO - 1) 0 s = .err Err.invalidAccountData s := rfl

open Lean Elab Command in
#eval show CommandElabM Unit from do
  match Compiler.compileEntrypointCertifiedStrict (← getEnv) ``entry with
  | .error e => throwError s!"InputAddrTest must certify: {e}"
  | .ok _ => pure ()
  match Compiler.compileEntrypointCertifiedStrict (← getEnv) ``unchecked with
  | .error _ => pure ()
  | .ok _ => throwError "InputAddrTest: the unchecked program certified, so this test tests nothing"

end LeanSVM.Compiler.InputAddrTest
