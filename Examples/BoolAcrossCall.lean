import LeanSVM.Compiler.CertifyDriver
import LeanSVM.Verify.Hygiene

/-!
# A `Bool` from before a call with two result words, used at a join after it (lean-svm#173)

In `price` the test `param == 0` is made before the call and its register stands for `false` at a join after it.
The replay has to know after the call that the register holds 0 or 1.
-/

open LeanSVM

namespace Examples.BoolAcrossCall

@[noinline] def quotient (a b : UInt64) : SolanaM UInt64 := do
  SolanaM.require (b != 0) 7
  return a / b

@[noinline] def price (buys fired : Bool) (mark trigger param : UInt64) : SolanaM UInt64 := do
  if trigger == 0 || param == 0 then return 0
  let step ← quotient trigger param
  let met :=
    if buys then trigger <= mark && step <= mark - trigger
    else step < trigger && mark <= trigger - step
  if !(fired || met) then return 0
  return mark

def entry (input : Ptr) : SolanaM Unit := do
  let (acc, ix, _) ← Input.parse1 input
  let a ← loadU64 ix.ptr 0
  let b ← loadU64 ix.ptr 8
  let c ← loadU64 ix.ptr 16
  let buys := (← loadU8 ix.ptr 24) != 0
  let fired := (← loadU8 ix.ptr 25) != 0
  let p ← price buys fired a b c
  storeU64 (AccountView.dataPtr acc) 0 p

open Lean Elab Command in
#eval show CommandElabM Unit from do
  match Compiler.compileEntrypointCertifiedStrict (← getEnv) ``entry with
  | .error e => throwError s!"BoolAcrossCall must certify: {e}"
  | .ok _ => pure ()

end Examples.BoolAcrossCall
