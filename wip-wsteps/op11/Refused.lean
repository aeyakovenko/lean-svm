import LeanSVM.Verify.OfferCallRun
import LeanSVM.Verify.PassedWalkCommand
import LeanSVM.Compiler.CertifyDriver
set_option autoImplicit false

/-! Refused by `--certify`: `rA` and `rB` in `lookBody` are a record of an account or one of zeros on the stack,
chosen by the result of a search. Without the `require`, or without the two counter stores, it certifies. With the
choice inside a branch that copies, the whole spike certifies (`copyRecord` in `Op11Spike.lean`). -/

open Lean Elab Term in
elab "unroll_reached " root:ident " [" ds:ident,* "] " t:term : term => do
  let w ← realizeGlobalConstNoOverload root
  let ids : Array Ident := ds.getElems ++ (LeanSVM.Verify.PassedWalk.reached (← getEnv) w).map mkIdent
  elabTerm (← `(unroll_entry_flat [$ids,*] $t)) none

namespace Refused
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query
open LeanSVM.Verify.PassedWalk (layout findId up)

@[inline, dsl_unroll] def copyWords (src dst : Ptr) : List (UInt64 × UInt64) → SolanaM Unit
  | [] => pure ()
  | (a, b) :: rest => do
    storeU64 dst b (← loadU64 src a)
    copyWords src dst rest

@[inline, dsl_unroll] def findAt (first id : UInt64) (key : Ptr) : SolanaM UInt64 := do
  let j ← findId first 8 (layout 96 0 8) id 0
  if j < 8 then
    SolanaM.require (← pubkeyEq (first + j * 96 + 16) key) Err.invalidAccountData
  return j

@[inline, dsl_unroll] def lookBody (acc dataA dataB run : UInt64) : SolanaM Unit := do
  let acc : AccountView := acc
  let data := AccountView.dataPtr acc
  let id ← loadU64 data 8
  let firstA := dataA + 136
  let firstB := dataB + 136
  let jA ← findAt firstA id (AccountView.keyPtr acc)
  let jB ← findAt firstB id (AccountView.keyPtr acc)
  SolanaM.require (jA < 8 || jB < 8) Err.invalidArgument
  storeU64 run 40 ((← loadU64 run 40) + LeanSVM.Verify.OfferCall.pick jA 8 1 0)
  storeU64 run 48 ((← loadU64 run 48) + LeanSVM.Verify.OfferCall.pick jB 8 1 0)
  let inp := run + 224
  let out := run + 640
  let rA := if jA < 8 then firstA + jA * 96 else run + 128
  let rB := if jB < 8 then firstB + jB * 96 else run + 128
  copyWords rA inp [(0, 136), (48, 144), (56, 152), (64, 160), (72, 168), (80, 176), (88, 184)]

@[noinline] def lookOne (acc dataA dataB run : UInt64) : SolanaM Unit :=
  unroll_reached lookBody [lookBody, copyWords, findAt] (lookBody acc dataA dataB run)

def lookLoop (acc dataA dataB run i : UInt64) : SolanaM Unit := do
  if h : i ≥ 16 then return ()
  else
    if i ≥ (← loadU64 run 16) then return ()
    lookOne acc dataA dataB run
    lookLoop acc dataA dataB run (i + 1)
termination_by (16 - i).toNat
decreasing_by exact up h

def entry (input : Ptr) : SolanaM Unit := do
  let run ← stackAlloc 1024
  storeU64 run 16 (← loadU64 input 0)
  lookLoop (input + 8) (input + 96) (input + 10400) run 0

end Refused
