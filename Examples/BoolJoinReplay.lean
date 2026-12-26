/-
  Examples.BoolJoinReplay
  Certification time regression: a `Bool` returned by a helper call crosses 20 nested join points.
  The replay search first takes each of these slots for a plain word. It has to remember the right kind:
  when every enclosing join replayed its continuation again, the time doubled per join, about 18 s at
  16 joins, 74 s at 18 and four times that here. `scripts/check-certify-examples.sh` certifies it under a time limit.
-/
import LeanSVM

open LeanSVM LeanSVM.Input

namespace Examples.BoolJoinReplay

def entrypoint (input : Ptr) : SolanaM Unit := do
  let x ← loadU64 input 0
  let mut flag := x == 1
  let c0 ← loadU64 input 16
  if c0 == 1 then
    flag ← pubkeyEq input (input + c0)
  storeU64 input 8 c0
  let c1 ← loadU64 input 24
  if c1 == 1 then
    flag ← pubkeyEq input (input + c1)
  storeU64 input 8 c1
  let c2 ← loadU64 input 32
  if c2 == 1 then
    flag ← pubkeyEq input (input + c2)
  storeU64 input 8 c2
  let c3 ← loadU64 input 40
  if c3 == 1 then
    flag ← pubkeyEq input (input + c3)
  storeU64 input 8 c3
  let c4 ← loadU64 input 48
  if c4 == 1 then
    flag ← pubkeyEq input (input + c4)
  storeU64 input 8 c4
  let c5 ← loadU64 input 56
  if c5 == 1 then
    flag ← pubkeyEq input (input + c5)
  storeU64 input 8 c5
  let c6 ← loadU64 input 64
  if c6 == 1 then
    flag ← pubkeyEq input (input + c6)
  storeU64 input 8 c6
  let c7 ← loadU64 input 72
  if c7 == 1 then
    flag ← pubkeyEq input (input + c7)
  storeU64 input 8 c7
  let c8 ← loadU64 input 80
  if c8 == 1 then
    flag ← pubkeyEq input (input + c8)
  storeU64 input 8 c8
  let c9 ← loadU64 input 88
  if c9 == 1 then
    flag ← pubkeyEq input (input + c9)
  storeU64 input 8 c9
  let c10 ← loadU64 input 96
  if c10 == 1 then
    flag ← pubkeyEq input (input + c10)
  storeU64 input 8 c10
  let c11 ← loadU64 input 104
  if c11 == 1 then
    flag ← pubkeyEq input (input + c11)
  storeU64 input 8 c11
  let c12 ← loadU64 input 112
  if c12 == 1 then
    flag ← pubkeyEq input (input + c12)
  storeU64 input 8 c12
  let c13 ← loadU64 input 120
  if c13 == 1 then
    flag ← pubkeyEq input (input + c13)
  storeU64 input 8 c13
  let c14 ← loadU64 input 128
  if c14 == 1 then
    flag ← pubkeyEq input (input + c14)
  storeU64 input 8 c14
  let c15 ← loadU64 input 136
  if c15 == 1 then
    flag ← pubkeyEq input (input + c15)
  storeU64 input 8 c15
  let c16 ← loadU64 input 144
  if c16 == 1 then
    flag ← pubkeyEq input (input + c16)
  storeU64 input 8 c16
  let c17 ← loadU64 input 152
  if c17 == 1 then
    flag ← pubkeyEq input (input + c17)
  storeU64 input 8 c17
  let c18 ← loadU64 input 160
  if c18 == 1 then
    flag ← pubkeyEq input (input + c18)
  storeU64 input 8 c18
  let c19 ← loadU64 input 168
  if c19 == 1 then
    flag ← pubkeyEq input (input + c19)
  storeU64 input 8 c19
  SolanaM.require flag 7
  storeU64 input 8 x

end Examples.BoolJoinReplay
