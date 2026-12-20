/-
  Examples.JoinPerfRegression
  Regression & benchmark program for `aeyakovenko/lean-svm#134`:
  deeply nested multi-parameter join points carrying many live variables across branches,
  exercising `LowerEdgeFast.protectedAllForSet`, `LowerControl.checkJpFast`,
  `LowerControl.checkJmpFast`, `LowerControl.blockAtFast`, and `LowerTrace.inferMasks`.
-/
import LeanSVM

open LeanSVM

namespace Examples.JoinPerfRegression

/-- Multi-step stateful update carrying 16 live values across 16 nested join points,
    where every branch computes a multi-value join result and all live values remain
    used at the end so DCE preserves the full live-variable environment. -/
def entrypoint (input : Ptr) : SolanaM Unit := do
  let (acc0, acc1, ix, progId) ← Input.parse2 input
  let w0 ← AccountView.isWritable acc0
  SolanaM.require w0 Err.invalidAccountData
  let w1 ← AccountView.isWritable acc1
  SolanaM.require w1 Err.invalidAccountData
  let own0 ← pubkeyEq (AccountView.ownerPtr acc0) progId
  SolanaM.require own0 Err.illegalOwner
  let len0 ← AccountView.dataLen acc0
  SolanaM.require (len0 >= 128) Err.invalidAccountData
  let len1 ← AccountView.dataLen acc1
  SolanaM.require (len1 >= 128) Err.invalidAccountData
  SolanaM.require (ix.len >= 32) Err.invalidInstructionData
  let d0 := AccountView.dataPtr acc0
  let d1 := AccountView.dataPtr acc1
  let v0 ← loadU64 d0 0
  let v1 ← loadU64 d0 8
  let v2 ← loadU64 d0 16
  let v3 ← loadU64 d0 24
  let v4 ← loadU64 d0 32
  let v5 ← loadU64 d0 40
  let v6 ← loadU64 d0 48
  let v7 ← loadU64 d0 56
  let k0 ← loadU64 ix.ptr 0
  let k1 ← loadU64 ix.ptr 8
  let k2 ← loadU64 ix.ptr 16
  let k3 ← loadU64 ix.ptr 24
  let u0 ← loadU64 d1 0
  let u1 ← loadU64 d1 8
  let u2 ← loadU64 d1 16
  let u3 ← loadU64 d1 24
  let (a0, b0) := if (k0 &&& 1) == 0 then (v0 + k0, u0 + 1) else (v0 + k1, u0 + 2)
  let (a1, b1) := if (k0 &&& 2) == 0 then (v1 + a0, u1 + b0) else (v1 + b0, u1 + a0)
  let (a2, b2) := if (k0 &&& 4) == 0 then (v2 + a1, u2 + b1) else (v2 + k2, u2 + k3)
  let (a3, b3) := if (k0 &&& 8) == 0 then (v3 + a2, u3 + b2) else (v3 + b2, u3 + a2)
  let (a4, b4) := if (k1 &&& 1) == 0 then (v4 + a3, b3 + k0) else (v4 + k1, b3 + a3)
  let (a5, b5) := if (k1 &&& 2) == 0 then (v5 + a4, b4 + k2) else (v5 + b4, b4 + a4)
  let (a6, b6) := if (k1 &&& 4) == 0 then (v6 + a5, b5 + k3) else (v6 + k0, b5 + a5)
  let (a7, b7) := if (k1 &&& 8) == 0 then (v7 + a6, b6 + k1) else (v7 + b6, b6 + a6)
  let (c0, c1) ←
    if (k2 &&& 1) == 0 then do
      let t ← checkedAdd64 a0 b0
      let r ← checkedAdd64 t a4
      pure (r, b4 + 1)
    else do
      let t ← checkedAdd64 a1 b1
      let r ← checkedAdd64 t a5
      pure (r, b5 + 2)
  let (c2, c3) ←
    if (k2 &&& 2) == 0 then do
      let t ← checkedAdd64 a2 b2
      let r ← checkedAdd64 t a6
      pure (r, b6 + c0)
    else do
      let t ← checkedAdd64 a3 b3
      let r ← checkedAdd64 t a7
      pure (r, b7 + c1)
  let (c4, c5) ←
    if (k3 &&& 1) == 0 then do
      let t ← checkedAdd64 c0 c2
      pure (t + v0 + v1 + v2 + v3, c1 + c3 + u0 + u1)
    else do
      let t ← checkedAdd64 c1 c3
      pure (t + v4 + v5 + v6 + v7, c0 + c2 + u2 + u3)
  let (c6, c7) ←
    if (k3 &&& 2) == 0 then do
      let s0 ← checkedAdd64 c4 a0
      let s1 ← checkedAdd64 c5 b0
      pure (s0 + a2 + a4 + a6, s1 + b2 + b4 + b6)
    else do
      let s0 ← checkedAdd64 c4 a1
      let s1 ← checkedAdd64 c5 b1
      pure (s0 + a3 + a5 + a7, s1 + b3 + b5 + b7)
  storeU64 d0 0 (c6 + v0)
  storeU64 d0 8 (c7 + v1)
  storeU64 d0 16 (c4 + v2 + a0)
  storeU64 d0 24 (c5 + v3 + b0)
  storeU64 d0 32 (c0 + v4 + a1)
  storeU64 d0 40 (c1 + v5 + b1)
  storeU64 d0 48 (c2 + v6 + a2)
  storeU64 d0 56 (c3 + v7 + b2)
  storeU64 d1 0 (a3 + b3 + u0 + k0)
  storeU64 d1 8 (a4 + b4 + u1 + k1)
  storeU64 d1 16 (a5 + b5 + u2 + k2)
  storeU64 d1 24 (a6 + b6 + u3 + k3)
  storeU64 d1 32 (a7 + b7 + c6 + c7)

end Examples.JoinPerfRegression
