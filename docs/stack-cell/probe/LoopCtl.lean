import LeanSVM.Runtime
import LeanSVM.CPI
import LeanSVM.Verify.StepLoop
set_option autoImplicit false
namespace LoopCtl
open LeanSVM

/- A: a hand-written loop whose body is an out-of-line helper with a buffer -/
@[noinline] def one (p : Ptr) : SolanaM Unit := do
  let b ← stackAlloc 40
  rawStoreU64 b 1
  let v ← rawLoadU64 b
  rawStoreU64 p v

def go (p : Ptr) (n i : UInt64) : SolanaM Unit := do
  if h : i < n then
    one p
    go p n (i + 1)
  else pure ()
termination_by n.toNat - i.toNat
decreasing_by
  have h1 := UInt64.lt_iff_toNat_lt.mp h
  have h2 := n.toNat_lt
  rw [UInt64.toNat_add]; simp; omega

def entryA : Ptr → SolanaM Unit := fun input => do
  go (input + 96) 3 0

/- B: the SDK loop with the same helper -/
def entryB : Ptr → SolanaM Unit := fun input => do
  LeanSVM.Verify.StepLoop.steps (fun _ => one (input + 96)) 0 3

/- C: pay several times in a loop, the transfer in an out-of-line helper -/
@[noinline] def pay (token src mint dst auth : AccountView) : SolanaM Unit := do
  CPI.checkTokenProg token
  CPI.tokenTransferChecked token src mint dst auth 1 0

def entryC : Ptr → SolanaM Unit := fun input => do
  let (token, src, mint, dst, auth, _, _) ← Input.parse5 input
  LeanSVM.Verify.StepLoop.steps (fun _ => pay token src mint dst auth) 0 3

/- D: the same with the transfer written in the loop body -/
def entryD : Ptr → SolanaM Unit := fun input => do
  let (token, src, mint, dst, auth, _, _) ← Input.parse5 input
  CPI.checkTokenProg token
  LeanSVM.Verify.StepLoop.steps (fun _ => CPI.tokenTransferChecked token src mint dst auth 1 0) 0 3

end LoopCtl
