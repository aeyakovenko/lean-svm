import LeanSVM
import LeanSVM.Compiler.CertifyDriver

/-!
Loads and stores of every width, and `&&`, `||`, `==` and `xor` on `Bool`, as `Compiler.Meaning`
reads them back (lean-svm#173). `lean-svm certify ... --kernel-proof` reads these programs back from
their lowered code.
-/

set_option autoImplicit false

namespace LeanSVM.Verify.MeaningMemTest

open LeanSVM

/-- Copy four fields of account data, then check conditions on them. -/
def entry (input : Ptr) : SolanaM Unit := do
  let data := AccountView.dataPtr (Input.firstAccount input)
  let len ← AccountView.dataLen (Input.firstAccount input)
  SolanaM.require (64 ≤ len) Err.invalidAccountData
  let a ← loadU64 data 0
  let b ← loadU8 data 8
  let c ← loadU16 data 10
  let d ← loadU32 data 12
  let small := decide (a < 100)
  storeU8 data 16 b
  storeU16 data 18 c
  storeU32 data 20 d
  storeU64 data 24 a
  storeU16 data 32 (c >>> c)
  SolanaM.require (a != 0 && d != 1) Err.invalidInstructionData
  SolanaM.require (decide (a < 9) == decide (b < 9)) Err.invalidInstructionData
  SolanaM.require small Err.invalidInstructionData
  pure ()

/-! `||` and `xor` have entries of their own: two more matches in `entry` give a join point that takes a
`Bool`, which is not read back yet. -/

def orEntry (input : Ptr) : SolanaM Unit := do
  let a ← loadU64 input 0
  SolanaM.require (decide (a < 9) || decide (a == 64)) Err.invalidInstructionData
  pure ()

def xorEntry (input : Ptr) : SolanaM Unit := do
  let a ← loadU64 input 0
  SolanaM.require (xor (decide (a < 9)) (decide (a < 7))) Err.invalidInstructionData
  pure ()

end LeanSVM.Verify.MeaningMemTest
