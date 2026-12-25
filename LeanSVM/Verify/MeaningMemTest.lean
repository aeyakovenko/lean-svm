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

/-- Functions that end with a store. -/
@[noinline] def mark (data : Ptr) (x : UInt8) : SolanaM Unit := storeU8 data 34 x

@[noinline] def stamp (data : Ptr) (x : UInt64) : SolanaM Unit := storeU64 data 40 (x + 1)

/-- Copy four fields of account data, then check conditions on them. So many conditions in one
function make join points that take a `Bool`. -/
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
  mark data b
  stamp data a
  SolanaM.require (a != 0 && d != 1) Err.invalidInstructionData
  SolanaM.require (decide (a < 9) == decide (b < 9)) Err.invalidInstructionData
  SolanaM.require small Err.invalidInstructionData
  SolanaM.require (decide (a < 9) || decide (a == 64)) Err.invalidInstructionData
  SolanaM.require (xor (decide (a < 9)) (decide (a < 7))) Err.invalidInstructionData
  pure ()

end LeanSVM.Verify.MeaningMemTest
