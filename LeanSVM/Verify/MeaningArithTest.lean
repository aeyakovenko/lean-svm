import LeanSVM
import LeanSVM.Compiler.CertifyDriver

/-!
Arithmetic that `Compiler.Meaning` reads back (lean-svm#173): word, `UInt32`, `UInt16` and `UInt8`
operations, comparisons and conversions. Division below 64 bits is not here: strict lowering refuses it.
`lean-svm certify ... --kernel-proof` reads this program back from its lowered code.
-/

set_option autoImplicit false

namespace LeanSVM.Verify.MeaningArithTest

open LeanSVM

/-- Account data: two words and a byte in, five words out. -/
def entry (input : Ptr) : SolanaM Unit := do
  let acc := Input.firstAccount input
  let data := AccountView.dataPtr acc
  let len ← AccountView.dataLen acc
  SolanaM.require (64 ≤ len) Err.invalidAccountData
  let a ← loadU64 data 0
  let b ← loadU64 data 8
  let s ← loadU8 data 16
  SolanaM.require (s ≤ 70) Err.invalidInstructionData
  let c := s.toUInt64
  -- No check on `b` before it divides.
  storeU64 data 24 ((a * b) ||| (a / b) ||| (a % b))
  SolanaM.require (a < b) Err.invalidInstructionData
  storeU64 data 32 ((a <<< c) ||| (b >>> c))
  let x := a.toUInt32
  let y := b.toUInt32
  SolanaM.require (x < y) Err.invalidInstructionData
  storeU64 data 40 ((x * y + x - y).toUInt64)
  storeU64 data 48 (((x <<< y) ||| (x >>> y)).toUInt64 + (s * s + s).toUInt64)
  storeU64 data 56 ((a.toUInt16 * b.toUInt16).toUInt64 + (x ^^^ y).toUInt64)
  pure ()

end LeanSVM.Verify.MeaningArithTest
