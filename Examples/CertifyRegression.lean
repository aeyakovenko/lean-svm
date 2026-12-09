/-
  Examples.CertifyRegression
  Programs that `--certify` used to reject even though the optimizer output was correct.

  `maskAfterShift`: `x <<< 64` is `x` (shift amounts wrap mod 64), so forwardOpt rewrites it to a
  copy and then drops the redundant `&&& 0xFFFFFFFF`. The checker recorded both "copy of `d &&& 3`"
  and "result of a 64-bit shift" for the same register, and `factsRange` returned the first
  (unbounded) range instead of the tightest one.
-/
import LeanSVM

open LeanSVM

namespace Examples.CertifyRegression

def maskAfterShift (d : UInt64) : UInt64 := ((d &&& 3) <<< 64) &&& 0xFFFFFFFF

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (outAcc, ix, _) ← Input.parse1 input
  let d ← loadU64 ix.ptr 0
  AccountView.writeDataU64 outAcc 0 (maskAfterShift d)

end Examples.CertifyRegression
