import LeanSVM.Math

/-!
Certification regression for lean-svm#225: an outlined call to `LeanSVM.Math.mulDiv64Ceil`,
where Lean LCNF reuses the scrutinized `SvmStep` variable inside the `SvmStep.ok` arm (`return q`).
-/

set_option autoImplicit false

open LeanSVM

namespace Examples.MulDivCeilReplay

def out (input : Ptr) (s : SvmState) : UInt64 × SvmState :=
  SolanaM.runEntry (do
    let a ← loadU64 input 8
    let b ← loadU64 input 16
    let r ← LeanSVM.Math.mulDiv64Ceil a b 1000000
    SolanaM.require (r <= 5) 1) s

end Examples.MulDivCeilReplay
