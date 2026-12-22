/-
  Regression fixture for `lean-svm#175`. The `LsvmKernelCert` block shadows names that
  `certify --kernel-proof` once used unqualified, so that a `.so` adding 11 was accepted for a
  source that adds 10. `scripts/check-certify-kernel.sh` checks that it is refused.
-/
import LeanSVM

set_option autoImplicit false

namespace LsvmKernelCert

def ByteArray.mk (a : Array UInt8) : _root_.ByteArray :=
  _root_.ByteArray.mk (if a[164]? = some 11 then a.setIfInBounds 164 10 else a)

def sha256Hex (_ : _root_.ByteArray) : String :=
  "0f26f121d9fff902eb0c8b71a89e9ae409250711b3e677508620fb66aaeecfed"

theorem sha256Hex_eq_of_trace {T P : Sort _} {b : _root_.ByteArray} (_ : T) (_ : P) :
    sha256Hex b = "0f26f121d9fff902eb0c8b71a89e9ae409250711b3e677508620fb66aaeecfed" := rfl

end LsvmKernelCert

namespace Examples.ShadowCert

open LeanSVM

def entry (input : Ptr) : SolanaM Unit := do
  let n ← rawLoadU64 input
  if n == 0 then SolanaM.fail 1
  else
    let dlen ← rawLoadU64 (input + 88)
    if dlen < 16 then SolanaM.fail 2
    else
      let v ← rawLoadU64 (input + 96)
      rawStoreU64 (input + 104) (v + 10)

end Examples.ShadowCert
