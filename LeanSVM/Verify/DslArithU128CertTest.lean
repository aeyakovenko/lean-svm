import LeanSVM.Verify.Arguments
import LeanSVM.Verify.DslArithU128
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.HandlerForm
import LeanSVM.Verify.Hygiene
import LeanSVM.Compiler.CertifyDriver

/-!
Handlers with the 128-bit arithmetic of `DslArithU128` (`lean-svm#146`) compile and certify, without a heap.
-/

set_option autoImplicit false

namespace LeanSVM.Verify.DslArithU128CertTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArithU128

arguments ProductArgs where
  price : u64 @ 0
  factor : u64
  expo : u64

/-- A price times a factor in 128 bits, divided, brought to six decimals, and multiplied again. -/
def product (_now : UInt64) : Handler 1 (Fin 1) 24 (UInt64 × UInt64 × UInt32) UInt64 where
  targets := fun _ => 0
  specs := [(0, { writable := true, minSize := 48 })]
  errAlias := Err.invalidAccountData
  read := do
    let price ← ProductArgs.arg.price
    let factor ← ProductArgs.arg.factor
    let expo ← ProductArgs.arg.expo
    return (price, factor, expo.toUInt32)
  compute r _ := do
    let hi ← Scalar.mulHi r.1 r.2.1
    let quot ← Scalar.divU128 hi (r.1 * r.2.1) 100 true
    let scaled ← Scalar.scaleE6 quot r.2.2 false
    mulDiv64Sat scaled r.2.1 1000
  fields _ _ _ res := Writes.put 40 res Writes.nil
  event _ _ res := ⟨1, res, 0, 0, 0⟩

arguments ScaledArgs where
  hi : u64 @ 0
  lo : u64
  expo : u64

/-- A 128-bit number with a decimal exponent, brought to six decimals. -/
def scaled (_now : UInt64) : Handler 1 (Fin 1) 24 (UInt64 × UInt64 × UInt32) UInt64 where
  targets := fun _ => 0
  specs := [(0, { writable := true, minSize := 48 })]
  errAlias := Err.invalidAccountData
  read := do
    let hi ← ScaledArgs.arg.hi
    let lo ← ScaledArgs.arg.lo
    let expo ← ScaledArgs.arg.expo
    return (hi, lo, expo.toUInt32)
  compute r _ := do
    let six ← Scalar.scaleU128ToE6 r.1 r.2.1 r.2.2 true
    mulDiv64CeilSat six 1000 3
  fields _ _ _ res := Writes.put 40 res Writes.nil
  event _ _ res := ⟨2, res, 0, 0, 0⟩

def productEntry (input : Ptr) : SolanaM Unit := do
  dsl_entry product getClockSlot 1 input

def scaledEntry (input : Ptr) : SolanaM Unit := do
  dsl_entry scaled getClockSlot 1 input

#eval show Lean.Elab.Command.CommandElabM Unit from do
  for name in [``productEntry, ``scaledEntry] do
    match LeanSVM.Compiler.compileEntrypointCertifiedStrict (← Lean.getEnv) name with
    | .ok res =>
      if !res.lowerValid || res.heapBytes != 0 then throwError "{name}: {res.lowerValid} {res.heapBytes}"
    | .error e => throwError "{name}: {e}"

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslArithU128CertTest."

end LeanSVM.Verify.DslArithU128CertTest
