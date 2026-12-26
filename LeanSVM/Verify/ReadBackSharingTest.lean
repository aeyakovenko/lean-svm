import LeanSVM.Compiler.CertKernel

/-!
# The read-back of a value that is read twice (`lean-svm#173`)

Each line below reads `x` twice. When the read-back wrote a value's text at each place that read it,
the text doubled with each line and these 36 lines needed more than 40 GB.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.ReadBackSharingTest
open LeanSVM

@[noinline] def mix (x : UInt64) : UInt64 :=
  let x := (x ^^^ (x >>> 1)) * 3
  let x := (x ^^^ (x >>> 2)) * 5
  let x := (x ^^^ (x >>> 3)) * 7
  let x := (x ^^^ (x >>> 4)) * 9
  let x := (x ^^^ (x >>> 5)) * 11
  let x := (x ^^^ (x >>> 6)) * 13
  let x := (x ^^^ (x >>> 7)) * 15
  let x := (x ^^^ (x >>> 8)) * 17
  let x := (x ^^^ (x >>> 9)) * 19
  let x := (x ^^^ (x >>> 10)) * 21
  let x := (x ^^^ (x >>> 11)) * 23
  let x := (x ^^^ (x >>> 12)) * 25
  let x := (x ^^^ (x >>> 13)) * 27
  let x := (x ^^^ (x >>> 14)) * 29
  let x := (x ^^^ (x >>> 15)) * 31
  let x := (x ^^^ (x >>> 16)) * 33
  let x := (x ^^^ (x >>> 17)) * 35
  let x := (x ^^^ (x >>> 18)) * 37
  let x := (x ^^^ (x >>> 19)) * 39
  let x := (x ^^^ (x >>> 20)) * 41
  let x := (x ^^^ (x >>> 21)) * 43
  let x := (x ^^^ (x >>> 22)) * 45
  let x := (x ^^^ (x >>> 23)) * 47
  let x := (x ^^^ (x >>> 24)) * 49
  let x := (x ^^^ (x >>> 25)) * 51
  let x := (x ^^^ (x >>> 26)) * 53
  let x := (x ^^^ (x >>> 27)) * 55
  let x := (x ^^^ (x >>> 28)) * 57
  let x := (x ^^^ (x >>> 29)) * 59
  let x := (x ^^^ (x >>> 30)) * 61
  let x := (x ^^^ (x >>> 31)) * 63
  let x := (x ^^^ (x >>> 32)) * 65
  let x := (x ^^^ (x >>> 33)) * 67
  let x := (x ^^^ (x >>> 34)) * 69
  let x := (x ^^^ (x >>> 35)) * 71
  let x := (x ^^^ (x >>> 36)) * 73
  x

def entry : Ptr → SolanaM Unit := fun input => do
  let x ← rawLoadU64 (input + 96)
  rawStoreU64 (input + 104) (mix x)

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  IO.FS.withTempDir fun dir => do
    let out := dir / "ReadBack.lean"
    let code ← LeanSVM.Compiler.CertKernel.writeReadBack env "LeanSVM.Verify.ReadBackSharingTest"
      ``entry out
    unless code == 0 do throwError "the program is not read back"
    let size := (← IO.FS.readFile out).utf8ByteSize
    unless size < 300000 do throwError "the read-back has {size} bytes"

end LeanSVM.Verify.ReadBackSharingTest
