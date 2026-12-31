import LeanSVM.Compiler.CertifyDriver
import LeanSVM.Verify.TransactionHandler
import LeanSVM.Verify.DslGenericEntry

/-!
Handlers whose two branches meet in a whole step and not in a word (lean-svm#244).

* `Offsets`: both branches read a word, at different offsets. A read in bounds cannot fail, so the block where
  they meet has no branch; the certifier proves that the tag it gets is `0`.
* `Helper`: both branches end in an out-of-line check that returns no value. Success then brings no word, and
  only a failure reads the payload.

The third shape of the issue, a pair chosen by `Scalar.ite`, is in `DslCertifyDiagTest`.
-/

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslGenericEntry

namespace LeanSVM.Verify.JoinShapesTest

namespace Offsets

@[inline, dsl_unroll] def readIt : Query (Fin 2) 1 (UInt64 × UInt8) := do
  let k ← byte 0 40
  let v ← branch (k == 0) (word 1 48) (word 1 56)
  check (v > 0) 5
  return (v, k)

@[inline] def handler (_ : UInt64) : Handler 1 (Fin 2) 1 (UInt64 × UInt8) Unit where
  targets := fun _ => 0
  specs := []
  errAlias := 9
  read := readIt
  compute := fun _ _ => Scalar.pure ()
  fields := fun _ a _ _ => Writes.put 0 a.1 Writes.nil
  event := fun _ _ _ => ⟨7, 0, 0, 0, 0⟩

def handle (input : Ptr) : SolanaM Unit := do
  dsl_entry handler getClockSlot 2 input

def entry (input : Ptr) (s : SvmState) : UInt64 × SvmState := SolanaM.runEntry (handle input) s

end Offsets

namespace Helper

@[noinline] def sameWord (a b : AccountView) : SolanaM Unit := do
  SolanaM.require ((← loadU64 (AccountView.dataPtr a) 0) == (← loadU64 (AccountView.dataPtr b) 32)) 1

@[inline, dsl_unroll] def checked {ι : Type} (i j : ι) : Query ι 1 Unit :=
  (do check ((← word i 0) == (← word j 32)) 1 : Query ι 1 Unit).specialize
    (fun c => sameWord (c.slot i) (c.slot j)) rfl

@[inline, dsl_unroll] def oneOf : Query (Fin 2) 1 Unit := do
  if (← same (.account 0) (.field 1 0)) then checked 0 1
  else findTrailing (.field 1 0) 3 4 {} (checked none (some 1))

@[inline] def handler (_ : UInt64) : Handler 1 (Fin 2) 1 UInt64 Unit where
  targets := fun _ => 0
  specs := []
  errAlias := 9
  read := do
    oneOf
    word 0 0
  compute := fun _ _ => Scalar.pure ()
  fields := fun _ a _ _ => Writes.put 0 a Writes.nil
  event := fun _ _ _ => ⟨7, 0, 0, 0, 0⟩

def handle (input : Ptr) : SolanaM Unit := do
  dsl_entry handler getClockSlot 2 input

def entry (input : Ptr) (s : SvmState) : UInt64 × SvmState := SolanaM.runEntry (handle input) s

end Helper

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let env ← Lean.getEnv
  for nm in [``Offsets.entry, ``Helper.entry] do
    if let .error err := LeanSVM.Compiler.compileEntrypointCertifiedStrict env nm then
      throwError "{nm} must certify: {err}"

end LeanSVM.Verify.JoinShapesTest
