import LeanSVM.Compiler.CertifyDriver
import LeanSVM.Math
import LeanSVM.Verify.DslEvent

/-!
Certifier diagnostics for two source shapes (lean-svm#190).

* A hand-written `match` on `Fin 3` as cursor selector keeps an impossible branch and is refused with
  `reachable .unreach`; the same program with `slot3` certifies.
* A `Scalar.ite` returning a pair followed by more steps certifies: each part of the pair goes to the join as
  its own value (lean-svm#244).
-/

open LeanSVM LeanSVM.Input LeanSVM.Math
open LeanSVM.Verify (Query)
open LeanSVM.Verify.Query
open LeanSVM.Verify.DslEvent (slot3)

namespace LeanSVM.Verify.DslCertifyDiagTest

/-- Three checks on three accounts, then a triple, through a `Fin 3` cursor. -/
@[inline] def preQ : Query (Fin 3) 0 (UInt64 × UInt64 × UInt64) := do
  let a ← word 1 0
  let b ← word 0 8
  let c ← add a b
  check ((← size 2) == 16) 7
  let d ← word 2 0
  check (d == 0 || c > a) 8
  let e ← word 1 8
  check (e > 0) 9
  let f ← word 0 0
  let g ← sub f e
  return (d, e, g)

@[inline] def postQ : Query (Fin 3) 0 (UInt64 × UInt64) := do
  let p ← word 1 16
  let q ← word 0 24
  check (p <= q) 10
  return (p, q)

def finSelEntry (input : Ptr) : SolanaM Unit := do
  let (a0, a1, a2, ix, pid) ← parseStrict3 input 1
  let sel (i : Fin 3) := match i with
    | ⟨0, _⟩ => a0
    | ⟨1, _⟩ => a1
    | ⟨2, _⟩ => a2
  let (x, y, z) ← preQ.run (Cursor.fixed sel ix pid)
  storeU64 (AccountView.dataPtr a0) 0 z
  let (p, q) ← postQ.run (Cursor.fixed sel ix pid)
  log64 x y z p q

/-- The twin of `finSelEntry` with `slot3`. -/
def slotSelEntry (input : Ptr) : SolanaM Unit := do
  let (a0, a1, a2, ix, pid) ← parseStrict3 input 1
  let (x, y, z) ← preQ.run (Cursor.fixed (slot3 a0 a1 a2) ix pid)
  storeU64 (AccountView.dataPtr a0) 0 z
  let (p, q) ← postQ.run (Cursor.fixed (slot3 a0 a1 a2) ix pid)
  log64 x y z p q

@[inline] def mint (amount navDep totSh : UInt64) : Scalar (UInt64 × UInt64) := do
  let pair ← Scalar.ite (totSh == 0)
    (do
      let tot ← Scalar.add navDep amount
      return (amount, tot))
    (do
      let tot ← Scalar.add totSh amount
      return (navDep, tot))
  Scalar.require (pair.1 >= 1) 7
  return pair

def pairFromIteEntry (input : Ptr) : SolanaM Unit := do
  let (_, _, ix, _) ← parseIxOnly input
  let a ← loadU64 ix.ptr 0
  let b ← loadU64 ix.ptr 8
  let c ← loadU64 ix.ptr 16
  let (x, y) ← unroll_handler [mint] (mint a b c).run
  log64 x y 0 0 0

private def certifyError? (env : Lean.Environment) (nm : Lean.Name) : Option String :=
  match LeanSVM.Compiler.compileEntrypointCertifiedStrict env nm with
  | .ok _ => none
  | .error err => some err

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let env ← Lean.getEnv
  if let some err := certifyError? env ``slotSelEntry then
    throwError "slotSelEntry must certify: {err}"
  if let some err := certifyError? env ``pairFromIteEntry then
    throwError "pairFromIteEntry must certify: {err}"
  for (nm, expected) in [(``finSelEntry, "reachable .unreach"),
      (``finSelEntry, "use slotN or a named position type")] do
    let some err := certifyError? env nm | throwError "{nm} now certifies; update this test"
    if (err.splitOn expected).length < 2 then
      throwError "{nm}: expected '{expected}' in: {err}"

end LeanSVM.Verify.DslCertifyDiagTest
