import LeanSVM
import LeanSVM.Verify

/-! More steps after a `Query.branch` whose sides each end in a call: `certify` used to refuse it (lean-svm#244). -/

open LeanSVM LeanSVM.Input
open LeanSVM.Verify (Query)
open LeanSVM.Verify.Query

namespace Examples.CertifyBranchShapes

/-! Each side ends in a call of a `@[noinline]` helper: two helpers, then one helper with two arguments. -/

@[noinline] def above1 (v : UInt64) : SolanaM Unit := SolanaM.require (v > 1) 7
@[noinline] def above2 (v : UInt64) : SolanaM Unit := SolanaM.require (v > 2) 8

@[inline] def calls : Query (Fin 1) 0 Unit := do
  let k ← word 0 0
  let v ← word 0 8
  Query.branch (k == 0)
    (((Scalar.require (v > 1) 7).specialize (above1 v) rfl).query)
    (((Scalar.require (v > 2) 8).specialize (above2 v) rfl).query)
  let w ← word 0 16
  check (w > 0) 9

def callsEntry (input : Ptr) : SolanaM Unit := do
  let (a0, ix, pid) ← Input.parse1 input
  calls.run (Cursor.fixed (fun _ => a0) ix pid)

@[inline] def sameHelper : Query (Fin 1) 0 Unit := do
  let k ← word 0 0
  let v ← word 0 8
  let u ← word 0 24
  Query.branch (k == 0)
    (((Scalar.require (v > 1) 7).specialize (above1 v) rfl).query)
    (((Scalar.require (u > 1) 7).specialize (above1 u) rfl).query)
  let w ← word 0 16
  check (w > 0) 9

def sameHelperEntry (input : Ptr) : SolanaM Unit := do
  let (a0, ix, pid) ← Input.parse1 input
  sameHelper.run (Cursor.fixed (fun _ => a0) ix pid)

end Examples.CertifyBranchShapes
