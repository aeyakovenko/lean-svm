import LeanSVM
import LeanSVM.Verify

/-! `Query.branch` followed by more steps, in the two shapes `certify` used to refuse (lean-svm#244). -/

open LeanSVM LeanSVM.Input
open LeanSVM.Verify (Query)
open LeanSVM.Verify.Query

namespace Examples.CertifyBranchShapes

/-! The two sides read the returned value at different offsets. -/

@[inline] def offsets : Query (Fin 1) 0 UInt64 := do
  let k ← word 0 0
  let v ← Query.branch (k == 0) (word 0 8) (word 0 16)
  check (v > 0) 7
  return v

def offsetsEntry (input : Ptr) : SolanaM Unit := do
  let (a0, ix, pid) ← Input.parse1 input
  let v ← offsets.run (Cursor.fixed (fun _ => a0) ix pid)
  log64 v 0 0 0 0

/-! One side can fail: the compiler keeps the test of the tag. -/

@[inline] def mayFail : Query (Fin 1) 0 UInt64 := do
  let k ← word 0 0
  let v ← Query.branch (k == 0) (word 0 8) (do
    let w ← word 0 16
    check (w > 1) 5
    return w)
  check (v > 0) 7
  return v

def mayFailEntry (input : Ptr) : SolanaM Unit := do
  let (a0, ix, pid) ← Input.parse1 input
  let v ← mayFail.run (Cursor.fixed (fun _ => a0) ix pid)
  log64 v 0 0 0 0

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

/-! A `Scalar.ite` returns a pair, and more steps follow. -/

@[inline] def pairIte (a b : UInt64) : Scalar (UInt64 × UInt64) := do
  let p ← Scalar.ite (b == 0) (do return (a, b)) (do return (b, a))
  Scalar.require (p.1 >= 1) 7
  return p

def pairEntry (input : Ptr) : SolanaM Unit := do
  let (_, ix, _) ← Input.parse1 input
  let a ← loadU64 ix.ptr 0
  let b ← loadU64 ix.ptr 8
  let (x, y) ← (pairIte a b).run
  log64 x y 0 0 0

end Examples.CertifyBranchShapes
