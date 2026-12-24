/-
# Unrolling does not depend on the author's recursion limit

The unrolling elaborators recurse once per bound value and set their own limit. Here the file's limit
is far below what the handler needs.
-/
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.HandlerForm

set_option autoImplicit false

namespace LeanSVM.Verify.DslUnrollDepthTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslMultiWrite

@[inline] def w (i : UInt64) : Query (Fin 1) 0 UInt64 := Query.word 0 (8 * i)

@[inline] def handler (_ : UInt64) : Handler 1 (Fin 1) 0 UInt64 UInt64 where
  targets := id
  specs := [(0, { writable := true, owner := .program, minSize := 64 })]
  distinct := []
  read := do
    let a ← w 0
    let b ← w 1
    let c ← w 2
    let d ← w 3
    let e ← w 4
    let f ← w 5
    let g ← w 6
    let h ← w 7
    Query.pure (a + b + c + d + e + f + g + h)
  compute := fun sum _ => Scalar.pure sum
  fields := fun _ _ _ sum => LeanSVM.Writes.put 0 sum .nil
  event := fun _ _ _ => ⟨0, 0, 0, 0, 0⟩

set_option maxRecDepth 100 in
def entry (input : Ptr) : SolanaM Unit :=
  unroll_entry [handler, w] (Handler.entry handler (pure 0) Err.invalidAccountData input)

end LeanSVM.Verify.DslUnrollDepthTest
