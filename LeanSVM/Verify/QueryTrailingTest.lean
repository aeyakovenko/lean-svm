import LeanSVM.Compiler.CertifyDriver
import LeanSVM.Verify.DslEvent
import LeanSVM.Verify.QueryTrailing

/-!
`Query.withTrailing` compiles and certifies (lean-svm#188): a table account names a market key, the market is
one of the trailing accounts.
-/

open LeanSVM LeanSVM.Input
open LeanSVM.Verify (Query)
open LeanSVM.Verify.Query
open LeanSVM.Verify.DslEvent (slot2)

namespace LeanSVM.Verify.QueryTrailingTest

/-- The market named at `table[0]` belongs to the program and its price is at least `table[32]`. Two
lookups, so the second walk starts from the first trailing account again. -/
@[inline] def priceQ : Query (Fin 2) 0 UInt64 :=
  withTrailing (.field 0 0) 7 8 (do
    check (← same (.owner none) .program) 9
    check ((← size none) >= 16) 10
    let price ← word none 8
    let floor ← word (some 0) 64
    check (price >= floor) 11
    return price)

@[inline] def twoQ : Query (Fin 2) 0 (UInt64 × UInt64) := do
  let a ← priceQ
  let b ← withTrailing (.field 0 32) 7 8 (word none 8)
  return (a, b)

def trailingEntry (input : Ptr) : SolanaM Unit := do
  unroll_entry_flat [priceQ, twoQ, withPrefixTrailing, withTrailing, Cursor.extend]
    (withPrefixTrailing 2 input 1 fun cur => do
      let (a, b) ← twoQ.run cur
      log64 a b 0 0 0)

#eval show Lean.Elab.Command.CommandElabM Unit from do
  match LeanSVM.Compiler.compileEntrypointCertifiedStrict (← Lean.getEnv) ``trailingEntry with
  | .ok res =>
    if !res.lowerValid || res.heapBytes != 0 then throwError "trailingEntry: {res.lowerValid} {res.heapBytes}"
    IO.println s!"[STRICT-CERT OK] trailingEntry: insns={res.insnCount}"
  | .error err => throwError "trailingEntry does not certify: {err}"

end LeanSVM.Verify.QueryTrailingTest
