import LeanSVM.Compiler.CertifyDriver
import LeanSVM.Verify.DslEvent
import LeanSVM.Verify.QueryTrailingDecode

/-!
`Query.withTrailing` compiles and certifies (lean-svm#188): a table account names a market key, the market is
one of the trailing accounts.
-/

open LeanSVM LeanSVM.Input
open LeanSVM.Verify (Query)
open LeanSVM.Verify.Query
open LeanSVM.Verify.DslEvent (slot2)
open LeanSVM.Verify.VerifiedHandler (AccountSpec)

namespace LeanSVM.Verify.QueryTrailingTest

/-- The market named at `table[0]` belongs to the program and has 16 bytes. -/
def marketSpec : AccountSpec (Option (Fin 2)) := { owner := .program, minSize := 16, errOwner := 9, errSize := 10 }

/-- Its price is at least the number at `table[64]`. -/
@[inline] def priceQ : Query (Fin 2) 0 UInt64 :=
  findTrailing (.field 0 0) 7 8 marketSpec (do
    let price ← word none 8
    let floor ← word (some 0) 64
    check (price >= floor) 11
    return price)

/-- A second market, named at `table[32]`: its walk starts from the first trailing account again. -/
@[inline] def twoQ : Query (Fin 2) 0 (UInt64 × UInt64) := do
  let a ← priceQ
  let b ← withTrailing (.field 0 32) 7 8 (word none 8)
  return (a, b)

def trailingEntry (input : Ptr) : SolanaM Unit := do
  unroll_entry_flat [priceQ, twoQ, withPrefixTrailing, findTrailing, withTrailing, Cursor.extend,
    AccountSpec.check, marketSpec]
    (withPrefixTrailing 2 input 1 fun cur => do
      let (a, b) ← twoQ.run cur
      log64 a b 0 0 0)

#eval show Lean.Elab.Command.CommandElabM Unit from do
  match LeanSVM.Compiler.compileEntrypointCertifiedStrict (← Lean.getEnv) ``trailingEntry with
  | .ok res =>
    if !res.lowerValid || res.heapBytes != 0 then throwError "trailingEntry: {res.lowerValid} {res.heapBytes}"
    IO.println s!"[STRICT-CERT OK] trailingEntry: insns={res.insnCount}"
  | .error err => throwError "trailingEntry does not certify: {err}"

/-! What the lookup returns: the account with the key, `7` if there is none, `8` at a repeated account. -/

private def kA : Pubkey := ⟨1, 0, 0, 0⟩
private def kB : Pubkey := ⟨2, 0, 0, 0⟩
private def kC : Pubkey := ⟨3, 0, 0, 0⟩

/-- Two declared accounts, then `kC`, then `kA` again. -/
private def metas : List TxAccMeta := [⟨kA, false⟩, ⟨kB, false⟩, ⟨kC, true⟩, ⟨kA, false⟩]

private def found (k : Pubkey) (ms : List TxAccMeta) : Except UInt64 (Pubkey × Bool) :=
  (findEval k 7 8 (trailingEntries { accts := fun _ => none } ms [] 2)).map fun e => (e.key, e.writable)

theorem found_hit : found kC metas = .ok (kC, true) := rfl
theorem found_missing : found kB (metas.take 3) = .error 7 := rfl
theorem found_repeated : found kB metas = .error 8 := rfl
theorem found_declared_again : found kA metas = .error 8 := rfl

end LeanSVM.Verify.QueryTrailingTest
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.QueryTrailingTest."
