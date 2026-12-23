import LeanSVM.Verify.QueryTrailingDecode
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Compiler.CertifyDriver
import LeanSVM.Compiler.DataLenBoundsCertify

/-!
# The account walk under the read-bounds check (`aeyakovenko/lean-svm#136`)

A handler with more than three accounts skips the later ones in a loop. The check follows the account
cursor through the straight steps and the loop only when the walk step is inlined, which the compiler
always does. Compile-time tests: the walks pass, and a wrong read is still refused.
-/
set_option autoImplicit false

namespace Examples.WalkReadBounds

open LeanSVM LeanSVM.Verify LeanSVM.Verify.DslGenericEntry LeanSVM.Verify.VerifiedHandler LeanSVM.Compiler

def walk4 (input : Ptr) : SolanaM Unit :=
  unroll_entry (withPrefixFlat 4 input Err.invalidAccountData fun _ => pure ())

def walk5 (input : Ptr) : SolanaM Unit :=
  unroll_entry (withPrefixFlat 5 input Err.invalidAccountData fun _ => pure ())

def walk8 (input : Ptr) : SolanaM Unit :=
  unroll_entry (withPrefixFlat 8 input Err.invalidAccountData fun _ => pure ())

/-- Four accounts and instruction data, read behind a length check. -/
def walkIx (input : Ptr) : SolanaM Unit := do
  let (a0, _, _, a3, ix, _) ← Input.parse4 input
  SolanaM.require (ix.len ≥ 8) Err.invalidInstructionData
  let v ← loadU64 ix.ptr 0
  SolanaM.require ((← AccountView.dataLen a0) ≥ 8) Err.invalidAccountData
  storeU64 (AccountView.dataPtr a0) 0 (v + (← rawLoadU8 a3).toUInt64)

/-- `walkIx` whose instruction-data check is one byte short. -/
def walkIxShort (input : Ptr) : SolanaM Unit := do
  let (a0, _, _, a3, ix, _) ← Input.parse4 input
  SolanaM.require (ix.len ≥ 7) Err.invalidInstructionData
  let v ← loadU64 ix.ptr 0
  SolanaM.require ((← AccountView.dataLen a0) ≥ 8) Err.invalidAccountData
  storeU64 (AccountView.dataPtr a0) 0 (v + (← rawLoadU8 a3).toUInt64)

/-- The fourth account may repeat the third. -/
def walkDup (input : Ptr) : SolanaM Unit := do
  let (a0, _, a2, a3, _, _) ← Input.parse4 input
  let b ← AccountView.resolveDup a3 2 a2
  SolanaM.require ((← AccountView.dataLen b) ≥ 8) Err.invalidAccountData
  let v ← loadU64 (AccountView.dataPtr b) 0
  SolanaM.require ((← AccountView.dataLen a0) ≥ 8) Err.invalidAccountData
  storeU64 (AccountView.dataPtr a0) 0 v

/-- Four accounts, then however many more were passed. -/
def walkTrailing (input : Ptr) : SolanaM Unit := do
  unroll_entry_flat []
    (Query.withPrefixTrailing 4 input 1 fun _ => pure ())

/-- The compiled walk with its LAST length load, the one inside the loop, moved from offset 80 to `disp`. -/
def moveLoopRead (disp : Int16) (prog : Program) : Program :=
  let isLen : Stmt → Bool
    | .load .b8 _ _ 80 => true
    | _ => false
  let last := (prog.entry.blocks.toList.filter (·.stmts.toList.any isLen)).getLast?.map (·.id)
  let move : Stmt → Stmt
    | .load .b8 d b 80 => .load .b8 d b disp
    | s => s
  let inBlock (b : Block) : Block :=
    if last = some b.id then { b with stmts := b.stmts.map move } else b
  let entry : Func := { prog.entry with blocks := prog.entry.blocks.map inBlock }
  { prog with entry := entry }

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for (name, expected) in [(``walk4, true), (``walk5, true), (``walk8, true), (``walkIx, true),
      (``walkIxShort, false), (``walkDup, true), (``walkTrailing, true)] do
    match compileEntrypointCertifiedStrict env name with
    | .error err => throwError "{name} does not compile: {err}"
    | .ok res =>
      let passed := (DataLenBounds.certifyReadBounds res.optProg).isSome
      if passed != expected then throwError "{name}: read-bounds passed = {passed}, expected {expected}"
  -- a wrong address inside the loop is refused
  match compileEntrypointCertifiedStrict env ``walk8 with
  | .error err => throwError "walk8 does not compile: {err}"
  | .ok res =>
    if !(DataLenBounds.certifyReadBounds (moveLoopRead 80 res.optProg)).isSome then
      throwError "walk8 rewritten to itself does not pass"
    if (DataLenBounds.certifyReadBounds (moveLoopRead 4000 res.optProg)).isSome then
      throwError "walk8 reading offset 4000 in the loop passes"

end Examples.WalkReadBounds
