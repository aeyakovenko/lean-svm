import LeanSVM.Verify.DslPassedTest

/-! `BoundCpiSpecExt.call` computes the sizes that a program had to state before, and the result certifies. -/
set_option autoImplicit false

namespace LeanSVM.Verify.DslCallSizesTest
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslPdaExt
open LeanSVM.Verify.DslPassedTest

/-- `DslPassedTest.forward` without its sizes. -/
def forward : BoundCpiSpecExt (Fin 4) UInt64 Unit :=
  .call (.account 3) 3 (fun amount _ _ => .u8 7 (.u64 amount .nil))
    (fun _ _ _ => .cons 1 false true (.cons 3 false false .nil)) (passed := some 16)

example : (forward.reserve, forward.ixReserve) = (40 + 72 * (2 + 16), 16) := rfl

theorem forward_sized : Handler.WellSized forward := Handler.call_sized

/-- No accounts passed on, a signer, a value that is taken apart, and data of 24 bytes exactly. -/
def signed : BoundCpiSpecExt (Fin 4) (UInt64 × UInt64) Unit :=
  .call (.account 3) 3 (fun (x, y) slot _ => .u64 x (.u64 y (.u64 slot .nil)))
    (fun _ _ _ => .cons 1 true true .nil)
    (signer := fun _ _ _ => some { tag := 7, seed1 := some (.account 0), bump := 255 })

example : (signed.reserve, signed.ixReserve) = (112, 24) := rfl

theorem signed_sized : Handler.WellSized signed := Handler.call_sized

def entry (input : Ptr) : SolanaM Unit :=
  unroll_entry (Handler.signedClosesEntry authority.gate record 0 2 forward (input := input))

#eval show Lean.Elab.Command.CommandElabM Unit from do
  match LeanSVM.Compiler.compileEntrypointCertifiedStrict (← Lean.getEnv) ``entry,
      LeanSVM.Compiler.compileEntrypointCertifiedStrict (← Lean.getEnv) ``DslPassedTest.entry with
  | .ok res, .ok stated =>
    if !res.lowerValid || res.heapBytes != 0 then throwError "{res.lowerValid} {res.heapBytes}"
    -- `DslPassedTest` states 1376 bytes, which the call does not need
    if res.insnCount != stated.insnCount then throwError "{res.insnCount} {stated.insnCount}"
  | .error err, _ | _, .error err => throwError "does not certify: {err}"

/-- No data: the buffer is still 8 bytes, since the certifier refuses a call with a buffer of 0. -/
def noData : BoundCpiSpecExt (Fin 4) UInt64 Unit :=
  .call (.account 3) 3 (fun _ _ _ => .nil)
    (fun _ _ _ => .cons 1 false true (.cons 3 false false .nil)) (passed := some 16)

example : noData.ixReserve = 8 := rfl

theorem noData_sized : Handler.WellSized noData := Handler.call_sized

def noDataEntry (input : Ptr) : SolanaM Unit :=
  unroll_entry (Handler.signedClosesEntry authority.gate record 0 2 noData (input := input))

#eval show Lean.Elab.Command.CommandElabM Unit from do
  match LeanSVM.Compiler.compileEntrypointCertifiedStrict (← Lean.getEnv) ``noDataEntry with
  | .ok res => if !res.lowerValid || res.heapBytes != 0 then throwError "{res.lowerValid} {res.heapBytes}"
  | .error err => throwError "does not certify: {err}"

/-! The length depends on the amount: it is refused, and the message says what to do. -/
/--
error: could not synthesize default value for parameter 'sizes' using tactics
---
error: call_sizes: the length of the data is not the same number for every value, so the stack sizes cannot be computed. Use `BoundCpiSpecExt.unsigned` or `.signed` and state them.
-/
#guard_msgs in
example : BoundCpiSpecExt (Fin 4) UInt64 Unit :=
  .call (.account 3) 3 (fun amount _ _ => if amount == 0 then .nil else .u64 amount .nil) (fun _ _ _ => .nil)

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslCallSizesTest."

end LeanSVM.Verify.DslCallSizesTest
