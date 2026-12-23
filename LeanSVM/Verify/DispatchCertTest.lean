import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Compiler.Driver
import LeanSVM.Compiler.CertifyDriver
import LeanSVM.Svm.CheckerPosFixtures.DeployedDeadline

/-!
A program routed by `CheckedDispatch.dispatchRows` passes strict certification. Each handler is its own
`dsl_entry`, and the router is `unroll_entry (dispatchRows rows bad input)`. The result is equal to the
`dispatchRows` program and to a hand written chain of `if op == 0 ... else if` (all by `rfl`), so the router costs
what the hand written chain costs. Compute units measured
in LiteSVM, with the clock syscall: 331 to reach row 1 (of 2 rows or of 12), 341 to reach row 11 of 12, so one unit
per row passed over.

Recipe for an author: one `dsl_entry` definition for each handler, `rows` naming those definitions, and
`unroll_entry (dispatchRows rows bad input)` as the entry point. A row that holds `h.entry ..` itself does not
certify.
-/

set_option autoImplicit false

namespace LeanSVM.Verify.DispatchCertTest
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.CheckedDispatch LeanSVM.Verify.DslGenericEntry

def counterSpec : AccountSpec (Fin 1) where
  writable := true
  owner    := .program
  minSize  := 16

def counter (new : UInt64 → Scalar UInt64) : VerifiedHandler (Fin 1) 1 (UInt64 × UInt64) UInt64 where
  target  := 0
  specs   := [(0, counterSpec)]
  read    := do
    let count ← Query.word 0 0
    let deadline ← Query.word 0 8
    return (count, deadline)
  compute := fun v slot => do
    Scalar.require (decide (slot < v.2)) 1
    new v.1
  fields  := fun _ _ result => Writes.put 0 result Writes.nil
  event   := fun _ _ result => ⟨1, result, 0, 0, 0⟩

def increment : VerifiedHandler (Fin 1) 1 (UInt64 × UInt64) UInt64 := counter (Scalar.add · 1)

def reset : VerifiedHandler (Fin 1) 1 (UInt64 × UInt64) UInt64 := counter (fun _ => Scalar.pure 0)

def incrementEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry increment getClockSlot Err.invalidAccountData input

def resetEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry reset getClockSlot Err.invalidAccountData input

def rows2 : OpcodeRows := [(0, incrementEntry), (1, resetEntry)]

def rows12 : OpcodeRows :=
  [(0, incrementEntry), (1, resetEntry), (2, incrementEntry), (3, resetEntry),
   (4, incrementEntry), (5, resetEntry), (6, incrementEntry), (7, resetEntry),
   (8, incrementEntry), (9, resetEntry), (10, incrementEntry), (11, resetEntry)]

def table2 (input : Ptr) : SolanaM Unit :=
  unroll_entry (dispatchRows rows2 Err.invalidInstructionData input)

def table12 (input : Ptr) : SolanaM Unit :=
  unroll_entry (dispatchRows rows12 Err.invalidInstructionData input)

def hand2 (input : Ptr) : SolanaM Unit := do
  let (_, _, ix, _) ← Input.parseIxOnly input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  if op == 0 then incrementEntry input
  else if op == 1 then resetEntry input
  else SolanaM.fail Err.invalidInstructionData

def hand12 (input : Ptr) : SolanaM Unit := do
  let (_, _, ix, _) ← Input.parseIxOnly input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  if op == 0 then incrementEntry input
  else if op == 1 then resetEntry input
  else if op == 2 then incrementEntry input
  else if op == 3 then resetEntry input
  else if op == 4 then incrementEntry input
  else if op == 5 then resetEntry input
  else if op == 6 then incrementEntry input
  else if op == 7 then resetEntry input
  else if op == 8 then incrementEntry input
  else if op == 9 then resetEntry input
  else if op == 10 then incrementEntry input
  else if op == 11 then resetEntry input
  else SolanaM.fail Err.invalidInstructionData

theorem table2_eq : table2 = dispatchRows rows2 Err.invalidInstructionData := rfl

theorem table12_eq : table12 = dispatchRows rows12 Err.invalidInstructionData := rfl

theorem hand2_eq : hand2 = table2 := rfl

theorem hand12_eq : hand12 = table12 := rfl

def inlineRows : OpcodeRows := [(0, increment.entry getClockSlot Err.invalidAccountData)]

def inline1 (input : Ptr) : SolanaM Unit :=
  unroll_entry (dispatchRows inlineRows Err.invalidInstructionData input)

/-- A row that holds `h.entry ..` is refused, and the error says what to do. -/
private def inlineRefusal : String := "give each handler its own dsl_entry definition"

#eval show Lean.Elab.Command.CommandElabM Unit from do
  match LeanSVM.Compiler.compileEntrypointCertifiedStrict (← Lean.getEnv) ``inline1 with
  | .ok _ => throwError "inline1 certifies: make this a positive test and drop the advice"
  | .error err =>
    unless ((toString (repr err)).splitOn inlineRefusal).length > 1 do
      throwError "unexpected refusal of inline1: {repr err}"

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let env ← Lean.getEnv
  for nm in [``table2, ``hand2, ``table12, ``hand12,
      ``LeanSVM.Svm.CheckerPosFixtures.DeployedDeadline.entry] do
    match LeanSVM.Compiler.compileEntrypointCertifiedStrict env nm with
    | .ok res =>
      if !res.lowerValid || res.heapBytes != 0 then
        throwError "{nm}: valid={res.lowerValid} heap={res.heapBytes}"
      Lean.logInfo m!"[CERTIFIED STRICT] {nm}: insns={res.insnCount} stack={res.stackBytes}B"
    | .error err => throwError "compileEntrypointCertifiedStrict failed for {nm}: {err}"

end LeanSVM.Verify.DispatchCertTest
