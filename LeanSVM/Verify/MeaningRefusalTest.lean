import LeanSVM
import LeanSVM.Compiler.CertifyDriver

/-!
Syscalls that can be refused, as `Compiler.Meaning` reads it back (lean-svm#173).
-/

set_option autoImplicit false

namespace LeanSVM.Verify.MeaningRefusalTest

open LeanSVM

/-- Returns as much of the input as its first word says: refused above 1024. -/
def tailEntry (input : Ptr) : SolanaM Unit := do
  let len ← loadU64 input
  setReturnData input len

/-- The same code, as the program's own failure. -/
def failEntry (input : Ptr) : SolanaM Unit := do
  let len ← loadU64 input
  SolanaM.require (len ≤ 1024) Err.invalidInstructionData

/-- Goes on after the error, which the machine does not. -/
def catchEntry (input : Ptr) : SolanaM Unit := do
  let len ← loadU64 input
  fun s => match setReturnData input len s with
    | .ok _ s' => .ok () s'
    | .err _ s' => .ok () s'

/-- The Rent sysvar, into a word of the stack: accepted. -/
def rentEntry (input : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 24
  let rc ← getRent buf
  SolanaM.require (rc == 0) rc
  let rate ← loadU64 buf 0
  storeU64 input 0 rate

/-- The Rent sysvar, into the account data: refused, since the pointer is not one of the stack. -/
def rentRefusedEntry (input : Ptr) : SolanaM Unit := do
  let rc ← getRent input
  SolanaM.require (rc == 0) rc

/-! The two ways a run ends with the same error. -/

open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.Meaning

/-- The program's own failure is a `ret` like any other. -/
example (m : LeanSVM.Compiler.LowerSource.MonoProgram) (ro : MonoRodata) (call : Calls) (mc : MonoMach) :
    denoteR m ro call (.letBind 3 (.ctor 1 [.var 1, .var 2]) (.ret 3))
        [(1, .scalar Err.invalidInstructionData), (2, .erased)] [] mc
      = some (.done (.ctor 1 [.scalar Err.invalidInstructionData, .erased]) mc) := rfl

/-- The syscall's failure ends the run where it stands: what follows it is not read. -/
example (m : LeanSVM.Compiler.LowerSource.MonoProgram) (ro : MonoRodata) (call : Calls) (mc : MonoMach)
    (rest : LeanSVM.Compiler.LowerSource.MonoCode) :
    denoteR m ro call (.letBind 3 (.externCall "sol_set_return_data" [.var 1, .var 2]) rest)
        [(1, .scalar 0), (2, .scalar 2000)] [] mc
      = some (.refused Err.invalidInstructionData mc) := rfl

/-- So does the Rent sysvar's, for a pointer into the account data. -/
example (m : LeanSVM.Compiler.LowerSource.MonoProgram) (ro : MonoRodata) (call : Calls) (mc : MonoMach)
    (rest : LeanSVM.Compiler.LowerSource.MonoCode) :
    denoteR m ro call (.letBind 3 (.externCall "sol_get_rent_sysvar" [.var 1]) rest)
        [(1, .scalar ACC_MEM_LO)] [] mc
      = some (.refused Err.invalidArgument mc) := rfl

end LeanSVM.Verify.MeaningRefusalTest
