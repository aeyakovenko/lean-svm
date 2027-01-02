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

/-! The memory calls: a fill at address 0, a copy whose ends overlap, a result that is not aligned (lean-svm#329). -/

example (m : LeanSVM.Compiler.LowerSource.MonoProgram) (ro : MonoRodata) (call : Calls) (mc : MonoMach)
    (rest : LeanSVM.Compiler.LowerSource.MonoCode) :
    denoteR m ro call (.letBind 4 (.externCall "sol_memset_" [.var 1, .var 2, .var 3]) rest)
        [(1, .scalar 0), (2, .scalar 7), (3, .scalar 8)] [] mc
      = some (.refused Err.invalidInstructionData mc) := rfl

example (m : LeanSVM.Compiler.LowerSource.MonoProgram) (ro : MonoRodata) (call : Calls) (mc : MonoMach)
    (rest : LeanSVM.Compiler.LowerSource.MonoCode) :
    denoteR m ro call (.letBind 4 (.externCall "sol_memcpy_" [.var 1, .var 2, .var 3]) rest)
        [(1, .scalar (ACC_MEM_LO + 8)), (2, .scalar ACC_MEM_LO), (3, .scalar 16)] [] mc
      = some (.refused Err.invalidInstructionData mc) := rfl

example (m : LeanSVM.Compiler.LowerSource.MonoProgram) (ro : MonoRodata) (call : Calls) (mc : MonoMach)
    (rest : LeanSVM.Compiler.LowerSource.MonoCode) :
    denoteR m ro call (.letBind 5 (.externCall "sol_memcmp_" [.var 1, .var 2, .var 3, .var 4]) rest)
        [(1, .scalar ACC_MEM_LO), (2, .scalar ACC_MEM_LO), (3, .scalar 16), (4, .scalar (ACC_MEM_LO + 1))] [] mc
      = some (.refused Err.invalidArgument mc) := rfl

/-! The host check of a program without `alloc` takes no function with locals in its frame: the spill check lets a
memory call through there, and its pointers are not known to be apart from the saved registers. -/

open LeanSVM.Compiler LeanSVM.Compiler.SpillReachability in
example : HostSafeCert.checkHostSafeMem syscallInitProg = false ∧
    HostSafeCert.checkHostSafeMem { syscallInitProg with
      helpers := #[siblingSpillB, { syscallInitHelperA with stackAllocBytes := 0 }] } = true := by decide +kernel

/-! Calls nested 33 deep, one more than the certifier supports. -/

@[noinline] def deep0 (input : Ptr) : SolanaM Unit := storeU64 input 0 0
@[noinline] def deep1 (input : Ptr) : SolanaM Unit := do
  deep0 input
  storeU64 input 0 1
@[noinline] def deep2 (input : Ptr) : SolanaM Unit := do
  deep1 input
  storeU64 input 0 2
@[noinline] def deep3 (input : Ptr) : SolanaM Unit := do
  deep2 input
  storeU64 input 0 3
@[noinline] def deep4 (input : Ptr) : SolanaM Unit := do
  deep3 input
  storeU64 input 0 4
@[noinline] def deep5 (input : Ptr) : SolanaM Unit := do
  deep4 input
  storeU64 input 0 5
@[noinline] def deep6 (input : Ptr) : SolanaM Unit := do
  deep5 input
  storeU64 input 0 6
@[noinline] def deep7 (input : Ptr) : SolanaM Unit := do
  deep6 input
  storeU64 input 0 7
@[noinline] def deep8 (input : Ptr) : SolanaM Unit := do
  deep7 input
  storeU64 input 0 8
@[noinline] def deep9 (input : Ptr) : SolanaM Unit := do
  deep8 input
  storeU64 input 0 9
@[noinline] def deep10 (input : Ptr) : SolanaM Unit := do
  deep9 input
  storeU64 input 0 10
@[noinline] def deep11 (input : Ptr) : SolanaM Unit := do
  deep10 input
  storeU64 input 0 11
@[noinline] def deep12 (input : Ptr) : SolanaM Unit := do
  deep11 input
  storeU64 input 0 12
@[noinline] def deep13 (input : Ptr) : SolanaM Unit := do
  deep12 input
  storeU64 input 0 13
@[noinline] def deep14 (input : Ptr) : SolanaM Unit := do
  deep13 input
  storeU64 input 0 14
@[noinline] def deep15 (input : Ptr) : SolanaM Unit := do
  deep14 input
  storeU64 input 0 15
@[noinline] def deep16 (input : Ptr) : SolanaM Unit := do
  deep15 input
  storeU64 input 0 16
@[noinline] def deep17 (input : Ptr) : SolanaM Unit := do
  deep16 input
  storeU64 input 0 17
@[noinline] def deep18 (input : Ptr) : SolanaM Unit := do
  deep17 input
  storeU64 input 0 18
@[noinline] def deep19 (input : Ptr) : SolanaM Unit := do
  deep18 input
  storeU64 input 0 19
@[noinline] def deep20 (input : Ptr) : SolanaM Unit := do
  deep19 input
  storeU64 input 0 20
@[noinline] def deep21 (input : Ptr) : SolanaM Unit := do
  deep20 input
  storeU64 input 0 21
@[noinline] def deep22 (input : Ptr) : SolanaM Unit := do
  deep21 input
  storeU64 input 0 22
@[noinline] def deep23 (input : Ptr) : SolanaM Unit := do
  deep22 input
  storeU64 input 0 23
@[noinline] def deep24 (input : Ptr) : SolanaM Unit := do
  deep23 input
  storeU64 input 0 24
@[noinline] def deep25 (input : Ptr) : SolanaM Unit := do
  deep24 input
  storeU64 input 0 25
@[noinline] def deep26 (input : Ptr) : SolanaM Unit := do
  deep25 input
  storeU64 input 0 26
@[noinline] def deep27 (input : Ptr) : SolanaM Unit := do
  deep26 input
  storeU64 input 0 27
@[noinline] def deep28 (input : Ptr) : SolanaM Unit := do
  deep27 input
  storeU64 input 0 28
@[noinline] def deep29 (input : Ptr) : SolanaM Unit := do
  deep28 input
  storeU64 input 0 29
@[noinline] def deep30 (input : Ptr) : SolanaM Unit := do
  deep29 input
  storeU64 input 0 30
@[noinline] def deep31 (input : Ptr) : SolanaM Unit := do
  deep30 input
  storeU64 input 0 31
@[noinline] def deep32 (input : Ptr) : SolanaM Unit := do
  deep31 input
  storeU64 input 0 32
def deepEntry (input : Ptr) : SolanaM Unit := deep32 input

end LeanSVM.Verify.MeaningRefusalTest
