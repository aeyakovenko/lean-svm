/-
  Examples.MemoryCallsReadBounds
  Positive and negative read-bounds tests for `sol_memcpy_`, `sol_memset_` and `sol_memcmp_`
  (`aeyakovenko/lean-svm#332`), on IR and on programs compiled from source.
-/
import Examples.CertifySyscalls
import LeanSVM.Compiler.CertifyDriver
import LeanSVM.Compiler.LowerTraceToExpr
import LeanSVM.Svm.ChainExt

set_option autoImplicit false

namespace Examples.MemoryCallsReadBounds

open LeanSVM LeanSVM.SBPF LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.DataLenBounds LeanSVM.Svm

/-- One account with at least `guard` bytes of data.
    - v1: data length; v2: data; v3: data + 24; v4: account header; v25: `data_len` field
    - v5, v6: two 16-byte buffers; v7: end of v5 minus 4
    - v8: frame address; v9: `.rodata`; v10: unknown pointer read from memory; v24: `stackCell`
    - lengths: v15 = 0, v16 = 4, v17 = 8, v18 = 16, v19 = 17, v20 = 32, v21 = 33,
      v22 = 2048, v23 = 2^64 - 1 -/
def accountProg (body : List Stmt) (guard : Int32 := 32) : Program where
  entry := {
    name := "memory_calls"
    params := #[0]
    blocks := #[
      { id := 0, stmts := #[.load .b8 1 0 88], term := .brCmpImm .ult 1 guard 1 #[] 2 #[] },
      { id := 1, stmts := #[.constImm 30 1], term := .ret 30 },
      { id := 2,
        stmts := (([
          .binImm .add64 2 0 96,
          .binImm .add64 3 0 120,
          .binImm .add64 4 0 8,
          .alloc 5 16,
          .alloc 6 16,
          .binImm .add64 7 5 12,
          .binImm .add64 27 5 13,
          .stackAddr 8 (-128),
          .constRodata 9 0,
          .load .b8 10 5 0,
          .constImm 15 0,
          .constImm 16 4,
          .constImm 17 8,
          .constImm 18 16,
          .constImm 19 17,
          .constImm 20 32,
          .constImm 21 33,
          .constImm 22 2048,
          .constImm 23 18446744073709551615,
          .constImm 24 0x20003FFF8,
          .binImm .sub64 25 2 8
        ] : List Stmt) ++ body ++ [Stmt.constImm 30 0]).toArray
        term := .ret 30 }
    ]
  }
  rodata := ByteArray.empty

/-- No accounts: v2 is the instruction data (at least `guard` bytes), v6 is 8 bytes into it,
    v4 the program id and v5 a 32-byte buffer. -/
def instructionProg (body : List Stmt) (guard : Int32 := 16) : Program where
  entry := {
    name := "memory_calls_instruction"
    params := #[0]
    blocks := #[
      { id := 0, stmts := #[.load .b8 1 0 0], term := .brCmpImm .eq 1 0 2 #[] 1 #[] },
      { id := 1, stmts := #[.constImm 30 1], term := .ret 30 },
      { id := 2, stmts := #[.binImm .add64 12 0 8, .load .b8 11 12 0],
        term := .brCmpImm .ult 11 guard 1 #[] 3 #[] },
      { id := 3,
        stmts := (([
          .binImm .add64 2 12 8,
          .binOp .add64 4 2 11,
          .alloc 5 32,
          .binImm .add64 6 2 8,
          .constImm 15 0,
          .constImm 16 4,
          .constImm 17 8,
          .constImm 18 16,
          .constImm 19 17,
          .constImm 20 32,
          .constImm 21 33
        ] : List Stmt) ++ body ++ [Stmt.constImm 30 0]).toArray
        term := .ret 30 }
    ]
  }
  rodata := ByteArray.empty

def accepted (p : Program) : Bool := (certifyReadBounds p).isSome

def copy (dst src len : VReg) : Stmt := .syscall none "sol_memcpy_" #[dst, src, len]
def fill (dst len : VReg) : Stmt := .syscall none "sol_memset_" #[dst, 15, len]
def compare (a b len res : VReg) : Stmt := .syscall none "sol_memcmp_" #[a, b, len, res]

/-- Copies, fills and comparisons that end exactly at the end of their spans, and others inside them. -/
theorem memory_calls_certified :
    [accountProg [copy 5 2 18],
     accountProg [copy 2 5 18],
     accountProg [copy 3 6 17],
     accountProg [copy 5 9 18],
     accountProg [copy 8 5 18],
     accountProg [copy 5 8 18],
     accountProg [fill 5 18],
     accountProg [fill 2 20],
     accountProg [fill 3 17],
     accountProg [fill 8 22],
     accountProg [fill 2 22] 2048,
     accountProg [compare 2 9 18 5],
     accountProg [compare 5 6 18 3],
     accountProg [compare 2 2 20 8],
     accountProg [compare 9 5 18 7],
     accountProg [.syscall (some 26) "sol_memset_" #[5, 15, 18], copy 6 5 18],
     accountProg [fill 2 1],
     accountProg [compare 2 2 1 5],
     accountProg [copy 5 6 15]
    ].all accepted = true := by
  decide +kernel

/-- Instruction data and the program id can be read, also as a whole. -/
theorem instruction_reads_certified :
    [instructionProg [copy 5 2 18],
     instructionProg [copy 5 6 17],
     instructionProg [copy 5 4 20],
     instructionProg [compare 2 5 18 5],
     instructionProg [compare 4 4 20 5],
     instructionProg [compare 2 2 11 5]
    ].all accepted = true := by
  decide +kernel

/-- One byte past the end, unguarded accounts, and lengths that wrap. -/
theorem memory_calls_out_of_bounds_rejected :
    [accountProg [copy 5 2 19],
     accountProg [copy 2 5 19],
     accountProg [copy 3 6 18],
     accountProg [copy 5 3 17] 31,
     accountProg [copy 2 5 18] 15,
     accountProg [copy 5 2 18] 15,
     accountProg [fill 5 19],
     accountProg [fill 2 21],
     accountProg [fill 7 17],
     accountProg [fill 8 23],
     accountProg [compare 2 9 21 5],
     accountProg [compare 9 2 21 5],
     accountProg [compare 9 2 18 27]
    ].all (fun p => !accepted p) = true := by
  decide +kernel

/-- The second side of a comparison, the result pointer, unknown pointers and unknown lengths. -/
theorem compare_and_unknown_rejected :
    [accountProg [compare 5 2 19 6],
     accountProg [compare 2 5 19 6],
     accountProg [compare 6 5 18 27],
     accountProg [compare 10 5 18 6],
     accountProg [compare 5 10 18 6],
     accountProg [compare 5 6 18 10],
     accountProg [copy 10 5 18],
     accountProg [copy 5 10 18],
     accountProg [copy 5 6 10],
     accountProg [fill 5 10],
     accountProg [.store .b8 5 0 6, .load .b8 26 5 0, fill 26 16],
     accountProg [fill 2 1, copy 5 2 1]
    ].all (fun p => !accepted p) = true := by
  decide +kernel

/-- Writes never reach read-only data, account headers, the `data_len` field or the buffer count. -/
theorem protected_writes_rejected :
    [accountProg [fill 9 16],
     accountProg [copy 9 5 16],
     accountProg [compare 5 6 16 9],
     accountProg [fill 24 16],
     accountProg [copy 24 5 16],
     accountProg [compare 5 6 16 24],
     accountProg [fill 25 17],
     accountProg [copy 25 5 17],
     accountProg [fill 4 17],
     accountProg [copy 5 25 17],
     accountProg [copy 5 4 17],
     instructionProg [fill 2 16],
     instructionProg [copy 2 5 16],
     instructionProg [compare 5 6 16 2],
     instructionProg [fill 4 16],
     instructionProg [copy 4 5 16],
     instructionProg [compare 5 6 16 4]
    ].all (fun p => !accepted p) = true := by
  decide +kernel

/-- Instruction data and the program id are read only within their lengths. -/
theorem instruction_reads_rejected :
    [instructionProg [copy 5 2 18] 15,
     instructionProg [copy 5 6 18],
     instructionProg [copy 5 4 21],
     instructionProg [compare 5 2 19 5],
     instructionProg [copy 5 2 11]
    ].all (fun p => !accepted p) = true := by
  decide +kernel

/-- After a CPI the account length must be read and guarded again. Stack buffers stay usable and bounded. -/
theorem memory_calls_after_cpi :
    let cpi : Stmt := .syscall none "sol_invoke_signed_c" #[0, 8, 15, 0, 0]
    accepted (accountProg [cpi, fill 5 18]) = true ∧
    accepted (accountProg [cpi, fill 2 18]) = false ∧
    accepted (accountProg [cpi, copy 5 2 18]) = false ∧
    accepted (accountProg [cpi, fill 2 1]) = false ∧
    accepted (accountProg [cpi, .alloc 26 8, fill 26 17]) = true ∧
    accepted (accountProg [cpi, .alloc 26 8, fill 26 18]) = false := by
  decide +kernel

/-- Calls with the wrong number of arguments, and host calls not covered yet, stay refused. -/
theorem malformed_and_other_calls_rejected :
    [accountProg [.syscall none "sol_memcpy_" #[]],
     accountProg [.syscall none "sol_memcpy_" #[5, 6]],
     accountProg [.syscall none "sol_memcpy_" #[5, 6, 18, 5]],
     accountProg [.syscall none "sol_memset_" #[5, 15]],
     accountProg [.syscall none "sol_memcmp_" #[5, 6, 18]],
     accountProg [.syscall none "sol_memcmp_" #[5, 6, 18, 25]],
     accountProg [.syscall none "sol_sha256" #[5, 16, 6]]
    ].all (fun p => !accepted p) = true := by
  decide +kernel

/-- Copy instruction data into account data, compare it with the program id, then copy a cleared buffer. -/
def copyAndCompare (input : Ptr) : SolanaM Unit := do
  let (acc, ix, pid) ← Input.parse1 input
  SolanaM.require ((← AccountView.dataLen acc) ≥ 64) Err.invalidAccountData
  SolanaM.require (ix.len ≥ 16) Err.invalidInstructionData
  memcpy (AccountView.dataPtr acc) ix.ptr 16
  let res ← stackAlloc 8
  sysMemcmp (AccountView.dataPtr acc) pid 32 res
  let buf ← stackAlloc 32
  memset buf 0 32
  memcpy (AccountView.dataPtr acc + 32) buf 32

/-- The same program with an account one byte short. -/
def copyAndCompareShort (input : Ptr) : SolanaM Unit := do
  let (acc, ix, pid) ← Input.parse1 input
  SolanaM.require ((← AccountView.dataLen acc) ≥ 63) Err.invalidAccountData
  SolanaM.require (ix.len ≥ 16) Err.invalidInstructionData
  memcpy (AccountView.dataPtr acc) ix.ptr 16
  let res ← stackAlloc 8
  sysMemcmp (AccountView.dataPtr acc) pid 32 res
  let buf ← stackAlloc 32
  memset buf 0 32
  memcpy (AccountView.dataPtr acc + 32) buf 32

/-- Copy 32 bytes between two guarded accounts. -/
def copyTwoAccounts (input : Ptr) : SolanaM Unit := do
  let (a0, a1, _, _) ← Input.parse2 input
  SolanaM.require ((← AccountView.dataLen a0) ≥ 32) Err.invalidAccountData
  SolanaM.require ((← AccountView.dataLen a1) ≥ 32) Err.invalidAccountData
  memcpy (AccountView.dataPtr a1) (AccountView.dataPtr a0) 32

@[noinline] def copyHelper (dst src : Ptr) : SolanaM Unit := memcpy dst src 16

/-- A helper copies into a buffer that the caller passes in. -/
def helperCopy (input : Ptr) : SolanaM Unit := do
  let (acc, _, _) ← Input.parse1 input
  SolanaM.require ((← AccountView.dataLen acc) ≥ 16) Err.invalidAccountData
  let buf ← stackAlloc 16
  copyHelper buf (AccountView.dataPtr acc)
  memcpy (AccountView.dataPtr acc) buf 16

/-- The helper copies 16 bytes from an account guarded only to 15 bytes. -/
def helperCopyShort (input : Ptr) : SolanaM Unit := do
  let (acc, _, _) ← Input.parse1 input
  SolanaM.require ((← AccountView.dataLen acc) ≥ 15) Err.invalidAccountData
  let buf ← stackAlloc 16
  copyHelper buf (AccountView.dataPtr acc)
  memcpy (AccountView.dataPtr acc) buf 15

open Lean Elab Command in
run_cmd do
  for (src, dst) in [(``Examples.CertifySyscalls.copy, `copyProg),
      (``Examples.CertifySyscalls.compare, `compareProg),
      (``copyAndCompare, `copyAndCompareProg), (``copyAndCompareShort, `copyAndCompareShortProg),
      (``copyTwoAccounts, `copyTwoAccountsProg), (``helperCopy, `helperCopyProg),
      (``helperCopyShort, `helperCopyShortProg)] do
    match diagnoseStrict (← getEnv) src {} with
    | .error err => throwError "compiling {src} failed: {repr err}"
    | .ok res =>
      liftTermElabM <| addDecl <| .defnDecl
        { name := `Examples.MemoryCallsReadBounds ++ dst
          levelParams := []
          type := mkConst ``LeanSVM.Compiler.Program
          value := toExpr res.optProg
          hints := .abbrev
          safety := .safe }

theorem compiled_copy_certified : accepted copyProg = true := by decide +kernel
theorem compiled_compare_certified : accepted compareProg = true := by decide +kernel
theorem compiled_copyAndCompare_certified : accepted copyAndCompareProg = true := by decide +kernel
theorem compiled_copyAndCompareShort_rejected : accepted copyAndCompareShortProg = false := by
  decide +kernel
theorem compiled_copyTwoAccounts_certified : accepted copyTwoAccountsProg = true := by decide +kernel
theorem compiled_helperCopy_certified : accepted helperCopyProg = true := by decide +kernel
theorem compiled_helperCopyShort_rejected : accepted helperCopyShortProg = false := by decide +kernel

theorem copyAndCompare_shape :
    (certifyReadBounds copyAndCompareProg).map (fun c => (decide (c.entry.rank ≤ 46), usesIxParam c)) =
      some (true, false) := by
  decide +kernel

/-- Every memory access of the compiled `copyAndCompare`, including its host calls, stays within
    live account data. -/
theorem copyAndCompare_read_bounds_safe (rodataBytes : ByteArray) (rodataBase : UInt64)
    (cpiTcb : VerifyCpiHandler → Prop) (cert : DataLenBoundsCert)
    (h : certifyReadBounds copyAndCompareProg = some cert) :
    ReadBoundsSafe rodataBytes rodataBase cpiTcb cert copyAndCompareProg := by
  have hShape := copyAndCompare_shape
  rw [h] at hShape
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, decide_eq_true_eq] at hShape
  exact readBoundsSafe_of_check (certifyReadBounds_checks h) hShape.1 hShape.2

#eval LeanSVM.Verify.Hygiene.auditNamespace "Examples.MemoryCallsReadBounds."

end Examples.MemoryCallsReadBounds
