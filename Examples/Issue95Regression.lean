/-
  Examples.Issue95Regression
  Regression suite for lean-svm#95: the static spill gate checks every load address and every
  syscall read span against the spill slots, as lean-svm#58 did for stores and syscall writes.
-/
import LeanSVM
import LeanSVM.Compiler.Certify

open LeanSVM
open LeanSVM.Compiler

namespace Examples.Issue95Regression

/-! ### 1. Source programs: twelve live instruction-data words force spills around one read. -/

def MAGIC : UInt64 := 0x5EC0DE5EC0DE5EC0

/-- Keeps twelve input words live across `read`, then succeeds only if it returned `MAGIC`. -/
@[inline] def spillAround (input : Ptr) (read : SolanaM UInt64) : SolanaM Unit := do
  let k0 ← loadU64 input 24
  let k1 ← loadU64 input 32
  let k2 ← loadU64 input 40
  let k3 ← loadU64 input 48
  let k4 ← loadU64 input 56
  let k5 ← loadU64 input 64
  let k6 ← loadU64 input 72
  let k7 ← loadU64 input 80
  let k8 ← loadU64 input 88
  let k9 ← loadU64 input 96
  let k10 ← loadU64 input 104
  let k11 ← loadU64 input 112
  let v ← read
  let mix := (k0 * k1) ^^^ (k2 * k3) ^^^ (k4 * k5) ^^^ (k6 * k7) ^^^ (k8 * k9) ^^^ (k10 * k11)
    ^^^ (k0 + k11) ^^^ (k1 + k10) ^^^ (k2 + k9) ^^^ (k3 + k8) ^^^ (k4 + k7) ^^^ (k5 + k6)
  if v == MAGIC then log64 mix 0 0 0 0 else SolanaM.fail 7

/-- The issue's first program: a load through an address taken from instruction data. -/
def ixPointerLoad (input : Ptr) : SolanaM Unit :=
  spillAround input do
    let addr ← loadU64 input 16
    loadU64 addr 0

/-- The issue's second program: the same word read as a `sol_memcpy_` source. -/
def ixPointerMemcpy (input : Ptr) : SolanaM Unit :=
  spillAround input do
    let addr ← loadU64 input 16
    memcpy (input + 112) addr 8
    loadU64 input 112

/-- The same address reached as an input-relative offset taken from instruction data. -/
def ixOffsetLoad (input : Ptr) : SolanaM Unit :=
  spillAround input do
    let off ← loadU64 input 16
    loadU64 (input + off) 0

def inputLoad (input : Ptr) : SolanaM Unit :=
  spillAround input (loadU64 input 120)

def stackLoad (input : Ptr) : SolanaM Unit :=
  spillAround input do
    let buf ← stackAlloc 8
    storeU64 buf 0 MAGIC
    loadU64 buf 0

def inputToStackMemcpy (input : Ptr) : SolanaM Unit :=
  spillAround input do
    let buf ← stackAlloc 8
    memcpy buf (input + 16) 8
    memcpy (input + 112) buf 8
    loadU64 input 112

/-- The program id sits after the instruction data, whose length the runtime bounds. -/
def programIdLoad (input : Ptr) : SolanaM Unit :=
  spillAround input do
    let (_, programId) ← Input.parse0 input
    loadU64 programId 0

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for nm in [``ixPointerLoad, ``ixPointerMemcpy, ``ixOffsetLoad] do
    for res in [(compileEntrypointCertified env nm).map (fun _ => ()),
        (compileEntrypoint env nm).map (fun _ => ())] do
      match res with
      | .ok _ => throwError s!"lean-svm#95: `{nm}` passed the spill gate"
      | .error e =>
        unless (e.splitOn "TraceSpillSafe").length > 1 && (e.splitOn "unsafe source").length > 1 do
          throwError s!"lean-svm#95: `{nm}` wrong error: {e}"
  for nm in [``inputLoad, ``stackLoad, ``inputToStackMemcpy, ``programIdLoad] do
    match compileEntrypointCertified env nm with
    | .error e => throwError s!"lean-svm#95: `{nm}` rejected: {e}"
    | .ok res =>
      unless res.spillCount > 0 do throwError s!"lean-svm#95: `{nm}` does not spill"

/-! ### 2. IR-level loads. Register 0 is the input pointer. -/

private def prog (stmts : Array Stmt) (bytes : Nat := 0) (rodata : Nat := 0) : Program :=
  { entry := { name := "read_regression", params := #[0], stackAllocBytes := bytes, nextVReg := 32
               blocks := #[{ id := 0, stmts := stmts, term := .ret 0 }] }
    rodata := ByteArray.mk (Array.replicate rodata 0) }

private def rejected (p : Program) : Bool :=
  (checkSpillSafety p).any fun e => (e.splitOn "unsafe source").length > 1

private def accepted (p : Program) : Bool := (checkSpillSafety p).isNone

-- A word loaded from the input is not an address, alone or as an offset from the input pointer.
#guard accepted (prog #[.load .b8 1 0 16])
#guard rejected (prog #[.load .b8 1 0 16, .load .b8 2 1 0])
#guard rejected (prog #[.load .b8 1 0 16, .binOp .add64 2 0 1, .load .b1 3 2 0])
-- A constant address is rejected exactly when its span touches the stack mapping.
#guard rejected (prog #[.constImm 1 0x200000ff8, .load .b8 2 1 0])
#guard rejected (prog #[.constImm 1 0x1fffffffc, .load .b8 2 1 0])
#guard accepted (prog #[.constImm 1 0x1fffffff8, .load .b8 2 1 0])
#guard rejected (prog #[.constImm 1 0x2fffffff8, .load .b8 2 1 0])
#guard accepted (prog #[.constImm 1 0x2fffffff8, .load .b8 2 1 8])
-- Frame loads stay inside the function's own buffers.
#guard accepted (prog #[.storeStackImm .b8 (-8) 0, .loadStack .b8 1 (-8)] 8)
#guard rejected (prog #[.loadStack .b8 1 (-16)] 8)
#guard accepted (prog #[.stackAddr 1 (-16), .load .b8 2 1 8] 16)
#guard rejected (prog #[.stackAddr 1 (-16), .load .b8 2 1 16] 16)
#guard rejected (prog #[.stackAddr 1 (-16), .load .b8 2 1 (-8)] 16)
-- A rodata pointer is readable only inside the rodata image.
#guard accepted (prog #[.constRodata 1 8, .load .b8 2 1 0] 0 16)
#guard rejected (prog #[.constRodata 1 8, .load .b8 2 1 8] 0 16)
#guard rejected (prog #[.constRodata 1 0, .constImm 2 0x100000ff8, .binOp .add64 3 1 2, .load .b8 4 3 0] 0 16)
-- A table load needs a proven index bound and a table inside the image.
#guard rejected (prog #[.load .b8 1 0 16, .rodataLoad .b8 2 1 0 2] 0 16)
#guard accepted (prog #[.load .b8 1 0 16, .binImm .and64 2 1 1, .rodataLoad .b8 3 2 0 2] 0 16)
#guard rejected (prog #[.load .b8 1 0 16, .binImm .and64 2 1 1, .rodataLoad .b8 3 2 8 2] 0 16)

/-! ### 3. The instruction-data length is bounded only at the proven end of the accounts. -/

private def afterAccounts (exact : Bool) : Program :=
  { prog #[] with entry.blocks := #[
      { id := 0, stmts := #[.load .b8 1 0 0, .binImm .add64 2 0 8],
        term := if exact then .brCmpImm .eq 1 0 1 #[] 2 #[] else .jmp 1 #[] },
      { id := 1, stmts := #[.load .b8 3 2 0, .binImm .add64 4 2 8, .binOp .add64 5 4 3, .load .b8 6 5 0],
        term := .ret 0 },
      { id := 2, term := .ret 0 }] }
#guard accepted (afterAccounts true)
#guard rejected (afterAccounts false)

/-! ### 4. Syscall read spans. Register 2 is a stack address the program does not own. -/

private def sys (sym : String) (args : Array VReg) : Program :=
  prog #[.constImm 1 8, .constImm 2 0x200000f00, .constImm 3 0, .stackAddr 4 (-64),
    .syscall none sym args] 64

#guard accepted (sys "sol_memcpy_" #[0, 4, 1]) && rejected (sys "sol_memcpy_" #[0, 2, 1])
#guard accepted (sys "sol_memmove_" #[4, 0, 1]) && rejected (sys "sol_memmove_" #[4, 2, 1])
#guard accepted (sys "sol_memcmp_" #[0, 4, 1, 4]) && rejected (sys "sol_memcmp_" #[2, 4, 1, 4]) &&
  rejected (sys "sol_memcmp_" #[4, 2, 1, 4])
#guard accepted (sys "sol_log_" #[0, 1]) && rejected (sys "sol_log_" #[2, 1])
#guard accepted (sys "sol_set_return_data" #[4, 1]) && rejected (sys "sol_set_return_data" #[2, 1])
#guard accepted (sys "sol_secp256k1_recover" #[0, 3, 0, 4]) &&
  rejected (sys "sol_secp256k1_recover" #[2, 3, 0, 4]) && rejected (sys "sol_secp256k1_recover" #[0, 3, 2, 4])
-- A length the analysis cannot bound is rejected like an address it cannot bound.
#guard rejected (prog #[.load .b8 1 0 16, .syscall none "sol_log_" #[0, 1]])
-- An empty span reads nothing.
#guard accepted (sys "sol_log_" #[2, 3])

/-- One `(ptr, len)` slice descriptor in a stack buffer, passed to a hash or PDA syscall. -/
private def sliced (sym : String) (ptr len : VReg) (count : VReg := 5) (tracked : Bool := true) : Program :=
  prog (#[.constImm 1 8, .constImm 2 0x200000f00, .constImm 5 1, .constImm 6 2, .load .b8 7 0 16,
      .stackAddr 3 (-16), .stackAddr 4 (-64), .store .b8 3 0 ptr] ++
    (if tracked then #[.store .b8 3 8 len] else #[]) ++
    #[.syscall none sym (if sym == "sol_try_find_program_address" then #[3, count, 0, 4, 4]
      else if sym == "sol_create_program_address" then #[3, count, 0, 4] else #[3, count, 4])]) 64

#guard ["sol_sha256", "sol_keccak256", "sol_blake3", "sol_create_program_address",
    "sol_try_find_program_address"].all fun sym =>
  accepted (sliced sym 0 1) && accepted (sliced sym 4 1) &&
  rejected (sliced sym 2 1) &&            -- slice bytes in a foreign frame
  rejected (sliced sym 7 1) &&            -- slice pointer taken from the input
  rejected (sliced sym 0 7) &&            -- slice length taken from the input
  rejected (sliced sym 0 1 6) &&          -- more descriptors than the buffer holds
  rejected (sliced sym 0 1 7) &&          -- descriptor count taken from the input
  rejected (sliced sym 0 1 5 false)       -- length word never written
-- The program id of a PDA derivation is read too.
#guard rejected (prog #[.constImm 1 0, .constImm 2 0x200000f00, .stackAddr 4 (-64),
  .syscall none "sol_create_program_address" #[0, 1, 2, 4]] 64)
#guard rejected (prog #[.constImm 1 0, .constImm 2 0x200000f00, .stackAddr 4 (-64),
  .syscall none "sol_try_find_program_address" #[0, 1, 2, 4, 4]] 64)

/-! ### 5. CPI descriptors: instruction, program id, metas, keys, data and signer seeds. -/

/-- A read-only CPI whose descriptor lives in stack buffers: instruction at `-40`, one meta at
    `-56`, one signer group at `-72` holding one seed at `-88`. `bad` replaces one pointer word
    with a stack address the program does not own. -/
private def cpi (bad : Option Nat := none) (seedLen : VReg := 8) : Program :=
  let word (i : Nat) (v : VReg) : VReg := if bad == some i then 9 else v
  prog #[.stackAddr 1 (-40), .stackAddr 2 (-56), .stackAddr 3 (-72), .stackAddr 4 (-88),
    .constImm 5 1, .constImm 6 0, .constImm 8 8, .constImm 9 0x200000f00, .load .b8 10 0 16,
    .store .b8 1 0 (word 0 0), .store .b8 1 8 (word 1 2), .store .b8 1 16 5,
    .store .b8 1 24 (word 2 0), .store .b8 1 32 8,
    .store .b8 2 0 (word 3 0), .store .b8 2 8 6,
    .store .b8 3 0 (word 4 4), .store .b8 3 8 5,
    .store .b8 4 0 (word 5 0), .store .b8 4 8 seedLen,
    .syscall none "sol_invoke_signed_c" #[word 6 1, 0, 6, word 7 3, 5]] 88

#guard accepted cpi
#guard (List.range 8).all fun i => rejected (cpi (some i))
#guard rejected (cpi none 10)             -- seed length taken from the input

end Examples.Issue95Regression
