/-
  Examples.Issue58Regression
  Regression suite for lean-svm#58 (Chunk 58A):
  static interprocedural call-graph acyclicity & `maxCallDepth` (< 64) gate.
-/
import LeanSVM
import LeanSVM.Compiler.Certify
import Examples.Vault
import Examples.TypedVault
import Examples.PdaReturnData

open LeanSVM
open LeanSVM.Compiler

namespace Examples.Issue58Regression

/-! ### 1. Mutual recursion (`@[noinline] walkA` <-> `@[noinline] walkB`) -/

mutual
@[noinline] partial def walkA (n : UInt64) : UInt64 :=
  if n == 0 then 0 else walkB (n - 1) + 1

@[noinline] partial def walkB (n : UInt64) : UInt64 :=
  if n == 0 then 1 else walkA (n - 1) + 2
end

def entryMutualRec (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input 0
  let r := walkA n
  log64 r 0 0 0 0

/-! ### 2. Self-recursion (`@[noinline] selfRec`) -/

mutual
@[noinline] partial def selfRec (n : UInt64) : UInt64 :=
  if n == 0 then 0 else selfBounce (n - 1) + 1

partial def selfBounce (n : UInt64) : UInt64 :=
  selfRec n
end

def entrySelfRec (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input 0
  let r := selfRec n
  log64 r 0 0 0 0

/-! ### 3. Acyclic shallow outlined helper chain -/

@[noinline] def shallowLeaf (x : UInt64) : UInt64 :=
  x + 7

@[noinline] def shallowMid (x : UInt64) : UInt64 :=
  shallowLeaf (x * 3) + 1

def entryShallowOk (input : Ptr) : SolanaM Unit := do
  let x ← loadU64 input 0
  let r := shallowMid x
  log64 r 0 0 0 0

/-! ### 4. Synthetic `Program` call-depth and unknown-label checks -/

private def mkChainProg (len : Nat) : Program :=
  let entry : Func :=
    { name := "chain_entry"
      labelPrefix := ""
      isEntry := true
      params := #[0]
      blocks := #[{ id := 0, stmts := #[.call (some 1) "h_0" #[0]], term := .ret 1 }]
      nextVReg := 2 }
  let helpers : Array Func := (Array.range len).map fun i =>
    let stmts : Array Stmt :=
      if i + 1 < len then #[.call (some 1) s!"h_{i + 1}" #[0]]
      else #[.mov 1 0]
    { name := s!"h_{i}"
      labelPrefix := s!"h_{i}"
      isEntry := false
      params := #[0]
      blocks := #[{ id := 0, stmts := stmts, term := .ret 1 }]
      nextVReg := 2 }
  { entry := entry, helpers := helpers, rodata := ByteArray.empty }

private def unknownCalleeProg : Program :=
  { entry :=
      { name := "unknown_entry"
        labelPrefix := ""
        isEntry := true
        params := #[0]
        blocks := #[{ id := 0, stmts := #[.call (some 1) "missing_helper" #[0]], term := .ret 1 }]
        nextVReg := 2 }
    helpers := #[]
    rodata := ByteArray.empty }

#guard (checkCallGraph (mkChainProg 64)).any (fun e => (e.splitOn "maxCallDepth").length > 1)
#guard (checkCallGraph (mkChainProg 63)).isNone
#guard (checkCallGraph unknownCalleeProg).any (fun e => (e.splitOn "unknown helper").length > 1)

/-! ### 5. End-to-end `compileEntrypointCertified` & `compileEntrypoint` checks -/

section CertifyChecks
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for nm in [``entryMutualRec, ``entrySelfRec] do
    match compileEntrypointCertified env nm with
    | .ok _ => throwError s!"lean-svm#58: `{nm}` passed --certify"
    | .error e =>
      if (e.splitOn "TraceSpillSafe").length <= 1 then
        throwError s!"lean-svm#58: `{nm}` wrong error: {e}"
    match compileEntrypoint env nm with
    | .ok _ => throwError s!"lean-svm#58: `{nm}` passed Driver"
    | .error e =>
      if (e.splitOn "TraceSpillSafe").length <= 1 then
        throwError s!"lean-svm#58: `{nm}` wrong Driver error: {e}"
  match compileEntrypointCertified env ``entryShallowOk with
  | .error e => throwError s!"lean-svm#58: entryShallowOk failed: {e}"
  | .ok res =>
    unless res.lowerValid && res.optValid && res.refinementValid && res.helperCount == 2 do
      throwError "lean-svm#58: entryShallowOk certificates/helperCount invalid"
end CertifyChecks

/-! ### 6. Spill writes: all five adversarial vectors, with accepting controls. -/

private def spillProgram (blocks : Array Block) (bytes : Nat := 0)
    (helpers : Array Func := #[]) : Program :=
  { entry := { name := "spill_regression", params := #[0], blocks := blocks
               stackAllocBytes := bytes, nextVReg := 32 }
    helpers := helpers, rodata := ByteArray.empty }

private def straight (stmts : Array Stmt) (bytes : Nat := 0) : Program :=
  spillProgram #[{ id := 0, stmts := stmts, term := .ret 0 }] bytes

-- 1. Raw/user-controlled destinations, including every modeled writing syscall.
#guard (checkSpillSafety (straight #[.store .b8 0 0 0])).isNone
#guard (checkSpillSafety (straight #[.storeImm .b8 0 0 1])).isNone
#guard (checkSpillSafety (straight #[.load .b8 1 0 0, .store .b8 1 0 0])).isSome
#guard (checkSpillSafety (straight #[.constImm 1 0x200000f00, .storeImm .b8 1 0 1])).isSome
#guard (checkSpillSafety (straight #[.constRodata 1 0, .store .b8 1 0 0])).isSome
-- The accepting hash and PDA calls pass no slices: lean-svm#95 walks every descriptor they read.
private def syscallProgram (sym : String) (bad : Bool) : Program :=
  let hash := sym == "sol_sha256" || sym == "sol_keccak256"
  let pda := sym == "sol_create_program_address" || sym == "sol_try_find_program_address"
  let args := if hash || sym == "sol_get_return_data" then
    (if bad then #[0, 1, 2] else #[0, if hash then 3 else 1, 0])
    else if bad then #[2, 1, 1, 2, 2] else #[0, if pda then 3 else 1, 1, 0, 0]
  straight #[.constImm 1 8, .constImm 2 0x200000f00, .constImm 3 0, .syscall none sym args]
#guard (["sol_memcpy_", "sol_memmove_", "sol_memset_", "sol_memcmp_", "sol_sha256",
    "sol_keccak256", "sol_get_clock_sysvar", "sol_get_rent_sysvar",
    "sol_create_program_address", "sol_try_find_program_address", "sol_get_return_data"].all
  fun sym => (checkSpillSafety (syscallProgram sym true)).isSome &&
    (checkSpillSafety (syscallProgram sym false)).isNone)

-- 2. Stable loop pointers pass. A loop-carried increment widens and fails.
private def pointerLoop (increment : Bool) : Program :=
  spillProgram #[{ id := 0, term := .jmp 1 #[0] },
    { id := 1, params := #[1], stmts := #[.storeImm .b8 1 0 0,
        .binImm .add64 2 1 (if increment then 8 else 0)], term := .jmp 1 #[2] }]
#guard (checkSpillSafety (pointerLoop false)).isNone
#guard (checkSpillSafety (pointerLoop true)).isSome

-- 3. Subtraction must stay away from stack and inside the precise stack box.
#guard (checkSpillSafety (straight #[.binImm .sub64 1 0 8, .store .b8 1 0 0])).isNone
#guard (checkSpillSafety (straight #[.constImm 1 0x100000000,
  .binOp .sub64 2 0 1, .binOp .sub64 3 2 1, .store .b8 3 0 0])).isSome
#guard (checkSpillSafety (straight #[.stackAddr 1 (-16), .binImm .add64 2 1 8,
  .binImm .sub64 3 2 8, .store .b8 3 0 0] 16)).isNone
#guard (checkSpillSafety (straight #[.stackAddr 1 (-16), .binImm .sub64 2 1 8,
  .store .b8 2 0 0] 16)).isSome

-- 4. Initialization is a must property at the join, and integer overwrites kill it.
private def conditionalBox (both : Bool) (overwrite : Bool := false) : Program :=
  spillProgram #[{ id := 0, stmts := #[.stackAddr 1 (-8)], term := .br 0 1 #[] 2 #[] },
    { id := 1, stmts := #[.store .b8 1 0 0], term := .jmp 3 #[] },
    { id := 2, stmts := if both then #[.store .b8 1 0 0] else #[], term := .jmp 3 #[] },
    { id := 3, stmts := (if overwrite then #[.storeImm .b8 1 0 7] else #[]) ++
        #[.load .b8 2 1 0, .store .b8 2 0 0], term := .ret 0 }] 8
#guard (checkSpillSafety (conditionalBox true)).isNone
#guard (checkSpillSafety (conditionalBox false)).isSome
#guard (checkSpillSafety (conditionalBox true true)).isSome

-- 5. Siblings never inherit initialized words from a returned frame.
private def siblingFrames (initBox : Bool) (dynamic : Bool := false) : Program :=
  let helper (label : String) (stmts : Array Stmt) : Func :=
    { name := label, labelPrefix := label, isEntry := false, params := #[0],
      blocks := #[{ id := 0, stmts := #[.stackAddr 1 (-8)] ++ stmts, term := .ret 0 }]
      stackAllocBytes := 8, nextVReg := 8 }
  spillProgram #[{ id := 0, stmts := #[.call none "a" #[0], .call none "b" #[0]], term := .ret 0 }]
    0 #[helper "a" #[.store .b8 1 0 0], helper "b"
      ((if initBox then #[.store .b8 1 0 0] else #[]) ++
        (if dynamic then #[.load .b8 3 0 0, .binOp .add64 1 1 3] else #[]) ++
        #[.load .b8 2 1 0, .store .b8 2 0 0])]
#guard (checkSpillSafety (siblingFrames true)).isNone
#guard (checkSpillSafety (siblingFrames false)).isSome
#guard (checkSpillSafety (siblingFrames true true)).isSome

-- Bounded scalar indexing preserves input provenance without assuming loop-pointer bounds.
private def boundedIndexLoop : Program :=
  spillProgram #[{ id := 0, stmts := #[.constImm 1 0], term := .jmp 1 #[1] },
    { id := 1, params := #[2], term := .brCmpImm .ult 2 8 2 #[] 3 #[] },
    { id := 2, stmts := #[.binImm .mul64 3 2 8, .binOp .add64 4 0 3,
        .storeImm .b8 4 0 1, .binImm .add64 5 2 1], term := .jmp 1 #[5] },
    { id := 3, term := .ret 0 }]
#guard (checkSpillSafety boundedIndexLoop).isNone

-- Compiler slots retain full-width pointer snapshots. Overlapping narrow writes invalidate them.
#guard (checkSpillSafety (straight #[.storeStack .b8 (-8) 0,
  .loadStack .b8 1 (-8), .store .b8 1 0 0] 8)).isNone
#guard (checkSpillSafety (straight #[.storeStack .b8 (-8) 0, .storeStackImm .b4 (-4) 0,
  .loadStack .b8 1 (-8), .store .b8 1 0 0] 8)).isSome
#guard (checkSpillSafety (straight #[.load .b4 1 0 0, .binOp .add64 2 0 1,
  .store .b8 2 0 0])).isNone

private def snapshotHelper : Func :=
  { name := "snapshot", labelPrefix := "snapshot", isEntry := false, params := #[0]
    blocks := #[{ id := 0, stmts := #[.load .b8 1 0 0, .storeImm .b8 1 0 7], term := .ret 0 }]
    nextVReg := 2 }
private def snapshotProgram (initBox : Bool) : Program :=
  let stmts := #[.stackAddr 1 (-8)] ++ (if initBox then #[.store .b8 1 0 0] else #[]) ++
    #[.call none "snapshot" #[1]]
  spillProgram #[{ id := 0, stmts := stmts, term := .ret 0 }] 8 #[snapshotHelper]
#guard (checkSpillSafety (snapshotProgram true)).isNone
#guard (checkSpillSafety (snapshotProgram false)).isSome

-- CPI writeback follows descriptor pointers, even when the descriptor itself is a safe box.
-- The instruction at `-96` names one writable meta at `-112`, so the info at `-56` is written back.
private def cpiDescriptor (bad : Bool) : Program :=
  straight #[.stackAddr 1 (-56), .stackAddr 4 (-96), .stackAddr 5 (-112), .constImm 2 1,
    .constImm 3 0x200000f00, .constImm 6 0,
    .store .b8 4 0 0, .store .b8 4 8 5, .store .b8 4 16 2, .store .b8 4 24 0, .store .b8 4 32 6,
    .store .b8 5 0 0, .store .b8 5 8 2,
    .store .b8 1 0 0, .store .b8 1 8 (if bad then 3 else 0), .store .b8 1 24 0, .store .b8 1 32 0,
    .syscall none "sol_invoke_signed_c" #[4, 1, 2, 6, 6]] 112
#guard (checkSpillSafety (cpiDescriptor false)).isNone
#guard (checkSpillSafety (cpiDescriptor true)).isSome

-- A pointer slot may join different initialized boxes, with the common write extent retained.
private def joinedPtrBoxes (off : Int16) : Program :=
  let initStmts := #[.stackAddr 1 (-8), .stackAddr 2 (-16), .stackAddr 3 (-24)]
  spillProgram #[{ id := 0, stmts := initStmts, term := .br 0 1 #[] 2 #[] },
    { id := 1, stmts := #[.store .b8 3 0 1], term := .jmp 3 #[] },
    { id := 2, stmts := #[.store .b8 3 0 2], term := .jmp 3 #[] },
    { id := 3, stmts := #[.load .b8 4 3 0, .storeImm .b8 4 off 0], term := .ret 0 }] 24
#guard (checkSpillSafety (joinedPtrBoxes 0)).isNone
#guard (checkSpillSafety (joinedPtrBoxes 1)).isSome

-- AccountView.nextCursor's raw eight-byte length cannot establish a non-wrapping offset.
#guard (checkSpillSafety (straight #[.load .b8 1 0 80, .binImm .add64 2 1 10343,
  .binImm .and64 3 2 (-8), .binOp .add64 4 0 3, .storeImm .b8 4 0 0])).isSome

-- Counted iterations preserve exact offsets without granting arbitrary loop pointers a bound.
private def countedStores (count : UInt64) : Program :=
  spillProgram #[{ id := 0, stmts := #[.constImm 1 0, .constImm 2 count], term := .jmp 1 #[1, 2] },
    { id := 1, params := #[3, 4], term := .brCmpImm .eq 4 0 3 #[] 2 #[] },
    { id := 2, stmts := #[.binOp .add64 5 0 3, .storeImm .b8 5 0 0,
        .binImm .add64 6 3 8, .binImm .sub64 7 4 1], term := .jmp 1 #[6, 7] },
    { id := 3, term := .ret 0 }]
#guard (checkSpillSafety (countedStores 18)).isNone
#guard (checkSpillSafety (countedStores 128)).isNone
#guard (checkSpillSafety (countedStores 4096)).isNone

def boundedZeroWords (input : Ptr) : SolanaM Unit :=
  CPI.zeroWords (input + 88) 0 36

def boundedRangeZeroWords (input : Ptr) : SolanaM Unit := do
  let count ← rawLoadU8 (input + 88)
  CPI.zeroWords (input + 88) 0 count.toUInt64

def forgedCursor (input : Ptr) : SolanaM Unit := do
  let forged ← rawLoadU64 input
  let next ← AccountView.nextCursor forged
  rawStoreU64 next 0

def nonHeaderCursor (input : Ptr) : SolanaM Unit := do
  let next ← AccountView.nextCursor (input + 120)
  rawStoreU64 next 0

-- An address after all accounts is not an account header, even if its depth is below 255.
def pastAccountCursor (input : Ptr) : SolanaM Unit := do
  let n ← Input.numAccounts input
  let after ← Input.skipAccounts (input + 8) n
  let next ← AccountView.nextCursor after
  rawStoreU64 next 0

-- A bounded skip count still needs a relation to the actual remaining account count.
def overskipCursor (input : Ptr) : SolanaM Unit := do
  let after ← Input.skipAccounts (input + 8) 255
  rawStoreU64 after 0

-- The runtime's initial data-length bound cannot survive an arbitrary header write.
def rewrittenAccountHeader (input : Ptr) : SolanaM Unit := do
  let replacement ← rawLoadU64 (input + 120)
  rawStoreU64 (input + 88) replacement
  let next ← AccountView.nextCursor (input + 8)
  rawStoreU64 next 0

def cleanNextCursor (input : Ptr) : SolanaM Unit := do
  let n ← Input.numAccounts input
  SolanaM.require (n >= 1) Err.invalidAccountData
  let next ← AccountView.nextCursor (input + 8)
  rawStoreU64 next 0

def exhaustedProvenCursor (input : Ptr) : SolanaM Unit := do
  let n ← Input.numAccounts input
  SolanaM.require (n == 1) Err.invalidAccountData
  let after ← AccountView.nextCursor (input + 8)
  let forged ← AccountView.nextCursor after
  rawStoreU64 forged 0

def cleanParse1 (input : Ptr) : SolanaM Unit := do
  let (_, ix, _) ← Input.parse1 input
  log64 ix.ptr ix.len 0 0 0

-- Even a valid first cursor cannot consume a second header without a count proof.
def unprovenNextCursor (input : Ptr) : SolanaM Unit := do
  let next ← AccountView.nextCursor (input + 8)
  rawStoreU64 next 0

-- Retaining the count proof does not allow a summary after an account header write.
def dirtyProvenCursor (input : Ptr) : SolanaM Unit := do
  let n ← Input.numAccounts input
  SolanaM.require (n >= 1) Err.invalidAccountData
  rawStoreU8 (input + 88) 0
  let next ← AccountView.nextCursor (input + 8)
  rawStoreU64 next 0

def dataWriteThenNextCursor (input : Ptr) : SolanaM Unit := do
  let n ← Input.numAccounts input
  SolanaM.require (n >= 1) Err.invalidAccountData
  let acc := input + 8
  AccountView.requireNonDup acc
  SolanaM.require ((← AccountView.dataLen acc) >= 1) Err.invalidAccountData
  rawStoreU8 (acc + 88) 0
  let next ← AccountView.nextCursor acc
  rawStoreU64 next 0

def instructionDataCursor (input : Ptr) : SolanaM Unit := do
  let (ix, _) ← Input.parse0 input
  let next ← AccountView.nextCursor ix.ptr
  rawStoreU64 next 0

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for nm in [``boundedZeroWords, ``boundedRangeZeroWords, ``cleanNextCursor, ``cleanParse1,
      ``dataWriteThenNextCursor] do
    match compileEntrypointCertified env nm with
    | .error e => throwError s!"bounded zeroWords rejected: {e}"
    | .ok _ => pure ()
  for nm in [``forgedCursor, ``nonHeaderCursor, ``pastAccountCursor,
      ``overskipCursor, ``rewrittenAccountHeader, ``instructionDataCursor,
      ``unprovenNextCursor, ``dirtyProvenCursor, ``exhaustedProvenCursor] do
    match compileEntrypointCertified env nm with
    | .ok _ => throwError s!"forged account cursor accepted: {nm}"
    | .error e =>
      unless (e.splitOn "TraceSpillSafe").length > 1 do throwError s!"wrong cursor rejection: {e}"

-- Empty or entirely read-only metas grant no CPI write windows, regardless of info pointers.
-- The info at `-112` points below the stack mapping: readable (lean-svm#95), never writable.
private def readonlyCpi (writable : Bool) : Program :=
  straight #[.stackAddr 1 (-40), .stackAddr 2 (-56), .stackAddr 7 (-112), .constImm 3 1,
    .constImm 4 0, .constImm 5 40, .constImm 8 256, .syscall none "sol_memset_" #[1, 4, 5],
    .store .b8 1 8 2, .store .b8 1 16 3, .constImm 6 (if writable then 1 else 0),
    .store .b8 2 0 0, .store .b8 2 8 6,
    .store .b8 7 0 8, .store .b8 7 8 8, .store .b8 7 24 8, .store .b8 7 32 8,
    .syscall none "sol_invoke_signed_c" #[1, 7, 3, 4, 4]] 112
#guard (checkSpillSafety (readonlyCpi false)).isNone
#guard (checkSpillSafety (readonlyCpi true)).isSome

-- The Agave account-count bound is available only while the entire input stays clean.
private def accountCountBound (setup : Array Stmt) (helper : Bool := false) : Program :=
  let dirty : Func :=
    { name := "dirty_count", labelPrefix := "dirty_count", params := #[0]
      blocks := #[{ id := 0, stmts := #[.storeImm .b1 0 7 0], term := .ret 0 }] }
  spillProgram #[{ id := 0, stmts := setup ++ #[.load .b8 1 0 0], term := .brCmpImm .ule 1 255 1 #[] 2 #[] },
    { id := 1, term := .ret 0 },
    { id := 2, stmts := #[.load .b8 2 0 120, .storeImm .b8 2 0 0], term := .ret 0 }]
    0 (if helper then #[dirty] else #[])
#guard (checkSpillSafety (accountCountBound #[])).isNone
#guard (checkSpillSafety (accountCountBound #[.storeImm .b1 0 8 0])).isSome
#guard (checkSpillSafety (accountCountBound #[.storeImm .b1 0 7 0])).isSome
#guard (checkSpillSafety (accountCountBound #[.call none "dirty_count" #[0]] true)).isSome
#guard (checkSpillSafety (accountCountBound #[.constImm 3 0, .constImm 4 8,
  .syscall none "sol_memset_" #[0, 3, 4]])).isSome

private def joinedAccountCount (dirty : Bool) : Program :=
  spillProgram #[{ id := 0, term := .br 0 1 #[] 2 #[] },
    { id := 1, term := .jmp 3 #[] },
    { id := 2, stmts := if dirty then #[.storeImm .b1 0 0 0] else #[], term := .jmp 3 #[] },
    { id := 3, stmts := #[.load .b8 1 0 0], term := .brCmpImm .ule 1 255 4 #[] 5 #[] },
    { id := 4, term := .ret 0 },
    { id := 5, stmts := #[.load .b8 2 0 120, .storeImm .b8 2 0 0], term := .ret 0 }]
#guard (checkSpillSafety (joinedAccountCount false)).isNone
#guard (checkSpillSafety (joinedAccountCount true)).isSome

-- Exact IR helper bodies exercise summaries independently of the lowerer's inlining choices.
private def nextCursorIR : Func :=
  { name := "LeanSVM.AccountView.nextCursor", labelPrefix := "next", params := #[0, 1]
    blocks := #[{ id := 0, stmts := #[.load .b1 2 0 0], term := .brCmpImm .eq 2 255 1 #[] 2 #[] },
      { id := 1, stmts := #[.load .b8 3 0 80, .binImm .add64 4 3 10343,
          .binImm .and64 5 4 (-8), .binOp .add64 6 0 5, .store .b8 1 0 6, .constImm 7 0],
        term := .ret 7 },
      { id := 2, stmts := #[.binImm .add64 3 0 8, .store .b8 1 0 3, .constImm 7 0], term := .ret 7 }]
    nextVReg := 8 }

private def skipAccountsIR : Func :=
  { name := "LeanSVM.Input.skipAccounts", labelPrefix := "skip", params := #[0, 1, 2]
    blocks := #[{ id := 0, term := .jmp 1 #[0, 1] },
      { id := 1, params := #[3, 4], term := .brCmpImm .eq 4 0 3 #[] 2 #[] },
      { id := 2, stmts := #[.call (some 5) "next" #[3, 2], .load .b8 6 2 0, .binImm .sub64 7 4 1],
        term := .jmp 1 #[6, 7] },
      { id := 3, stmts := #[.store .b8 2 0 3, .constImm 8 0], term := .ret 8 }]
    nextVReg := 9 }

private def cursorSummaryIR (minimum : Int32) (setup : Array Stmt) (calls : Array Stmt) : Program :=
  spillProgram #[{ id := 0, stmts := #[.load .b8 1 0 0], term := .brCmpImm .uge 1 minimum 1 #[] 2 #[] },
    { id := 1, stmts := #[.stackAddr 2 (-8), .binImm .add64 3 0 8] ++ setup ++ calls ++
        #[.load .b8 20 2 0, .storeImm .b8 20 0 0], term := .ret 0 },
    { id := 2, term := .ret 0 }] 8 #[nextCursorIR, skipAccountsIR]

private def cpiCursorIR (twice : Bool) : Program :=
  let p := cursorSummaryIR 2 #[.stackAddr 4 (-144), .stackAddr 5 (-88), .stackAddr 6 (-104),
    .constImm 7 1, .constImm 12 0, .binImm .add64 8 3 72, .binImm .add64 9 3 40,
    .binImm .add64 10 3 88, .binImm .add64 11 3 8,
    .store .b8 4 0 9, .store .b8 4 8 6, .store .b8 4 16 7, .store .b8 4 24 10, .store .b8 4 32 7,
    .store .b8 6 0 11, .store .b8 6 8 7, .store .b8 5 0 11, .store .b8 5 8 8,
    .load .b8 14 3 80, .store .b8 5 16 14, .store .b8 5 24 10, .store .b8 5 32 9,
    .syscall none "sol_invoke_signed_c" #[4, 5, 7, 12, 12]]
    (#[.call none "next" #[3, 2]] ++
      if twice then #[.load .b8 13 2 0, .call none "next" #[13, 2]] else #[])
  let body := p.entry.blocks[1]!
  let body := { body with id := 3 }
  let check : Block :=
    { id := 1, stmts := #[.binImm .add64 3 0 8, .load .b1 15 3 0],
      term := .brCmpImm .eq 15 255 3 #[] 2 #[] }
  { p with entry :=
    { p.entry with stackAllocBytes := 144
                   blocks := #[p.entry.blocks[0]!, check, p.entry.blocks[2]!, body] } }

open Lean Elab Command in
run_cmd do
  unless (checkSpillSafety (cpiCursorIR false)).isNone do
    throwError "CPI must retain the data-length bound at an existing account header"
  unless (checkSpillSafety (cpiCursorIR true)).isSome do
    throwError "A post-CPI stride must not grant another proven account header"

private def selectedAccountDataIR : Program :=
  spillProgram #[{ id := 0, stmts := #[.load .b8 1 0 0], term := .brCmpImm .uge 1 2 1 #[] 9 #[] },
    { id := 1, stmts := #[.stackAddr 2 (-8), .binImm .add64 3 0 8,
        .call none "next" #[3, 2], .load .b8 4 2 0, .load .b1 5 3 0],
      term := .brCmpImm .eq 5 255 2 #[] 9 #[] },
    { id := 2, stmts := #[.load .b1 14 4 0], term := .brCmpImm .eq 14 255 3 #[] 9 #[] },
    { id := 3, stmts := #[.load .b8 6 3 80], term := .brCmpImm .uge 6 1 4 #[] 9 #[] },
    { id := 4, stmts := #[.load .b8 7 4 80], term := .brCmpImm .uge 7 1 5 #[] 9 #[] },
    { id := 5, stmts := #[.binImm .add64 8 3 88, .binImm .add64 9 4 88, .load .b1 10 0 120],
      term := .br 10 6 #[8] 6 #[9] },
    { id := 6, params := #[11], stmts := #[.storeImm .b1 11 0 0, .call none "next" #[3, 2],
        .load .b8 12 2 0, .storeImm .b8 12 0 0], term := .ret 0 },
    { id := 9, term := .ret 0 }] 8 #[nextCursorIR]

open Lean Elab Command in
run_cmd unless (checkSpillSafety selectedAccountDataIR).isNone do
  throwError "Writing either account's data must preserve cursor bounds"

#guard (checkSpillSafety (cursorSummaryIR 1 #[] #[.call none "next" #[3, 2]])).isNone
#guard (checkSpillSafety (cursorSummaryIR 0 #[] #[.call none "next" #[3, 2]])).isSome
#guard (checkSpillSafety (cursorSummaryIR 1 #[] #[.call none "next" #[3, 2],
  .load .b8 4 2 0, .call none "next" #[4, 2]])).isSome
#guard (checkSpillSafety (cursorSummaryIR 2 #[] #[.call none "next" #[3, 2],
  .load .b8 4 2 0, .call none "next" #[4, 2]])).isNone
#guard (checkSpillSafety (cursorSummaryIR 1 #[.storeImm .b1 0 120 0]
  #[.call none "next" #[3, 2]])).isSome
#guard (checkSpillSafety (cursorSummaryIR 1 #[.constImm 4 0, .constImm 5 1,
  .syscall none "sol_memset_" #[0, 4, 5]] #[.call none "next" #[3, 2]])).isSome
#guard (checkSpillSafety (cursorSummaryIR 2 #[.constImm 4 2] #[.call none "skip" #[3, 4, 2]])).isNone
#guard (checkSpillSafety (cursorSummaryIR 1 #[.constImm 4 2] #[.call none "skip" #[3, 4, 2]])).isSome
#guard (checkSpillSafety (cursorSummaryIR 1 #[] #[.call none "next" #[3, 2], .load .b8 4 2 0,
  .binImm .sub64 5 1 1, .call none "skip" #[4, 5, 2]])).isNone
#guard (checkSpillSafety (cursorSummaryIR 1 #[] #[.call none "skip" #[3, 1, 2],
  .load .b8 4 2 0, .call none "next" #[4, 2]])).isSome
#guard (checkSpillSafety (cursorSummaryIR 1 #[.constImm 4 0x200000f00]
  #[.call none "next" #[3, 4]])).isSome

-- A CPI that grants no write window (here a null instruction) preserves the serialized layout.
#guard (checkSpillSafety (cursorSummaryIR 1 #[.constImm 4 0,
  .syscall none "sol_invoke_signed_c" #[4, 4, 4, 4, 4]] #[.call none "next" #[3, 2]])).isNone
-- A varying skip count grants a bounded pointer, never an exact account index.
#guard (checkSpillSafety (cursorSummaryIR 1 #[.load .b1 4 0 120, .binImm .and64 5 4 1]
  #[.call none "skip" #[3, 5, 2]])).isNone
#guard (checkSpillSafety (cursorSummaryIR 1 #[.load .b1 4 0 120, .binImm .and64 5 4 1]
  #[.call none "skip" #[3, 5, 2], .load .b8 6 2 0, .call none "next" #[6, 2]])).isSome

private def joinedMinimum (twice : Bool) : Program :=
  spillProgram #[{ id := 0, stmts := #[.load .b8 1 0 0], term := .brCmpImm .uge 1 2 1 #[] 2 #[] },
    { id := 1, term := .jmp 4 #[] },
    { id := 2, term := .brCmpImm .uge 1 1 3 #[] 5 #[] },
    { id := 3, term := .jmp 4 #[] },
    { id := 4, stmts := #[.stackAddr 2 (-8), .binImm .add64 3 0 8, .call none "next" #[3, 2]] ++
        (if twice then #[.load .b8 4 2 0, .call none "next" #[4, 2]] else #[]) ++
        #[.load .b8 5 2 0, .storeImm .b8 5 0 0], term := .ret 0 },
    { id := 5, term := .ret 0 }] 8 #[nextCursorIR]
#guard (checkSpillSafety (joinedMinimum false)).isNone
#guard (checkSpillSafety (joinedMinimum true)).isSome


-- Descriptor boxes alone cannot justify trusting serialized headers after CPI.
private def malformedCpiIR (header : Bool) : Program :=
  let p := cpiCursorIR false
  let body := p.entry.blocks[3]!
  let stmts := body.stmts.toList.takeWhile fun st => match st with
    | .call .. => false | _ => true
  let stmts := stmts.toArray.filter (fun st => match st with
    | .binImm .add64 3 0 8 => false | _ => true) |>.map fun st => match st with
    | .store .b8 5 24 _ => Stmt.store .b8 5 24 (if header then 3 else 0)
    | _ => st
  let stmts := stmts ++ #[.load .b8 21 (if header then 3 else 0) (if header then 80 else 0)]
  let body :=
    { body with stmts := stmts,
                term := .brCmpImm .ule 21 (if header then 10485760 else 255) 2 #[] 4 #[] }
  let bad : Block := { id := 4, stmts := #[.load .b8 22 0 120, .storeImm .b8 22 0 0], term := .ret 0 }
  let check := { p.entry.blocks[1]! with
    stmts := #[.stackAddr 2 (-8), .binImm .add64 3 0 8, .call none "next" #[3, 2],
      .load .b8 3 2 0, .load .b1 15 3 0] }
  { p with entry := { p.entry with blocks := p.entry.blocks.set! 1 check |>.set! 3 body |>.push bad } }

#guard (validateTraceSpillSafe (malformedCpiIR false)).isSome
#guard (validateTraceSpillSafe (malformedCpiIR true)).isSome

private def spoofedCursorIR : Program :=
  let p := cursorSummaryIR 1 #[] #[.call none "next" #[3, 2]]
  let bad : Block :=
    { id := 0, stmts := #[.load .b8 4 0 120, .storeImm .b8 4 0 0], term := .ret 0 }
  let spoof := { nextCursorIR with blocks := #[bad] }
  { p with helpers := #[spoof, skipAccountsIR] }

#guard (validateTraceSpillSafe spoofedCursorIR).isSome
#guard (checkSpillSafety (straight #[.constImm 1 0,
  .syscall none "sol_get_return_data" #[1, 1, 1]])).isNone
#guard (checkSpillSafety (spillProgram #[{ id := 1, term := .ret 0 },
  { id := 0, stmts := #[.load .b8 1 0 120, .storeImm .b8 1 0 0], term := .ret 0 }])).isSome
#guard (checkSpillSafety (spillProgram #[{ id := 1, term := .ret 0 }])).isSome

private def cpiStmts (lenReg : VReg) (key : VReg := 11) : Array Stmt :=
  #[.load .b8 lenReg 3 80,
    .store .b8 4 0 9, .store .b8 4 8 6, .store .b8 4 16 7, .store .b8 4 24 10, .store .b8 4 32 7,
    .store .b8 6 0 key, .store .b8 6 8 7,
    .store .b8 5 0 key, .store .b8 5 8 8, .store .b8 5 16 lenReg, .store .b8 5 24 10, .store .b8 5 32 9,
    .syscall none "sol_invoke_signed_c" #[4, 5, 7, 12, 12]]

/-- Establish both account cursors before running the CPI sequence and its tail. -/
private def poc (cpis : Array (Array Stmt)) (tail : Array Stmt) (extra : Array Block := #[]) : Program :=
  spillProgram (#[
    { id := 0, stmts := #[.load .b8 1 0 0], term := .brCmpImm .uge 1 3 1 #[] 9 #[] },
    { id := 1, stmts := #[.binImm .add64 3 0 8, .load .b1 15 3 0], term := .brCmpImm .eq 15 255 2 #[] 9 #[] },
    { id := 2, stmts := #[.stackAddr 2 (-8), .call none "next" #[3, 2], .load .b8 20 2 0, .load .b1 21 20 0],
      term := .brCmpImm .eq 21 255 3 #[] 9 #[] },
    { id := 3, stmts := #[.stackAddr 4 (-144), .stackAddr 5 (-88), .stackAddr 6 (-104),
        .constImm 7 1, .constImm 12 0, .binImm .add64 8 3 72, .binImm .add64 9 3 40,
        .binImm .add64 10 3 88, .binImm .add64 11 3 8, .binImm .add64 25 20 8] ++ cpis.flatten ++ tail,
      term := .ret 0 },
    { id := 9, term := .ret 0 }] ++ extra) 144 #[nextCursorIR]

private def lenTail : Array Stmt := #[.load .b8 30 20 80, .binOp .add64 31 20 30, .storeImm .b8 31 88 0]

private def ownWriteTail : Array Stmt := #[.load .b8 40 3 80]
private def ownWriteBlocks : Array Block := #[
  { id := 4, stmts := #[.load .b8 41 0 120, .store .b8 3 (88 + 10328) 41] ++ lenTail, term := .ret 0 }]
private def ownWriteProg : Program :=
  let p := poc #[cpiStmts 13, cpiStmts 14] ownWriteTail ownWriteBlocks
  let b3 := p.entry.blocks[3]!
  let b3' : Block := { b3 with term := .brCmpImm .uge 40 10336 4 #[] 9 #[] }
  { p with entry := { p.entry with blocks := p.entry.blocks.set! 3 b3' } }

-- Repeated writable CPI exposure invalidates later header and padding bounds.
#guard (checkSpillSafety (poc #[] lenTail)).isNone
#guard (checkSpillSafety (poc #[cpiStmts 13] lenTail)).isNone
#guard (checkSpillSafety (poc #[cpiStmts 13, cpiStmts 14] lenTail)).isSome
-- A key from account 1 cannot canonicalize account 0's remaining descriptor fields.
#guard (checkSpillSafety (poc #[cpiStmts 13 25] lenTail)).isSome
#guard (checkSpillSafety ownWriteProg).isSome

-- Only the AccountInfo count differs, isolating the 255/256 count boundary. The info table is
-- null, which the syscall refuses before reading it (lean-svm#95).
private def readonlyCountBoundary (count : UInt64) : Program :=
  let p := readonlyCpi false
  let b := p.entry.blocks[0]!
  let stmts := b.stmts.pop ++ #[.constImm 9 count,
    .syscall none "sol_invoke_signed_c" #[1, 4, 9, 4, 4]]
  { p with entry := { p.entry with blocks := #[{ b with stmts }] } }
#guard (checkSpillSafety (readonlyCountBoundary 255)).isNone
#guard (checkSpillSafety (readonlyCountBoundary 256)).isSome

-- Reused overlapping stack arg-pack buffers (percolator-lean#164): a prior higher-offset
-- `stackAddr` must not clamp a subsequent lower-offset buffer's upper bound below `sp`.
#guard (checkSpillSafety (straight #[.stackAddr 1 (-16), .stackAddr 2 (-32),
  .storeImm .b8 2 24 1] 32)).isNone
#guard (checkSpillSafety (straight #[.stackAddr 1 (-16), .stackAddr 2 (-32),
  .storeImm .b8 2 32 1] 32)).isSome
#guard (checkSpillSafety (straight #[.stackAddr 1 (-16), .stackAddr 2 (-32),
  .storeImm .b8 2 (-8) 1] 32)).isSome

-- Test the actual lowered IR, including the lowerer's inlined cursor arithmetic.
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for nm in [``Examples.Vault.entrypoint, ``Examples.TypedVault.entrypoint,
      ``Examples.PdaReturnData.entrypoint] do
    let prog ← match lowerEntrypoint env nm with
      | .ok p => pure p
      | .error e => throwError e
    if let some e := validateTraceSpillSafe prog then throwError s!"{nm}: {e}"
    match compileEntrypoint env nm with
    | .error e => throwError s!"{nm}: {e}"
    | .ok _ => pure ()
    match compileEntrypointCertified env nm with
    | .error e => throwError s!"{nm}: {e}"
    | .ok _ => pure ()

end Examples.Issue58Regression
