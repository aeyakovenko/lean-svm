/- Auto-generated facts-as-data `FullCursorReplayCertificate` data slice for
   `LeanSVM.Svm.RealBytesChainProg.miniMatcherEntry`
   ELF size: 584 B, SHA-256: 444f54b4b788f31e884c67de217664ea72318e82503a60836e115d3e84cd57ce -/
import LeanSVM.Svm.RealBytesChainProg
import LeanSVM.Compiler.StrictElfDischargeCursor
import LeanSVM.Compiler.MachineReplayFast

set_option autoImplicit false

namespace LeanSVM.Svm.RealBytesChainData

open LeanSVM SBPF Verify Compiler LowerSource LowerSemantics LowerCertificate LowerProgramReplay
open LowerFactsReplay OptimizeReplay CertifiedEmission MachineReplay MachineReplayFast ElfReplay
open CertificateSHA256 CertificateSHA256Chunks LowerReachEndToEnd SpillReachability
open StrictElfDischargeCursor HostSafeCert

def subCode : MonoCode → List Nat → MonoCode
  | c, [] => c
  | .letBind _ _ body, 0 :: ps => subCode body ps
  | .jp _ _ jb _, 0 :: ps => subCode jb ps
  | .jp _ _ _ body, 1 :: ps => subCode body ps
  | .cases _ alts _, (k + 1) :: ps =>
    match alts[k]? with | some (_, _, b) => subCode b ps | none => .unreach
  | .cases _ _ (some d), 0 :: ps => subCode d ps
  | _, _ => .unreach

def monoProg : MonoProgram :=
  {
    entry := `LeanSVM.Svm.RealBytesChainProg.miniMatcherEntry, decls := [{
      name := `LeanSVM.Svm.RealBytesChainProg.miniMatcherEntry, params := [0],
      body := .letBind 1 (.atom (.erased)) (.letBind 2 (.app `LeanSVM.rawLoadU64 [.var 0, .var 1]) (.cases 2 [(0,
      [3, 4], .letBind 5 (.atom (.lit (.uint64 0))) (.letBind 6 (.app `UInt64.decEq [.var 3, .var 5]) (.cases 6 [(0,
      [], .letBind 7 (.atom (.lit (.uint64 8))) (.letBind 8 (.app `UInt64.add [.var 0,
      .var 7]) (.letBind 9 (.app `LeanSVM.rawLoadU64 [.var 8, .var 4]) (.cases 9 [(0, [10, 11],
      .letBind 12 (.atom (.lit (.uint64 16))) (.letBind 13 (.app `UInt64.add [.var 0,
      .var 12]) (.letBind 14 (.app `LeanSVM.rawLoadU64 [.var 13, .var 11]) (.cases 14 [(0, [15, 16],
      .jp 17 [18] (.letBind 19 (.app `LeanSVM.Svm.RealBytesChainProg.accumLegs [.var 18,
      .var 5]) (.letBind 20 (.app `LeanSVM.rawStoreU64 [.var 13, .var 19, .var 16]) (.cases 20 [(0, [21, 22],
      .letBind 23 (.ctor 0 []) (.letBind 24 (.ctor 0 [.var 23, .var 22]) (.ret 24))), (1, [21, 22],
      .unreach)] none))) (.jp 19 [20] (.letBind 21 (.app `LeanSVM.rawStoreU64 [.var 13, .var 20,
      .var 16]) (.cases 21 [(0, [22, 23], .letBind 24 (.ctor 0 []) (.letBind 25 (.ctor 0 [.var 24,
      .var 23]) (.ret 25))), (1, [22, 23], .unreach)] none)) (.letBind 21 (.app `UInt64.decEq [.var 10,
      .var 5]) (.cases 21 [(0, [], .letBind 22 (.atom (.lit (.uint64 1))) (.letBind 23 (.app `UInt64.decEq [.var 10,
      .var 22]) (.cases 23 [(0, [], .letBind 24 (.atom (.lit (.uint64 2))) (.letBind 25 (.ctor 1 [.var 24,
      .var 16]) (.ret 25))), (1, [],
      .letBind 24 (.atom (.lit (.uint64 100))) (.letBind 25 (.app `UInt64.decLe [.var 15, .var 24]) (.cases 25 [(0,
      [], .jmp 19 [.var 24]), (1, [], .jmp 19 [.var 15])] none)))] none))), (1, [],
      .letBind 22 (.atom (.lit (.uint64 4))) (.letBind 23 (.app `UInt64.decLe [.var 15, .var 22]) (.cases 23 [(0,
      [], .jmp 17 [.var 22]), (1, [], .jmp 17 [.var 15])] none)))] none)))), (1, [15, 16], .unreach)] none)))), (1,
      [10, 11], .unreach)] none)))), (1, [], .letBind 7 (.atom (.lit (.uint64 1))) (.letBind 8 (.ctor 1 [.var 7,
      .var 4]) (.ret 8)))] none))), (1, [3, 4], .unreach)] none)) }, {
      name := `LeanSVM.Svm.RealBytesChainProg.accumLegs, params := [0, 1],
      body := .letBind 2 (.atom (.lit (.uint64 0))) (.letBind 3 (.app `UInt64.decEq [.var 0, .var 2]) (.cases 3 [(0,
      [], .letBind 4 (.atom (.lit (.uint64 1))) (.letBind 5 (.app `UInt64.sub [.var 0,
      .var 4]) (.letBind 6 (.atom (.lit (.uint64 10))) (.letBind 7 (.app `UInt64.add [.var 1,
      .var 6]) (.letBind 8 (.app `LeanSVM.Svm.RealBytesChainProg.accumLegs [.var 5, .var 7]) (.ret 8)))))), (1, [],
      .ret 1)] none)) }] }

def monoRodata : MonoRodata :=
  []

def rawProg : Program :=
{
  entry :=
    {
      name := "LeanSVM.Svm.RealBytesChainProg.miniMatcherEntry", labelPrefix := "", isEntry := true, params := #[0],
      blocks := #[{
        id := 0, params := #[], stmts := #[.load (.b8) 1 0 0, .constImm 2 0, .cmp (.eq) 3 1 2],
        term := .brCmpImm (.eq) 3 0 1 #[] 2 #[] }, {
        id := 1, params := #[], stmts := #[.constImm 4 8, .binOp (.add64) 5 0 4, .load (.b8) 6 5 0, .constImm 7 16,
        .binOp (.add64) 8 0 7, .load (.b8) 9 8 0, .cmp (.eq) 12 6 2], term := .brCmpImm (.eq) 12 0 5 #[] 6 #[] }, {
        id := 2, params := #[], stmts := #[.constImm 31 1], term := .ret 31 }, {
        id := 3, params := #[10], stmts := #[], term := .jmp 13 #[10, 2] }, {
        id := 4, params := #[11], stmts := #[.store (.b8) 8 0 11, .constImm 20 0], term := .ret 20 }, {
        id := 5, params := #[], stmts := #[.constImm 13 1, .cmp (.eq) 14 6 13],
        term := .brCmpImm (.eq) 14 0 7 #[] 8 #[] }, {
        id := 6, params := #[], stmts := #[.constImm 18 4, .cmp (.ule) 19 9 18],
        term := .brCmpImm (.eq) 19 0 11 #[] 12 #[] }, {
        id := 7, params := #[], stmts := #[.constImm 15 2], term := .ret 15 }, {
        id := 8, params := #[], stmts := #[.constImm 16 100, .cmp (.ule) 17 9 16],
        term := .brCmpImm (.eq) 17 0 9 #[] 10 #[] }, {
        id := 9, params := #[], stmts := #[], term := .jmp 4 #[16] }, {
        id := 10, params := #[], stmts := #[], term := .jmp 4 #[9] }, {
        id := 11, params := #[], stmts := #[], term := .jmp 3 #[18] }, {
        id := 12, params := #[], stmts := #[], term := .jmp 3 #[9] }, {
        id := 13, params := #[21, 22], stmts := #[.constImm 24 0, .cmp (.eq) 25 21 24],
        term := .brCmpImm (.eq) 25 0 15 #[] 16 #[] }, {
        id := 14, params := #[23], stmts := #[.store (.b8) 8 0 23, .constImm 30 0], term := .ret 30 }, {
        id := 15, params := #[], stmts := #[.constImm 26 1, .binOp (.sub64) 27 21 26, .constImm 28 10,
        .binOp (.add64) 29 22 28], term := .jmp 13 #[27, 29] }, {
        id := 16, params := #[], stmts := #[], term := .jmp 14 #[22] }], stackAllocBytes := 0, nextVReg := 32 },
  helpers :=
    #[],
  rodata := ByteArray.mk #[],
  rodataTables :=
    #[]
}

def optProg : Program :=
{
  entry :=
    {
      name := "LeanSVM.Svm.RealBytesChainProg.miniMatcherEntry", labelPrefix := "", isEntry := true, params := #[0],
      blocks := #[{
        id := 0, params := #[], stmts := #[.load (.b8) 1 0 0, .constImm 2 0],
        term := .brCmpImm (.ne) 1 0 1 #[] 2 #[] }, {
        id := 1, params := #[], stmts := #[.load (.b8) 6 0 8, .load (.b8) 9 0 16],
        term := .brCmpImm (.ne) 6 0 5 #[] 6 #[] }, {
        id := 2, params := #[], stmts := #[.constImm 31 1], term := .ret 31 }, {
        id := 3, params := #[10], stmts := #[], term := .jmp 13 #[10, 2] }, {
        id := 4, params := #[11], stmts := #[.store (.b8) 0 16 11, .constImm 20 0], term := .ret 20 }, {
        id := 5, params := #[], stmts := #[], term := .brCmpImm (.ne) 6 1 7 #[] 8 #[] }, {
        id := 6, params := #[], stmts := #[.constImm 18 4], term := .brCmpImm (.ugt) 9 4 11 #[] 12 #[] }, {
        id := 7, params := #[], stmts := #[.constImm 15 2], term := .ret 15 }, {
        id := 8, params := #[], stmts := #[.constImm 16 100], term := .brCmpImm (.ugt) 9 100 9 #[] 10 #[] }, {
        id := 9, params := #[], stmts := #[], term := .jmp 4 #[16] }, {
        id := 10, params := #[], stmts := #[], term := .jmp 4 #[9] }, {
        id := 11, params := #[], stmts := #[], term := .jmp 3 #[18] }, {
        id := 12, params := #[], stmts := #[], term := .jmp 3 #[9] }, {
        id := 13, params := #[21, 22], stmts := #[], term := .brCmpImm (.ne) 21 0 15 #[] 14 #[] }, {
        id := 14, params := #[], stmts := #[.store (.b8) 0 16 22, .constImm 30 0], term := .ret 30 }, {
        id := 15, params := #[], stmts := #[.binImm (.add64) 27 21 (-1), .binImm (.add64) 29 22 10],
        term := .jmp 13 #[27, 29] }], stackAllocBytes := 0, nextVReg := 32 },
  helpers :=
    #[],
  rodata := ByteArray.mk #[],
  rodataTables :=
    #[]
}

def lowerCert : LowerCert :=
  ⟨#[
  ⟨0, (subCode (monoProg.decls[0]!).body []), ⟨none, 0, 0⟩, [(0, .reg 0)], [], some 0, .val, [1], .direct (none)⟩,
  ⟨1, (subCode (monoProg.decls[0]!).body [0]), ⟨none, 0, 0⟩, [(1, .erased), (0, .reg 0)], [], some 0, .mem, [2],
  .direct (none)⟩,
  ⟨2, (subCode (monoProg.decls[0]!).body [0, 0]), ⟨none, 0, 1⟩, [(2, .ctorTag 0 [.reg 1, .erased]), (1, .erased),
  (0, .reg 0)], [], some 0, .control, [3], .direct (none)⟩,
  ⟨3, (subCode (monoProg.decls[0]!).body [0, 0, 1]), ⟨none, 0, 1⟩, [(3, .reg 1), (4, .erased), (2,
  .ctorTag 0 [.reg 1, .erased]), (1, .erased), (0, .reg 0)], [], some 0, .val, [4], .direct (none)⟩,
  ⟨4, (subCode (monoProg.decls[0]!).body [0, 0, 1, 0]), ⟨none, 0, 2⟩, [(5, .reg 2), (3, .reg 1), (4, .erased), (2,
  .ctorTag 0 [.reg 1, .erased]), (1, .erased), (0, .reg 0)], [], some 0, .scalar, [5], .direct (none)⟩,
  ⟨5, (subCode (monoProg.decls[0]!).body [0, 0, 1, 0, 0]), ⟨none, 0, 3⟩, [(6, .reg 3), (5, .reg 2), (3, .reg 1), (4,
  .erased), (2, .ctorTag 0 [.reg 1, .erased]), (1, .erased), (0, .reg 0)], [], some 0, .control, [6, 54],
  .direct (none)⟩,
  ⟨6, (subCode (monoProg.decls[0]!).body [0, 0, 1, 0, 0, 1]), ⟨none, 1, 0⟩, [(6, .reg 3), (5, .reg 2), (3, .reg 1),
  (4, .erased), (2, .ctorTag 0 [.reg 1, .erased]), (1, .erased), (0, .reg 0)], [], some 0, .val, [7],
  .direct (none)⟩,
  ⟨7, (subCode (monoProg.decls[0]!).body [0, 0, 1, 0, 0, 1, 0]), ⟨none, 1, 1⟩, [(7, .reg 4), (6, .reg 3), (5,
  .reg 2), (3, .reg 1), (4, .erased), (2, .ctorTag 0 [.reg 1, .erased]), (1, .erased), (0, .reg 0)], [], some 0,
  .scalar, [8], .direct (none)⟩,
  ⟨8, (subCode (monoProg.decls[0]!).body [0, 0, 1, 0, 0, 1, 0, 0]), ⟨none, 1, 2⟩, [(8, .reg 5), (7, .reg 4), (6,
  .reg 3), (5, .reg 2), (3, .reg 1), (4, .erased), (2, .ctorTag 0 [.reg 1, .erased]), (1, .erased), (0, .reg 0)],
  [], some 0, .mem, [9], .direct (none)⟩,
  ⟨9, (subCode (monoProg.decls[0]!).body [0, 0, 1, 0, 0, 1, 0, 0, 0]), ⟨none, 1, 3⟩, [(9, .ctorTag 0 [.reg 6,
  .erased]), (8, .reg 5), (7, .reg 4), (6, .reg 3), (5, .reg 2), (3, .reg 1), (4, .erased), (2, .ctorTag 0 [.reg 1,
  .erased]), (1, .erased), (0, .reg 0)], [], some 0, .control, [10], .direct (none)⟩,
  ⟨10, (subCode (monoProg.decls[0]!).body [0, 0, 1, 0, 0, 1, 0, 0, 0, 1]), ⟨none, 1, 3⟩, [(10, .reg 6), (11,
  .erased), (9, .ctorTag 0 [.reg 6, .erased]), (8, .reg 5), (7, .reg 4), (6, .reg 3), (5, .reg 2), (3, .reg 1), (4,
  .erased), (2, .ctorTag 0 [.reg 1, .erased]), (1, .erased), (0, .reg 0)], [], some 0, .val, [11], .direct (none)⟩,
  ⟨11, (subCode (monoProg.decls[0]!).body [0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0]), ⟨none, 1, 4⟩, [(12, .reg 7), (10,
  .reg 6), (11, .erased), (9, .ctorTag 0 [.reg 6, .erased]), (8, .reg 5), (7, .reg 4), (6, .reg 3), (5, .reg 2), (3,
  .reg 1), (4, .erased), (2, .ctorTag 0 [.reg 1, .erased]), (1, .erased), (0, .reg 0)], [], some 0, .scalar, [12],
  .direct (none)⟩,
  ⟨12, (subCode (monoProg.decls[0]!).body [0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0]), ⟨none, 1, 5⟩, [(13, .reg 8), (12,
  .reg 7), (10, .reg 6), (11, .erased), (9, .ctorTag 0 [.reg 6, .erased]), (8, .reg 5), (7, .reg 4), (6, .reg 3),
  (5, .reg 2), (3, .reg 1), (4, .erased), (2, .ctorTag 0 [.reg 1, .erased]), (1, .erased), (0, .reg 0)], [], some 0,
  .mem, [13], .direct (none)⟩,
  ⟨13, (subCode (monoProg.decls[0]!).body [0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0]), ⟨none, 1, 6⟩, [(14,
  .ctorTag 0 [.reg 9, .erased]), (13, .reg 8), (12, .reg 7), (10, .reg 6), (11, .erased), (9, .ctorTag 0 [.reg 6,
  .erased]), (8, .reg 5), (7, .reg 4), (6, .reg 3), (5, .reg 2), (3, .reg 1), (4, .erased), (2, .ctorTag 0 [.reg 1,
  .erased]), (1, .erased), (0, .reg 0)], [], some 0, .control, [14], .direct (none)⟩,
  ⟨14, (subCode (monoProg.decls[0]!).body [0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1]), ⟨none, 1, 6⟩, [(15, .reg 9),
  (16, .erased), (14, .ctorTag 0 [.reg 9, .erased]), (13, .reg 8), (12, .reg 7), (10, .reg 6), (11, .erased), (9,
  .ctorTag 0 [.reg 6, .erased]), (8, .reg 5), (7, .reg 4), (6, .reg 3), (5, .reg 2), (3, .reg 1), (4, .erased), (2,
  .ctorTag 0 [.reg 1, .erased]), (1, .erased), (0, .reg 0)], [], some 0, .control, [16], .direct (none)⟩,
  ⟨15, (subCode (monoProg.decls[0]!).body [0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0]), ⟨none, 3, 0⟩, [(18,
  .reg 10), (15, .reg 9), (16, .erased), (14, .ctorTag 0 [.reg 9, .erased]), (13, .reg 8), (12, .reg 7), (10,
  .reg 6), (11, .erased), (9, .ctorTag 0 [.reg 6, .erased]), (8, .reg 5), (7, .reg 4), (6, .reg 3), (5, .reg 2), (3,
  .reg 1), (4, .erased), (2, .ctorTag 0 [.reg 1, .erased]), (1, .erased), (0, .reg 0)], [], some 0, .inline, [41],
  .direct (none)⟩,
  ⟨16, (subCode (monoProg.decls[0]!).body [0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1]), ⟨none, 1, 6⟩, [(15,
  .reg 9), (16, .erased), (14, .ctorTag 0 [.reg 9, .erased]), (13, .reg 8), (12, .reg 7), (10, .reg 6), (11,
  .erased), (9, .ctorTag 0 [.reg 6, .erased]), (8, .reg 5), (7, .reg 4), (6, .reg 3), (5, .reg 2), (3, .reg 1), (4,
  .erased), (2, .ctorTag 0 [.reg 1, .erased]), (1, .erased), (0, .reg 0)], [(17, 15)], some 0, .control, [18],
  .direct (none)⟩,
  ⟨17, (subCode (monoProg.decls[0]!).body [0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0]), ⟨none, 4, 0⟩, [(20,
  .reg 11), (15, .reg 9), (16, .erased), (14, .ctorTag 0 [.reg 9, .erased]), (13, .reg 8), (12, .reg 7), (10,
  .reg 6), (11, .erased), (9, .ctorTag 0 [.reg 6, .erased]), (8, .reg 5), (7, .reg 4), (6, .reg 3), (5, .reg 2), (3,
  .reg 1), (4, .erased), (2, .ctorTag 0 [.reg 1, .erased]), (1, .erased), (0, .reg 0)], [(17, 15)], some 0, .mem,
  [36], .direct (none)⟩,
  ⟨18, (subCode (monoProg.decls[0]!).body [0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1]), ⟨none, 1, 6⟩, [(15,
  .reg 9), (16, .erased), (14, .ctorTag 0 [.reg 9, .erased]), (13, .reg 8), (12, .reg 7), (10, .reg 6), (11,
  .erased), (9, .ctorTag 0 [.reg 6, .erased]), (8, .reg 5), (7, .reg 4), (6, .reg 3), (5, .reg 2), (3, .reg 1), (4,
  .erased), (2, .ctorTag 0 [.reg 1, .erased]), (1, .erased), (0, .reg 0)], [(19, 17), (17, 15)], some 0, .scalar,
  [19], .direct (none)⟩,
  ⟨19, (subCode (monoProg.decls[0]!).body [0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0]), ⟨none, 1, 7⟩, [(21,
  .reg 12), (15, .reg 9), (16, .erased), (14, .ctorTag 0 [.reg 9, .erased]), (13, .reg 8), (12, .reg 7), (10,
  .reg 6), (11, .erased), (9, .ctorTag 0 [.reg 6, .erased]), (8, .reg 5), (7, .reg 4), (6, .reg 3), (5, .reg 2), (3,
  .reg 1), (4, .erased), (2, .ctorTag 0 [.reg 1, .erased]), (1, .erased), (0, .reg 0)], [(19, 17), (17, 15)],
  some 0, .control, [20, 31], .direct (none)⟩,
  ⟨20, (subCode (monoProg.decls[0]!).body [0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1]), ⟨none, 5, 0⟩,
  [(21, .reg 12), (15, .reg 9), (16, .erased), (14, .ctorTag 0 [.reg 9, .erased]), (13, .reg 8), (12, .reg 7), (10,
  .reg 6), (11, .erased), (9, .ctorTag 0 [.reg 6, .erased]), (8, .reg 5), (7, .reg 4), (6, .reg 3), (5, .reg 2), (3,
  .reg 1), (4, .erased), (2, .ctorTag 0 [.reg 1, .erased]), (1, .erased), (0, .reg 0)], [(19, 17), (17, 15)],
  some 0, .val, [21], .direct (none)⟩,
  ⟨21, (subCode (monoProg.decls[0]!).body [0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0]), ⟨none, 5, 1⟩,
  [(22, .reg 13), (21, .reg 12), (15, .reg 9), (16, .erased), (14, .ctorTag 0 [.reg 9, .erased]), (13, .reg 8), (12,
  .reg 7), (10, .reg 6), (11, .erased), (9, .ctorTag 0 [.reg 6, .erased]), (8, .reg 5), (7, .reg 4), (6, .reg 3),
  (5, .reg 2), (3, .reg 1), (4, .erased), (2, .ctorTag 0 [.reg 1, .erased]), (1, .erased), (0, .reg 0)], [(19, 17),
  (17, 15)], some 0, .scalar, [22], .direct (none)⟩,
  ⟨22, (subCode (monoProg.decls[0]!).body [0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0]), ⟨none, 5,
  2⟩, [(23, .reg 14), (22, .reg 13), (21, .reg 12), (15, .reg 9), (16, .erased), (14, .ctorTag 0 [.reg 9, .erased]),
  (13, .reg 8), (12, .reg 7), (10, .reg 6), (11, .erased), (9, .ctorTag 0 [.reg 6, .erased]), (8, .reg 5), (7,
  .reg 4), (6, .reg 3), (5, .reg 2), (3, .reg 1), (4, .erased), (2, .ctorTag 0 [.reg 1, .erased]), (1, .erased), (0,
  .reg 0)], [(19, 17), (17, 15)], some 0, .control, [23, 26], .direct (none)⟩,
  ⟨23, (subCode (monoProg.decls[0]!).body [0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1]), ⟨none,
  7, 0⟩, [(23, .reg 14), (22, .reg 13), (21, .reg 12), (15, .reg 9), (16, .erased), (14, .ctorTag 0 [.reg 9,
  .erased]), (13, .reg 8), (12, .reg 7), (10, .reg 6), (11, .erased), (9, .ctorTag 0 [.reg 6, .erased]), (8,
  .reg 5), (7, .reg 4), (6, .reg 3), (5, .reg 2), (3, .reg 1), (4, .erased), (2, .ctorTag 0 [.reg 1, .erased]), (1,
  .erased), (0, .reg 0)], [(19, 17), (17, 15)], some 0, .val, [24], .direct (none)⟩,
  ⟨24, (subCode (monoProg.decls[0]!).body [0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 0]),
  ⟨none, 7, 0⟩, [(24, .constScalar 2), (23, .reg 14), (22, .reg 13), (21, .reg 12), (15, .reg 9), (16, .erased),
  (14, .ctorTag 0 [.reg 9, .erased]), (13, .reg 8), (12, .reg 7), (10, .reg 6), (11, .erased), (9,
  .ctorTag 0 [.reg 6, .erased]), (8, .reg 5), (7, .reg 4), (6, .reg 3), (5, .reg 2), (3, .reg 1), (4, .erased), (2,
  .ctorTag 0 [.reg 1, .erased]), (1, .erased), (0, .reg 0)], [(19, 17), (17, 15)], some 0, .layout, [25],
  .direct (none)⟩,
  ⟨25, (subCode (monoProg.decls[0]!).body [0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0]), ⟨none, 7,
  0⟩, [(25, .ctorTag 1 [.constScalar 2, .erased]), (24, .constScalar 2), (23, .reg 14), (22, .reg 13), (21,
  .reg 12), (15, .reg 9), (16, .erased), (14, .ctorTag 0 [.reg 9, .erased]), (13, .reg 8), (12, .reg 7), (10,
  .reg 6), (11, .erased), (9, .ctorTag 0 [.reg 6, .erased]), (8, .reg 5), (7, .reg 4), (6, .reg 3), (5, .reg 2), (3,
  .reg 1), (4, .erased), (2, .ctorTag 0 [.reg 1, .erased]), (1, .erased), (0, .reg 0)], [(19, 17), (17, 15)],
  some 0, .ret, [], .direct (none)⟩,
  ⟨26, (subCode (monoProg.decls[0]!).body [0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 2]), ⟨none,
  8, 0⟩, [(23, .reg 14), (22, .reg 13), (21, .reg 12), (15, .reg 9), (16, .erased), (14, .ctorTag 0 [.reg 9,
  .erased]), (13, .reg 8), (12, .reg 7), (10, .reg 6), (11, .erased), (9, .ctorTag 0 [.reg 6, .erased]), (8,
  .reg 5), (7, .reg 4), (6, .reg 3), (5, .reg 2), (3, .reg 1), (4, .erased), (2, .ctorTag 0 [.reg 1, .erased]), (1,
  .erased), (0, .reg 0)], [(19, 17), (17, 15)], some 0, .val, [27], .direct (none)⟩,
  ⟨27, (subCode (monoProg.decls[0]!).body [0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 2, 0]),
  ⟨none, 8, 1⟩, [(24, .reg 16), (23, .reg 14), (22, .reg 13), (21, .reg 12), (15, .reg 9), (16, .erased), (14,
  .ctorTag 0 [.reg 9, .erased]), (13, .reg 8), (12, .reg 7), (10, .reg 6), (11, .erased), (9, .ctorTag 0 [.reg 6,
  .erased]), (8, .reg 5), (7, .reg 4), (6, .reg 3), (5, .reg 2), (3, .reg 1), (4, .erased), (2, .ctorTag 0 [.reg 1,
  .erased]), (1, .erased), (0, .reg 0)], [(19, 17), (17, 15)], some 0, .scalar, [28], .direct (none)⟩,
  ⟨28, (subCode (monoProg.decls[0]!).body [0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 2, 0, 0]),
  ⟨none, 8, 2⟩, [(25, .reg 17), (24, .reg 16), (23, .reg 14), (22, .reg 13), (21, .reg 12), (15, .reg 9), (16,
  .erased), (14, .ctorTag 0 [.reg 9, .erased]), (13, .reg 8), (12, .reg 7), (10, .reg 6), (11, .erased), (9,
  .ctorTag 0 [.reg 6, .erased]), (8, .reg 5), (7, .reg 4), (6, .reg 3), (5, .reg 2), (3, .reg 1), (4, .erased), (2,
  .ctorTag 0 [.reg 1, .erased]), (1, .erased), (0, .reg 0)], [(19, 17), (17, 15)], some 0, .control, [29, 30],
  .direct (none)⟩,
  ⟨29, (subCode (monoProg.decls[0]!).body [0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 2, 0, 0, 1]),
  ⟨none, 9, 0⟩, [(25, .reg 17), (24, .reg 16), (23, .reg 14), (22, .reg 13), (21, .reg 12), (15, .reg 9), (16,
  .erased), (14, .ctorTag 0 [.reg 9, .erased]), (13, .reg 8), (12, .reg 7), (10, .reg 6), (11, .erased), (9,
  .ctorTag 0 [.reg 6, .erased]), (8, .reg 5), (7, .reg 4), (6, .reg 3), (5, .reg 2), (3, .reg 1), (4, .erased), (2,
  .ctorTag 0 [.reg 1, .erased]), (1, .erased), (0, .reg 0)], [(19, 17), (17, 15)], some 0, .control, [17],
  .direct (none)⟩,
  ⟨30, (subCode (monoProg.decls[0]!).body [0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 2, 0, 0, 2]),
  ⟨none, 10, 0⟩, [(25, .reg 17), (24, .reg 16), (23, .reg 14), (22, .reg 13), (21, .reg 12), (15, .reg 9), (16,
  .erased), (14, .ctorTag 0 [.reg 9, .erased]), (13, .reg 8), (12, .reg 7), (10, .reg 6), (11, .erased), (9,
  .ctorTag 0 [.reg 6, .erased]), (8, .reg 5), (7, .reg 4), (6, .reg 3), (5, .reg 2), (3, .reg 1), (4, .erased), (2,
  .ctorTag 0 [.reg 1, .erased]), (1, .erased), (0, .reg 0)], [(19, 17), (17, 15)], some 0, .control, [17],
  .direct (none)⟩,
  ⟨31, (subCode (monoProg.decls[0]!).body [0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0, 2]), ⟨none, 6, 0⟩,
  [(21, .reg 12), (15, .reg 9), (16, .erased), (14, .ctorTag 0 [.reg 9, .erased]), (13, .reg 8), (12, .reg 7), (10,
  .reg 6), (11, .erased), (9, .ctorTag 0 [.reg 6, .erased]), (8, .reg 5), (7, .reg 4), (6, .reg 3), (5, .reg 2), (3,
  .reg 1), (4, .erased), (2, .ctorTag 0 [.reg 1, .erased]), (1, .erased), (0, .reg 0)], [(19, 17), (17, 15)],
  some 0, .val, [32], .direct (none)⟩,
  ⟨32, (subCode (monoProg.decls[0]!).body [0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0, 2, 0]), ⟨none, 6, 1⟩,
  [(22, .reg 18), (21, .reg 12), (15, .reg 9), (16, .erased), (14, .ctorTag 0 [.reg 9, .erased]), (13, .reg 8), (12,
  .reg 7), (10, .reg 6), (11, .erased), (9, .ctorTag 0 [.reg 6, .erased]), (8, .reg 5), (7, .reg 4), (6, .reg 3),
  (5, .reg 2), (3, .reg 1), (4, .erased), (2, .ctorTag 0 [.reg 1, .erased]), (1, .erased), (0, .reg 0)], [(19, 17),
  (17, 15)], some 0, .scalar, [33], .direct (none)⟩,
  ⟨33, (subCode (monoProg.decls[0]!).body [0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0, 2, 0, 0]), ⟨none, 6,
  2⟩, [(23, .reg 19), (22, .reg 18), (21, .reg 12), (15, .reg 9), (16, .erased), (14, .ctorTag 0 [.reg 9, .erased]),
  (13, .reg 8), (12, .reg 7), (10, .reg 6), (11, .erased), (9, .ctorTag 0 [.reg 6, .erased]), (8, .reg 5), (7,
  .reg 4), (6, .reg 3), (5, .reg 2), (3, .reg 1), (4, .erased), (2, .ctorTag 0 [.reg 1, .erased]), (1, .erased), (0,
  .reg 0)], [(19, 17), (17, 15)], some 0, .control, [34, 35], .direct (none)⟩,
  ⟨34, (subCode (monoProg.decls[0]!).body [0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0, 2, 0, 0, 1]), ⟨none,
  11, 0⟩, [(23, .reg 19), (22, .reg 18), (21, .reg 12), (15, .reg 9), (16, .erased), (14, .ctorTag 0 [.reg 9,
  .erased]), (13, .reg 8), (12, .reg 7), (10, .reg 6), (11, .erased), (9, .ctorTag 0 [.reg 6, .erased]), (8,
  .reg 5), (7, .reg 4), (6, .reg 3), (5, .reg 2), (3, .reg 1), (4, .erased), (2, .ctorTag 0 [.reg 1, .erased]), (1,
  .erased), (0, .reg 0)], [(19, 17), (17, 15)], some 0, .control, [15], .direct (none)⟩,
  ⟨35, (subCode (monoProg.decls[0]!).body [0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0, 2, 0, 0, 2]), ⟨none,
  12, 0⟩, [(23, .reg 19), (22, .reg 18), (21, .reg 12), (15, .reg 9), (16, .erased), (14, .ctorTag 0 [.reg 9,
  .erased]), (13, .reg 8), (12, .reg 7), (10, .reg 6), (11, .erased), (9, .ctorTag 0 [.reg 6, .erased]), (8,
  .reg 5), (7, .reg 4), (6, .reg 3), (5, .reg 2), (3, .reg 1), (4, .erased), (2, .ctorTag 0 [.reg 1, .erased]), (1,
  .erased), (0, .reg 0)], [(19, 17), (17, 15)], some 0, .control, [15], .direct (none)⟩,
  ⟨36, (subCode (monoProg.decls[0]!).body [0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0]), ⟨none, 4, 1⟩, [(21,
  .ctorTag 0 [.erased, .erased]), (20, .reg 11), (15, .reg 9), (16, .erased), (14, .ctorTag 0 [.reg 9, .erased]),
  (13, .reg 8), (12, .reg 7), (10, .reg 6), (11, .erased), (9, .ctorTag 0 [.reg 6, .erased]), (8, .reg 5), (7,
  .reg 4), (6, .reg 3), (5, .reg 2), (3, .reg 1), (4, .erased), (2, .ctorTag 0 [.reg 1, .erased]), (1, .erased), (0,
  .reg 0)], [(17, 15)], some 0, .control, [37], .direct (none)⟩,
  ⟨37, (subCode (monoProg.decls[0]!).body [0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1]), ⟨none, 4, 1⟩,
  [(22, .erased), (23, .erased), (21, .ctorTag 0 [.erased, .erased]), (20, .reg 11), (15, .reg 9), (16, .erased),
  (14, .ctorTag 0 [.reg 9, .erased]), (13, .reg 8), (12, .reg 7), (10, .reg 6), (11, .erased), (9,
  .ctorTag 0 [.reg 6, .erased]), (8, .reg 5), (7, .reg 4), (6, .reg 3), (5, .reg 2), (3, .reg 1), (4, .erased), (2,
  .ctorTag 0 [.reg 1, .erased]), (1, .erased), (0, .reg 0)], [(17, 15)], some 0, .layout, [38], .direct (none)⟩,
  ⟨38, (subCode (monoProg.decls[0]!).body [0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0]), ⟨none, 4, 1⟩,
  [(24, .ctorTag 0 []), (22, .erased), (23, .erased), (21, .ctorTag 0 [.erased, .erased]), (20, .reg 11), (15,
  .reg 9), (16, .erased), (14, .ctorTag 0 [.reg 9, .erased]), (13, .reg 8), (12, .reg 7), (10, .reg 6), (11,
  .erased), (9, .ctorTag 0 [.reg 6, .erased]), (8, .reg 5), (7, .reg 4), (6, .reg 3), (5, .reg 2), (3, .reg 1), (4,
  .erased), (2, .ctorTag 0 [.reg 1, .erased]), (1, .erased), (0, .reg 0)], [(17, 15)], some 0, .layout, [39],
  .direct (none)⟩,
  ⟨39, (subCode (monoProg.decls[0]!).body [0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0]), ⟨none, 4,
  1⟩, [(25, .ctorTag 0 [.ctorTag 0 [], .erased]), (24, .ctorTag 0 []), (22, .erased), (23, .erased), (21,
  .ctorTag 0 [.erased, .erased]), (20, .reg 11), (15, .reg 9), (16, .erased), (14, .ctorTag 0 [.reg 9, .erased]),
  (13, .reg 8), (12, .reg 7), (10, .reg 6), (11, .erased), (9, .ctorTag 0 [.reg 6, .erased]), (8, .reg 5), (7,
  .reg 4), (6, .reg 3), (5, .reg 2), (3, .reg 1), (4, .erased), (2, .ctorTag 0 [.reg 1, .erased]), (1, .erased), (0,
  .reg 0)], [(17, 15)], some 0, .ret, [], .direct (none)⟩,
  ⟨40, (subCode (monoProg.decls[0]!).body [0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0]), ⟨none, 14, 0⟩, [(19,
  .reg 23), (18, .reg 10), (15, .reg 9), (16, .erased), (14, .ctorTag 0 [.reg 9, .erased]), (13, .reg 8), (12,
  .reg 7), (10, .reg 6), (11, .erased), (9, .ctorTag 0 [.reg 6, .erased]), (8, .reg 5), (7, .reg 4), (6, .reg 3),
  (5, .reg 2), (3, .reg 1), (4, .erased), (2, .ctorTag 0 [.reg 1, .erased]), (1, .erased), (0, .reg 0)], [], some 0,
  .mem, [50], .direct (none)⟩,
  ⟨41, (subCode (monoProg.decls[1]!).body []), ⟨none, 13, 0⟩, [(0, .reg 21), (1, .reg 22)], [], some 0, .val, [42],
  .loop (some (40, 19)) [8]⟩,
  ⟨42, (subCode (monoProg.decls[1]!).body [0]), ⟨none, 13, 1⟩, [(2, .reg 24), (0, .reg 21), (1, .reg 22)], [],
  some 0, .scalar, [43], .loop (some (40, 19)) [8]⟩,
  ⟨43, (subCode (monoProg.decls[1]!).body [0, 0]), ⟨none, 13, 2⟩, [(3, .reg 25), (2, .reg 24), (0, .reg 21), (1,
  .reg 22)], [], some 0, .control, [44, 49], .loop (some (40, 19)) [8]⟩,
  ⟨44, (subCode (monoProg.decls[1]!).body [0, 0, 1]), ⟨none, 15, 0⟩, [(3, .reg 25), (2, .reg 24), (0, .reg 21), (1,
  .reg 22)], [], some 0, .val, [45], .loop (some (40, 19)) [8]⟩,
  ⟨45, (subCode (monoProg.decls[1]!).body [0, 0, 1, 0]), ⟨none, 15, 1⟩, [(4, .reg 26), (3, .reg 25), (2, .reg 24),
  (0, .reg 21), (1, .reg 22)], [], some 0, .scalar, [46], .loop (some (40, 19)) [8]⟩,
  ⟨46, (subCode (monoProg.decls[1]!).body [0, 0, 1, 0, 0]), ⟨none, 15, 2⟩, [(5, .reg 27), (4, .reg 26), (3,
  .reg 25), (2, .reg 24), (0, .reg 21), (1, .reg 22)], [], some 0, .val, [47], .loop (some (40, 19)) [8]⟩,
  ⟨47, (subCode (monoProg.decls[1]!).body [0, 0, 1, 0, 0, 0]), ⟨none, 15, 3⟩, [(6, .reg 28), (5, .reg 27), (4,
  .reg 26), (3, .reg 25), (2, .reg 24), (0, .reg 21), (1, .reg 22)], [], some 0, .scalar, [48], .loop (some (40,
  19)) [8]⟩,
  ⟨48, (subCode (monoProg.decls[1]!).body [0, 0, 1, 0, 0, 0, 0]), ⟨none, 15, 4⟩, [(7, .reg 29), (6, .reg 28), (5,
  .reg 27), (4, .reg 26), (3, .reg 25), (2, .reg 24), (0, .reg 21), (1, .reg 22)], [], some 0, .inline, [41],
  .loop (some (40, 19)) [8]⟩,
  ⟨49, (subCode (monoProg.decls[1]!).body [0, 0, 2]), ⟨none, 16, 0⟩, [(3, .reg 25), (2, .reg 24), (0, .reg 21), (1,
  .reg 22)], [], some 0, .inline, [40, 57], .loop (some (40, 19)) [8]⟩,
  ⟨50, (subCode (monoProg.decls[0]!).body [0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0]), ⟨none, 14, 1⟩, [(20,
  .ctorTag 0 [.erased, .erased]), (19, .reg 23), (18, .reg 10), (15, .reg 9), (16, .erased), (14,
  .ctorTag 0 [.reg 9, .erased]), (13, .reg 8), (12, .reg 7), (10, .reg 6), (11, .erased), (9, .ctorTag 0 [.reg 6,
  .erased]), (8, .reg 5), (7, .reg 4), (6, .reg 3), (5, .reg 2), (3, .reg 1), (4, .erased), (2, .ctorTag 0 [.reg 1,
  .erased]), (1, .erased), (0, .reg 0)], [], some 0, .control, [51], .direct (none)⟩,
  ⟨51, (subCode (monoProg.decls[0]!).body [0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1]), ⟨none, 14, 1⟩,
  [(21, .erased), (22, .erased), (20, .ctorTag 0 [.erased, .erased]), (19, .reg 23), (18, .reg 10), (15, .reg 9),
  (16, .erased), (14, .ctorTag 0 [.reg 9, .erased]), (13, .reg 8), (12, .reg 7), (10, .reg 6), (11, .erased), (9,
  .ctorTag 0 [.reg 6, .erased]), (8, .reg 5), (7, .reg 4), (6, .reg 3), (5, .reg 2), (3, .reg 1), (4, .erased), (2,
  .ctorTag 0 [.reg 1, .erased]), (1, .erased), (0, .reg 0)], [], some 0, .layout, [52], .direct (none)⟩,
  ⟨52, (subCode (monoProg.decls[0]!).body [0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0]), ⟨none, 14, 1⟩,
  [(23, .ctorTag 0 []), (21, .erased), (22, .erased), (20, .ctorTag 0 [.erased, .erased]), (19, .reg 23), (18,
  .reg 10), (15, .reg 9), (16, .erased), (14, .ctorTag 0 [.reg 9, .erased]), (13, .reg 8), (12, .reg 7), (10,
  .reg 6), (11, .erased), (9, .ctorTag 0 [.reg 6, .erased]), (8, .reg 5), (7, .reg 4), (6, .reg 3), (5, .reg 2), (3,
  .reg 1), (4, .erased), (2, .ctorTag 0 [.reg 1, .erased]), (1, .erased), (0, .reg 0)], [], some 0, .layout, [53],
  .direct (none)⟩,
  ⟨53, (subCode (monoProg.decls[0]!).body [0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0]), ⟨none, 14,
  1⟩, [(24, .ctorTag 0 [.ctorTag 0 [], .erased]), (23, .ctorTag 0 []), (21, .erased), (22, .erased), (20,
  .ctorTag 0 [.erased, .erased]), (19, .reg 23), (18, .reg 10), (15, .reg 9), (16, .erased), (14,
  .ctorTag 0 [.reg 9, .erased]), (13, .reg 8), (12, .reg 7), (10, .reg 6), (11, .erased), (9, .ctorTag 0 [.reg 6,
  .erased]), (8, .reg 5), (7, .reg 4), (6, .reg 3), (5, .reg 2), (3, .reg 1), (4, .erased), (2, .ctorTag 0 [.reg 1,
  .erased]), (1, .erased), (0, .reg 0)], [], some 0, .ret, [], .direct (none)⟩,
  ⟨54, (subCode (monoProg.decls[0]!).body [0, 0, 1, 0, 0, 2]), ⟨none, 2, 0⟩, [(6, .reg 3), (5, .reg 2), (3, .reg 1),
  (4, .erased), (2, .ctorTag 0 [.reg 1, .erased]), (1, .erased), (0, .reg 0)], [], some 0, .val, [55],
  .direct (none)⟩,
  ⟨55, (subCode (monoProg.decls[0]!).body [0, 0, 1, 0, 0, 2, 0]), ⟨none, 2, 0⟩, [(7, .constScalar 1), (6, .reg 3),
  (5, .reg 2), (3, .reg 1), (4, .erased), (2, .ctorTag 0 [.reg 1, .erased]), (1, .erased), (0, .reg 0)], [], some 0,
  .layout, [56], .direct (none)⟩,
  ⟨56, (subCode (monoProg.decls[0]!).body [0, 0, 1, 0, 0, 2, 0, 0]), ⟨none, 2, 0⟩, [(8, .ctorTag 1 [.constScalar 1,
  .erased]), (7, .constScalar 1), (6, .reg 3), (5, .reg 2), (3, .reg 1), (4, .erased), (2, .ctorTag 0 [.reg 1,
  .erased]), (1, .erased), (0, .reg 0)], [], some 0, .ret, [], .direct (none)⟩,
  ⟨57, (subCode (monoProg.decls[0]!).body [0, 0, 1, 0, 0, 2, 0, 0]), ⟨none, 16, 0⟩, [(8, .reg 22)], [], some 0,
  .inline, [40, 57], .loop (some (40, 19)) [8]⟩
], 0, #[]⟩

-- Precomputed facts-as-data (ZERO `computeRegFacts` / `computeNarrowFacts` in kernel)
def regFactsCert : LowerRegFacts.RegFactsCert :=
  [(("LeanSVM.Svm.RealBytesChainProg.miniMatcherEntry", 0), []),
  (("LeanSVM.Svm.RealBytesChainProg.miniMatcherEntry", 1), [.eqImm 2 0, .isBit 2]),
  (("LeanSVM.Svm.RealBytesChainProg.miniMatcherEntry", 2), [.eqImm 2 0, .isBit 2]),
  (("LeanSVM.Svm.RealBytesChainProg.miniMatcherEntry", 3), [.eqImm 2 0, .isBit 2, .eqImm 18 4]),
  (("LeanSVM.Svm.RealBytesChainProg.miniMatcherEntry", 4), [.eqImm 2 0, .isBit 2, .eqImm 16 100]),
  (("LeanSVM.Svm.RealBytesChainProg.miniMatcherEntry", 5), [.eqImm 2 0, .isBit 2]),
  (("LeanSVM.Svm.RealBytesChainProg.miniMatcherEntry", 6), [.eqImm 2 0, .isBit 2]),
  (("LeanSVM.Svm.RealBytesChainProg.miniMatcherEntry", 7), [.eqImm 2 0, .isBit 2]),
  (("LeanSVM.Svm.RealBytesChainProg.miniMatcherEntry", 8), [.eqImm 2 0, .isBit 2]),
  (("LeanSVM.Svm.RealBytesChainProg.miniMatcherEntry", 9), [.eqImm 2 0, .isBit 2, .eqImm 16 100]),
  (("LeanSVM.Svm.RealBytesChainProg.miniMatcherEntry", 10), [.eqImm 2 0, .isBit 2, .eqImm 16 100]),
  (("LeanSVM.Svm.RealBytesChainProg.miniMatcherEntry", 11), [.eqImm 2 0, .isBit 2, .eqImm 18 4]),
  (("LeanSVM.Svm.RealBytesChainProg.miniMatcherEntry", 12), [.eqImm 2 0, .isBit 2, .eqImm 18 4]),
  (("LeanSVM.Svm.RealBytesChainProg.miniMatcherEntry", 13), [.eqImm 2 0, .isBit 2, .eqImm 18 4]),
  (("LeanSVM.Svm.RealBytesChainProg.miniMatcherEntry", 14), [.eqImm 2 0, .isBit 2, .eqImm 18 4]),
  (("LeanSVM.Svm.RealBytesChainProg.miniMatcherEntry", 15), [.eqImm 2 0, .isBit 2, .eqImm 18 4]),
  (("LeanSVM.Svm.RealBytesChainProg.miniMatcherEntry", 16), [.eqImm 2 0, .isBit 2, .eqImm 18 4])]

def narrowFactsCert : LowerNarrowMask.NarrowFactsCert :=
  [(("LeanSVM.Svm.RealBytesChainProg.miniMatcherEntry", 1), [.reg (.eqImm 2 0), .reg (.isBit 2)]),
  (("LeanSVM.Svm.RealBytesChainProg.miniMatcherEntry", 2), [.reg (.eqImm 2 0), .reg (.isBit 2)]),
  (("LeanSVM.Svm.RealBytesChainProg.miniMatcherEntry", 3), [.reg (.eqImm 2 0), .reg (.isBit 2),
  .reg (.eqImm 18 4)]), (("LeanSVM.Svm.RealBytesChainProg.miniMatcherEntry", 4), [.reg (.eqImm 2 0),
  .reg (.isBit 2), .reg (.eqImm 16 100)]), (("LeanSVM.Svm.RealBytesChainProg.miniMatcherEntry", 5),
  [.reg (.eqImm 2 0), .reg (.isBit 2)]), (("LeanSVM.Svm.RealBytesChainProg.miniMatcherEntry", 6),
  [.reg (.eqImm 2 0), .reg (.isBit 2)]), (("LeanSVM.Svm.RealBytesChainProg.miniMatcherEntry", 7),
  [.reg (.eqImm 2 0), .reg (.isBit 2)]), (("LeanSVM.Svm.RealBytesChainProg.miniMatcherEntry", 8),
  [.reg (.eqImm 2 0), .reg (.isBit 2)]), (("LeanSVM.Svm.RealBytesChainProg.miniMatcherEntry", 9),
  [.reg (.eqImm 2 0), .reg (.isBit 2), .reg (.eqImm 16 100)]), (("LeanSVM.Svm.RealBytesChainProg.miniMatcherEntry",
  10), [.reg (.eqImm 2 0), .reg (.isBit 2), .reg (.eqImm 16 100)]),
  (("LeanSVM.Svm.RealBytesChainProg.miniMatcherEntry", 11), [.reg (.eqImm 2 0), .reg (.isBit 2),
  .reg (.eqImm 18 4)]), (("LeanSVM.Svm.RealBytesChainProg.miniMatcherEntry", 12), [.reg (.eqImm 2 0),
  .reg (.isBit 2), .reg (.eqImm 18 4)]), (("LeanSVM.Svm.RealBytesChainProg.miniMatcherEntry", 13),
  [.reg (.eqImm 2 0), .reg (.isBit 2), .reg (.eqImm 18 4)]), (("LeanSVM.Svm.RealBytesChainProg.miniMatcherEntry",
  14), [.reg (.eqImm 2 0), .reg (.isBit 2), .reg (.eqImm 18 4)]),
  (("LeanSVM.Svm.RealBytesChainProg.miniMatcherEntry", 15), [.reg (.eqImm 2 0), .reg (.isBit 2),
  .reg (.eqImm 18 4)]), (("LeanSVM.Svm.RealBytesChainProg.miniMatcherEntry", 16), [.reg (.eqImm 2 0),
  .reg (.isBit 2), .reg (.eqImm 18 4)])]

def optCert : OptimizeProofs.OptProgramCert :=
  {
    entryTrace := [({
      kind := LeanSVM.Compiler.OptPassKind.forwardOpt, before := {
        name := "LeanSVM.Svm.RealBytesChainProg.miniMatcherEntry", labelPrefix := "", isEntry := true,
        params := #[0], blocks := #[{
          id := 0, params := #[], stmts := #[.load (.b8) 1 0 0, .constImm 2 0, .cmp (.eq) 3 1 2],
          term := .brCmpImm (.eq) 3 0 1 #[] 2 #[] }, {
          id := 1, params := #[], stmts := #[.constImm 4 8, .binOp (.add64) 5 0 4, .load (.b8) 6 5 0,
          .constImm 7 16, .binOp (.add64) 8 0 7, .load (.b8) 9 8 0, .cmp (.eq) 12 6 2],
          term := .brCmpImm (.eq) 12 0 5 #[] 6 #[] }, {
          id := 2, params := #[], stmts := #[.constImm 31 1], term := .ret 31 }, {
          id := 3, params := #[10], stmts := #[], term := .jmp 13 #[10, 2] }, {
          id := 4, params := #[11], stmts := #[.store (.b8) 8 0 11, .constImm 20 0], term := .ret 20 }, {
          id := 5, params := #[], stmts := #[.constImm 13 1, .cmp (.eq) 14 6 13],
          term := .brCmpImm (.eq) 14 0 7 #[] 8 #[] }, {
          id := 6, params := #[], stmts := #[.constImm 18 4, .cmp (.ule) 19 9 18],
          term := .brCmpImm (.eq) 19 0 11 #[] 12 #[] }, {
          id := 7, params := #[], stmts := #[.constImm 15 2], term := .ret 15 }, {
          id := 8, params := #[], stmts := #[.constImm 16 100, .cmp (.ule) 17 9 16],
          term := .brCmpImm (.eq) 17 0 9 #[] 10 #[] }, {
          id := 9, params := #[], stmts := #[], term := .jmp 4 #[16] }, {
          id := 10, params := #[], stmts := #[], term := .jmp 4 #[9] }, {
          id := 11, params := #[], stmts := #[], term := .jmp 3 #[18] }, {
          id := 12, params := #[], stmts := #[], term := .jmp 3 #[9] }, {
          id := 13, params := #[21, 22], stmts := #[.constImm 24 0, .cmp (.eq) 25 21 24],
          term := .brCmpImm (.eq) 25 0 15 #[] 16 #[] }, {
          id := 14, params := #[23], stmts := #[.store (.b8) 8 0 23, .constImm 30 0], term := .ret 30 }, {
          id := 15, params := #[], stmts := #[.constImm 26 1, .binOp (.sub64) 27 21 26, .constImm 28 10,
          .binOp (.add64) 29 22 28], term := .jmp 13 #[27, 29] }, {
          id := 16, params := #[], stmts := #[], term := .jmp 14 #[22] }], stackAllocBytes := 0, nextVReg := 32 },
          after := {
        name := "LeanSVM.Svm.RealBytesChainProg.miniMatcherEntry", labelPrefix := "", isEntry := true,
        params := #[0], blocks := #[{
          id := 0, params := #[], stmts := #[.load (.b8) 1 0 0, .constImm 2 0, .cmp (.eq) 3 1 2],
          term := .brCmpImm (.ne) 1 0 1 #[] 2 #[] }, {
          id := 1, params := #[], stmts := #[.constImm 4 8, .binImm (.add64) 5 0 8, .load (.b8) 6 0 8,
          .constImm 7 16, .binImm (.add64) 8 0 16, .load (.b8) 9 0 16, .cmp (.eq) 12 6 2],
          term := .brCmpImm (.ne) 6 0 5 #[] 6 #[] }, {
          id := 2, params := #[], stmts := #[.constImm 31 1], term := .ret 31 }, {
          id := 3, params := #[10], stmts := #[], term := .jmp 13 #[10, 2] }, {
          id := 4, params := #[11], stmts := #[.store (.b8) 0 16 11, .constImm 20 0], term := .ret 20 }, {
          id := 5, params := #[], stmts := #[.constImm 13 1, .cmp (.eq) 14 6 13],
          term := .brCmpImm (.ne) 6 1 7 #[] 8 #[] }, {
          id := 6, params := #[], stmts := #[.constImm 18 4, .cmp (.ule) 19 9 18],
          term := .brCmpImm (.ugt) 9 4 11 #[] 12 #[] }, {
          id := 7, params := #[], stmts := #[.constImm 15 2], term := .ret 15 }, {
          id := 8, params := #[], stmts := #[.constImm 16 100, .cmp (.ule) 17 9 16],
          term := .brCmpImm (.ugt) 9 100 9 #[] 10 #[] }, {
          id := 9, params := #[], stmts := #[], term := .jmp 4 #[16] }, {
          id := 10, params := #[], stmts := #[], term := .jmp 4 #[9] }, {
          id := 11, params := #[], stmts := #[], term := .jmp 3 #[18] }, {
          id := 12, params := #[], stmts := #[], term := .jmp 3 #[9] }, {
          id := 13, params := #[21, 22], stmts := #[.constImm 24 0, .cmp (.eq) 25 21 24],
          term := .brCmpImm (.ne) 21 0 15 #[] 16 #[] }, {
          id := 14, params := #[23], stmts := #[.store (.b8) 0 16 22, .constImm 30 0], term := .ret 30 }, {
          id := 15, params := #[], stmts := #[.constImm 26 1, .binImm (.add64) 27 21 (-1), .constImm 28 10,
          .binImm (.add64) 29 22 10], term := .jmp 13 #[27, 29] }, {
          id := 16, params := #[], stmts := #[], term := .jmp 14 #[22] }], stackAllocBytes := 0, nextVReg := 32 } },
          LeanSVM.Compiler.OptimizeProofs.OptStepCert.forwardOpt [(0, []), (1,
          [LeanSVM.Compiler.OptimizeProofs.SymFact.isConst 2 0, LeanSVM.Compiler.OptimizeProofs.SymFact.inRange 2 {
      lo := 0, hi := 0 }, LeanSVM.Compiler.OptimizeProofs.SymFact.isConst 2 0,
      LeanSVM.Compiler.OptimizeProofs.SymFact.inRange 2 {
      lo := 0, hi := 0 }]), (2, []), (5, [LeanSVM.Compiler.OptimizeProofs.SymFact.inRange 9 {
      lo := 0, hi := 18446744073709551615 }, LeanSVM.Compiler.OptimizeProofs.SymFact.inRange 9 {
      lo := 0, hi := 18446744073709551615 }, LeanSVM.Compiler.OptimizeProofs.SymFact.isAddOff 8 0 16,
      LeanSVM.Compiler.OptimizeProofs.SymFact.inRange 8 {
      lo := 0, hi := 18446744073709551615 }, LeanSVM.Compiler.OptimizeProofs.SymFact.inRange 8 {
      lo := 0, hi := 18446744073709551615 }, LeanSVM.Compiler.OptimizeProofs.SymFact.inRange 6 {
      lo := 0, hi := 18446744073709551615 }, LeanSVM.Compiler.OptimizeProofs.SymFact.inRange 6 {
      lo := 0, hi := 18446744073709551615 }]), (6, [LeanSVM.Compiler.OptimizeProofs.SymFact.inRange 9 {
      lo := 0, hi := 18446744073709551615 }, LeanSVM.Compiler.OptimizeProofs.SymFact.inRange 9 {
      lo := 0, hi := 18446744073709551615 }, LeanSVM.Compiler.OptimizeProofs.SymFact.isAddOff 8 0 16,
      LeanSVM.Compiler.OptimizeProofs.SymFact.inRange 8 {
      lo := 0, hi := 18446744073709551615 }, LeanSVM.Compiler.OptimizeProofs.SymFact.inRange 8 {
      lo := 0, hi := 18446744073709551615 }, LeanSVM.Compiler.OptimizeProofs.SymFact.isConst 2 0,
      LeanSVM.Compiler.OptimizeProofs.SymFact.inRange 2 {
      lo := 0, hi := 0 }, LeanSVM.Compiler.OptimizeProofs.SymFact.isConst 2 0,
      LeanSVM.Compiler.OptimizeProofs.SymFact.inRange 2 {
      lo := 0, hi := 0 }]), (7, []), (8, [LeanSVM.Compiler.OptimizeProofs.SymFact.inRange 9 {
      lo := 0, hi := 18446744073709551615 }, LeanSVM.Compiler.OptimizeProofs.SymFact.inRange 9 {
      lo := 0, hi := 18446744073709551615 }, LeanSVM.Compiler.OptimizeProofs.SymFact.isAddOff 8 0 16,
      LeanSVM.Compiler.OptimizeProofs.SymFact.inRange 8 {
      lo := 0, hi := 18446744073709551615 }, LeanSVM.Compiler.OptimizeProofs.SymFact.inRange 8 {
      lo := 0, hi := 18446744073709551615 }]), (11, [LeanSVM.Compiler.OptimizeProofs.SymFact.isConst 18 4,
      LeanSVM.Compiler.OptimizeProofs.SymFact.inRange 18 {
      lo := 4, hi := 4 }, LeanSVM.Compiler.OptimizeProofs.SymFact.isConst 18 4,
      LeanSVM.Compiler.OptimizeProofs.SymFact.inRange 18 {
      lo := 4, hi := 4 }, LeanSVM.Compiler.OptimizeProofs.SymFact.isAddOff 8 0 16,
      LeanSVM.Compiler.OptimizeProofs.SymFact.inRange 8 {
      lo := 0, hi := 18446744073709551615 }, LeanSVM.Compiler.OptimizeProofs.SymFact.inRange 8 {
      lo := 0, hi := 18446744073709551615 }, LeanSVM.Compiler.OptimizeProofs.SymFact.isConst 2 0,
      LeanSVM.Compiler.OptimizeProofs.SymFact.inRange 2 {
      lo := 0, hi := 0 }, LeanSVM.Compiler.OptimizeProofs.SymFact.isConst 2 0,
      LeanSVM.Compiler.OptimizeProofs.SymFact.inRange 2 {
      lo := 0, hi := 0 }]), (12, [LeanSVM.Compiler.OptimizeProofs.SymFact.inRange 9 {
      lo := 0, hi := 18446744073709551615 }, LeanSVM.Compiler.OptimizeProofs.SymFact.inRange 9 {
      lo := 0, hi := 18446744073709551615 }, LeanSVM.Compiler.OptimizeProofs.SymFact.isAddOff 8 0 16,
      LeanSVM.Compiler.OptimizeProofs.SymFact.inRange 8 {
      lo := 0, hi := 18446744073709551615 }, LeanSVM.Compiler.OptimizeProofs.SymFact.inRange 8 {
      lo := 0, hi := 18446744073709551615 }, LeanSVM.Compiler.OptimizeProofs.SymFact.isConst 2 0,
      LeanSVM.Compiler.OptimizeProofs.SymFact.inRange 2 {
      lo := 0, hi := 0 }, LeanSVM.Compiler.OptimizeProofs.SymFact.isConst 2 0,
      LeanSVM.Compiler.OptimizeProofs.SymFact.inRange 2 {
      lo := 0, hi := 0 }]), (9, [LeanSVM.Compiler.OptimizeProofs.SymFact.isConst 16 100,
      LeanSVM.Compiler.OptimizeProofs.SymFact.inRange 16 {
      lo := 100, hi := 100 }, LeanSVM.Compiler.OptimizeProofs.SymFact.isConst 16 100,
      LeanSVM.Compiler.OptimizeProofs.SymFact.inRange 16 {
      lo := 100, hi := 100 }, LeanSVM.Compiler.OptimizeProofs.SymFact.isAddOff 8 0 16,
      LeanSVM.Compiler.OptimizeProofs.SymFact.inRange 8 {
      lo := 0, hi := 18446744073709551615 }, LeanSVM.Compiler.OptimizeProofs.SymFact.inRange 8 {
      lo := 0, hi := 18446744073709551615 }]), (10, [LeanSVM.Compiler.OptimizeProofs.SymFact.inRange 9 {
      lo := 0, hi := 18446744073709551615 }, LeanSVM.Compiler.OptimizeProofs.SymFact.inRange 9 {
      lo := 0, hi := 18446744073709551615 }, LeanSVM.Compiler.OptimizeProofs.SymFact.isAddOff 8 0 16,
      LeanSVM.Compiler.OptimizeProofs.SymFact.inRange 8 {
      lo := 0, hi := 18446744073709551615 }, LeanSVM.Compiler.OptimizeProofs.SymFact.inRange 8 {
      lo := 0, hi := 18446744073709551615 }]), (3, [LeanSVM.Compiler.OptimizeProofs.SymFact.isAddOff 8 0 16,
      LeanSVM.Compiler.OptimizeProofs.SymFact.isConst 2 0, LeanSVM.Compiler.OptimizeProofs.SymFact.inRange 2 {
      lo := 0, hi := 0 }, LeanSVM.Compiler.OptimizeProofs.SymFact.isConst 2 0,
      LeanSVM.Compiler.OptimizeProofs.SymFact.inRange 2 {
      lo := 0, hi := 0 }]), (4, [LeanSVM.Compiler.OptimizeProofs.SymFact.isAddOff 8 0 16]), (13,
      [LeanSVM.Compiler.OptimizeProofs.SymFact.isAddOff 8 0 16]), (15,
      [LeanSVM.Compiler.OptimizeProofs.SymFact.isAddOff 8 0 16]), (16,
      [LeanSVM.Compiler.OptimizeProofs.SymFact.isAddOff 8 0 16]), (14,
      [LeanSVM.Compiler.OptimizeProofs.SymFact.isAlias 23 22,
      LeanSVM.Compiler.OptimizeProofs.SymFact.isAddOff 8 0 16])] [0, 1, 2, 5, 6, 7, 8, 11, 12, 9, 10, 3, 4, 13, 15,
      16, 14]), ({
      kind := LeanSVM.Compiler.OptPassKind.dce, before := {
        name := "LeanSVM.Svm.RealBytesChainProg.miniMatcherEntry", labelPrefix := "", isEntry := true,
        params := #[0], blocks := #[{
          id := 0, params := #[], stmts := #[.load (.b8) 1 0 0, .constImm 2 0, .cmp (.eq) 3 1 2],
          term := .brCmpImm (.ne) 1 0 1 #[] 2 #[] }, {
          id := 1, params := #[], stmts := #[.constImm 4 8, .binImm (.add64) 5 0 8, .load (.b8) 6 0 8,
          .constImm 7 16, .binImm (.add64) 8 0 16, .load (.b8) 9 0 16, .cmp (.eq) 12 6 2],
          term := .brCmpImm (.ne) 6 0 5 #[] 6 #[] }, {
          id := 2, params := #[], stmts := #[.constImm 31 1], term := .ret 31 }, {
          id := 3, params := #[10], stmts := #[], term := .jmp 13 #[10, 2] }, {
          id := 4, params := #[11], stmts := #[.store (.b8) 0 16 11, .constImm 20 0], term := .ret 20 }, {
          id := 5, params := #[], stmts := #[.constImm 13 1, .cmp (.eq) 14 6 13],
          term := .brCmpImm (.ne) 6 1 7 #[] 8 #[] }, {
          id := 6, params := #[], stmts := #[.constImm 18 4, .cmp (.ule) 19 9 18],
          term := .brCmpImm (.ugt) 9 4 11 #[] 12 #[] }, {
          id := 7, params := #[], stmts := #[.constImm 15 2], term := .ret 15 }, {
          id := 8, params := #[], stmts := #[.constImm 16 100, .cmp (.ule) 17 9 16],
          term := .brCmpImm (.ugt) 9 100 9 #[] 10 #[] }, {
          id := 9, params := #[], stmts := #[], term := .jmp 4 #[16] }, {
          id := 10, params := #[], stmts := #[], term := .jmp 4 #[9] }, {
          id := 11, params := #[], stmts := #[], term := .jmp 3 #[18] }, {
          id := 12, params := #[], stmts := #[], term := .jmp 3 #[9] }, {
          id := 13, params := #[21, 22], stmts := #[.constImm 24 0, .cmp (.eq) 25 21 24],
          term := .brCmpImm (.ne) 21 0 15 #[] 16 #[] }, {
          id := 14, params := #[23], stmts := #[.store (.b8) 0 16 22, .constImm 30 0], term := .ret 30 }, {
          id := 15, params := #[], stmts := #[.constImm 26 1, .binImm (.add64) 27 21 (-1), .constImm 28 10,
          .binImm (.add64) 29 22 10], term := .jmp 13 #[27, 29] }, {
          id := 16, params := #[], stmts := #[], term := .jmp 14 #[22] }], stackAllocBytes := 0, nextVReg := 32 },
          after := {
        name := "LeanSVM.Svm.RealBytesChainProg.miniMatcherEntry", labelPrefix := "", isEntry := true,
        params := #[0], blocks := #[{
          id := 0, params := #[], stmts := #[.load (.b8) 1 0 0, .constImm 2 0],
          term := .brCmpImm (.ne) 1 0 1 #[] 2 #[] }, {
          id := 1, params := #[], stmts := #[.load (.b8) 6 0 8, .load (.b8) 9 0 16],
          term := .brCmpImm (.ne) 6 0 5 #[] 6 #[] }, {
          id := 2, params := #[], stmts := #[.constImm 31 1], term := .ret 31 }, {
          id := 3, params := #[10], stmts := #[], term := .jmp 13 #[10, 2] }, {
          id := 4, params := #[11], stmts := #[.store (.b8) 0 16 11, .constImm 20 0], term := .ret 20 }, {
          id := 5, params := #[], stmts := #[], term := .brCmpImm (.ne) 6 1 7 #[] 8 #[] }, {
          id := 6, params := #[], stmts := #[.constImm 18 4], term := .brCmpImm (.ugt) 9 4 11 #[] 12 #[] }, {
          id := 7, params := #[], stmts := #[.constImm 15 2], term := .ret 15 }, {
          id := 8, params := #[], stmts := #[.constImm 16 100], term := .brCmpImm (.ugt) 9 100 9 #[] 10 #[] }, {
          id := 9, params := #[], stmts := #[], term := .jmp 4 #[16] }, {
          id := 10, params := #[], stmts := #[], term := .jmp 4 #[9] }, {
          id := 11, params := #[], stmts := #[], term := .jmp 3 #[18] }, {
          id := 12, params := #[], stmts := #[], term := .jmp 3 #[9] }, {
          id := 13, params := #[21, 22], stmts := #[], term := .brCmpImm (.ne) 21 0 15 #[] 16 #[] }, {
          id := 14, params := #[], stmts := #[.store (.b8) 0 16 22, .constImm 30 0], term := .ret 30 }, {
          id := 15, params := #[], stmts := #[.binImm (.add64) 27 21 (-1), .binImm (.add64) 29 22 10],
          term := .jmp 13 #[27, 29] }, {
          id := 16, params := #[], stmts := #[], term := .jmp 14 #[] }], stackAllocBytes := 0, nextVReg := 32 } },
          LeanSVM.Compiler.OptimizeProofs.OptStepCert.dce [0, 1, 2, 6, 9, 10, 11, 15, 16, 18, 20, 21, 22, 27, 29,
          30, 31]), ({
      kind := LeanSVM.Compiler.OptPassKind.cfgCleanup, before := {
        name := "LeanSVM.Svm.RealBytesChainProg.miniMatcherEntry", labelPrefix := "", isEntry := true,
        params := #[0], blocks := #[{
          id := 0, params := #[], stmts := #[.load (.b8) 1 0 0, .constImm 2 0],
          term := .brCmpImm (.ne) 1 0 1 #[] 2 #[] }, {
          id := 1, params := #[], stmts := #[.load (.b8) 6 0 8, .load (.b8) 9 0 16],
          term := .brCmpImm (.ne) 6 0 5 #[] 6 #[] }, {
          id := 2, params := #[], stmts := #[.constImm 31 1], term := .ret 31 }, {
          id := 3, params := #[10], stmts := #[], term := .jmp 13 #[10, 2] }, {
          id := 4, params := #[11], stmts := #[.store (.b8) 0 16 11, .constImm 20 0], term := .ret 20 }, {
          id := 5, params := #[], stmts := #[], term := .brCmpImm (.ne) 6 1 7 #[] 8 #[] }, {
          id := 6, params := #[], stmts := #[.constImm 18 4], term := .brCmpImm (.ugt) 9 4 11 #[] 12 #[] }, {
          id := 7, params := #[], stmts := #[.constImm 15 2], term := .ret 15 }, {
          id := 8, params := #[], stmts := #[.constImm 16 100], term := .brCmpImm (.ugt) 9 100 9 #[] 10 #[] }, {
          id := 9, params := #[], stmts := #[], term := .jmp 4 #[16] }, {
          id := 10, params := #[], stmts := #[], term := .jmp 4 #[9] }, {
          id := 11, params := #[], stmts := #[], term := .jmp 3 #[18] }, {
          id := 12, params := #[], stmts := #[], term := .jmp 3 #[9] }, {
          id := 13, params := #[21, 22], stmts := #[], term := .brCmpImm (.ne) 21 0 15 #[] 16 #[] }, {
          id := 14, params := #[], stmts := #[.store (.b8) 0 16 22, .constImm 30 0], term := .ret 30 }, {
          id := 15, params := #[], stmts := #[.binImm (.add64) 27 21 (-1), .binImm (.add64) 29 22 10],
          term := .jmp 13 #[27, 29] }, {
          id := 16, params := #[], stmts := #[], term := .jmp 14 #[] }], stackAllocBytes := 0, nextVReg := 32 },
          after := {
        name := "LeanSVM.Svm.RealBytesChainProg.miniMatcherEntry", labelPrefix := "", isEntry := true,
        params := #[0], blocks := #[{
          id := 0, params := #[], stmts := #[.load (.b8) 1 0 0, .constImm 2 0],
          term := .brCmpImm (.ne) 1 0 1 #[] 2 #[] }, {
          id := 1, params := #[], stmts := #[.load (.b8) 6 0 8, .load (.b8) 9 0 16],
          term := .brCmpImm (.ne) 6 0 5 #[] 6 #[] }, {
          id := 2, params := #[], stmts := #[.constImm 31 1], term := .ret 31 }, {
          id := 3, params := #[10], stmts := #[], term := .jmp 13 #[10, 2] }, {
          id := 4, params := #[11], stmts := #[.store (.b8) 0 16 11, .constImm 20 0], term := .ret 20 }, {
          id := 5, params := #[], stmts := #[], term := .brCmpImm (.ne) 6 1 7 #[] 8 #[] }, {
          id := 6, params := #[], stmts := #[.constImm 18 4], term := .brCmpImm (.ugt) 9 4 11 #[] 12 #[] }, {
          id := 7, params := #[], stmts := #[.constImm 15 2], term := .ret 15 }, {
          id := 8, params := #[], stmts := #[.constImm 16 100], term := .brCmpImm (.ugt) 9 100 9 #[] 10 #[] }, {
          id := 9, params := #[], stmts := #[], term := .jmp 4 #[16] }, {
          id := 10, params := #[], stmts := #[], term := .jmp 4 #[9] }, {
          id := 11, params := #[], stmts := #[], term := .jmp 3 #[18] }, {
          id := 12, params := #[], stmts := #[], term := .jmp 3 #[9] }, {
          id := 13, params := #[21, 22], stmts := #[], term := .brCmpImm (.ne) 21 0 15 #[] 14 #[] }, {
          id := 14, params := #[], stmts := #[.store (.b8) 0 16 22, .constImm 30 0], term := .ret 30 }, {
          id := 15, params := #[], stmts := #[.binImm (.add64) 27 21 (-1), .binImm (.add64) 29 22 10],
          term := .jmp 13 #[27, 29] }], stackAllocBytes := 0, nextVReg := 32 } },
          LeanSVM.Compiler.OptimizeProofs.OptStepCert.cfgCleanup [])], optHelpers := #[], helperTraces := [] }


end LeanSVM.Svm.RealBytesChainData
