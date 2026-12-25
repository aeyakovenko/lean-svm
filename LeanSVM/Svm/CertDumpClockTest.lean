/- Auto-generated facts-as-data `FullCursorReplayCertificate` for
   `LeanSVM.Svm.RealBytesChainProg.clockCertFixtureEntry`
   ELF size: 472 B, SHA-256: f6d75f2d77d602e0ab9197ff0e1a4be7ad14d41e7414f8a705797d3da13daacd -/
import LeanSVM.Svm.RealBytesChainProg
import LeanSVM.Compiler.StrictElfDischargeCursor
import LeanSVM.Compiler.MachineReplayFast
import LeanSVM.Verify.Hygiene

set_option autoImplicit false

namespace LeanSVM.Svm.CertDumpClockTest

open LeanSVM SBPF Verify Compiler LowerSource LowerSemantics LowerCertificate LowerProgramReplay
open LowerFactsReplay OptimizeReplay CertifiedEmission MachineReplay MachineReplayFast ElfReplay
open CertificateSHA256 CertificateSHA256Chunks LowerReachEndToEnd SpillReachability
open StrictElfDischargeCursor HostSafeCert

private def subCode : MonoCode → List Nat → MonoCode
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
    entry := `LeanSVM.Svm.RealBytesChainProg.clockCertFixtureEntry, decls := [{
      name := `LeanSVM.Svm.RealBytesChainProg.clockCertFixtureEntry, params := [0],
      body := .letBind 1 (.atom (.erased)) (.letBind 2 (.app `LeanSVM.rawLoadU64 [.var 0, .var 1]) (.cases 2 [(0,
      [3, 4], .letBind 5 (.atom (.lit (.uint64 0))) (.letBind 6 (.app `UInt64.decEq [.var 3, .var 5]) (.cases 6 [(0,
      [], .letBind 7 (.atom (.lit (.uint64 88))) (.letBind 8 (.app `UInt64.add [.var 0,
      .var 7]) (.letBind 9 (.app `LeanSVM.rawLoadU64 [.var 8, .var 4]) (.cases 9 [(0, [10, 11],
      .letBind 12 (.atom (.lit (.uint64 8))) (.letBind 13 (.app `UInt64.decLt [.var 10, .var 12]) (.cases 13 [(0,
      [], .letBind 14 (.atom (.lit (.uint64 40))) (.letBind 15 (.app `LeanSVM.rawStackAlloc [.var 14,
      .var 11]) (.cases 15 [(0, [16, 17],
      .letBind 18 (.externCall "sol_get_clock_sysvar" [.var 16]) (.letBind 18 (.ctor 0 [.var 18,
      .erased]) (.cases 18 [(0, [19, 20], .letBind 21 (.app `LeanSVM.rawLoadU64 [.var 16, .var 20]) (.cases 21 [(0,
      [22, 23], .letBind 24 (.atom (.lit (.uint64 96))) (.letBind 25 (.app `UInt64.add [.var 0,
      .var 24]) (.letBind 26 (.app `LeanSVM.rawStoreU64 [.var 25, .var 22, .var 23]) (.cases 26 [(0, [27, 28],
      .letBind 29 (.ctor 0 []) (.letBind 30 (.ctor 0 [.var 29, .var 28]) (.ret 30))), (1, [27, 28],
      .unreach)] none)))), (1, [22, 23], .unreach)] none)), (1, [19, 20], .letBind 21 (.ctor 1 [.var 19,
      .var 20]) (.ret 21))] none))), (1, [16, 17], .unreach)] none))), (1, [],
      .letBind 14 (.atom (.lit (.uint64 2))) (.letBind 15 (.ctor 1 [.var 14, .var 11]) (.ret 15)))] none))), (1,
      [10, 11], .unreach)] none)))), (1, [], .letBind 7 (.atom (.lit (.uint64 1))) (.letBind 8 (.ctor 1 [.var 7,
      .var 4]) (.ret 8)))] none))), (1, [3, 4], .unreach)] none)) }] }

def monoRodata : MonoRodata :=
  []

def rawProg : Program :=
{
  entry :=
    {
      name := "LeanSVM.Svm.RealBytesChainProg.clockCertFixtureEntry", labelPrefix := "", isEntry := true,
      params := #[0], blocks := #[{
        id := 0, params := #[], stmts := #[.load (.b8) 1 0 0, .constImm 2 0, .cmp (.eq) 3 1 2],
        term := .brCmpImm (.eq) 3 0 1 #[] 2 #[] }, {
        id := 1, params := #[], stmts := #[.constImm 4 88, .binOp (.add64) 5 0 4, .load (.b8) 6 5 0, .constImm 7 8,
        .cmp (.ult) 8 6 7], term := .brCmpImm (.eq) 8 0 3 #[] 4 #[] }, {
        id := 2, params := #[], stmts := #[.constImm 17 1], term := .ret 17 }, {
        id := 3, params := #[], stmts := #[.constImm 9 40, .stackAddr 10 (-40),
        .syscall (some 11) "sol_get_clock_sysvar" #[10], .load (.b8) 12 10 0, .constImm 13 96,
        .binOp (.add64) 14 0 13, .store (.b8) 14 0 12, .constImm 15 0], term := .ret 15 }, {
        id := 4, params := #[], stmts := #[.constImm 16 2], term := .ret 16 }], stackAllocBytes := 40,
        nextVReg := 18 },
  helpers :=
    #[],
  rodata :=
    ByteArray.mk #[],
  rodataTables :=
    #[]
}

def optProg : Program :=
{
  entry :=
    {
      name := "LeanSVM.Svm.RealBytesChainProg.clockCertFixtureEntry", labelPrefix := "", isEntry := true,
      params := #[0], blocks := #[{
        id := 0, params := #[], stmts := #[.load (.b8) 1 0 0], term := .brCmpImm (.ne) 1 0 1 #[] 2 #[] }, {
        id := 1, params := #[], stmts := #[.load (.b8) 6 0 88], term := .brCmpImm (.uge) 6 8 3 #[] 4 #[] }, {
        id := 2, params := #[], stmts := #[.constImm 17 1], term := .ret 17 }, {
        id := 3, params := #[], stmts := #[.stackAddr 10 (-40), .syscall (some 11) "sol_get_clock_sysvar" #[10],
        .loadStack (.b8) 12 (-40), .store (.b8) 0 96 12, .constImm 15 0], term := .ret 15 }, {
        id := 4, params := #[], stmts := #[.constImm 16 2], term := .ret 16 }], stackAllocBytes := 40,
        nextVReg := 18 },
  helpers :=
    #[],
  rodata :=
    ByteArray.mk #[],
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
  .erased), (2, .ctorTag 0 [.reg 1, .erased]), (1, .erased), (0, .reg 0)], [], some 0, .control, [6, 31],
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
  .control, [13, 28], .direct (none)⟩,
  ⟨13, (subCode (monoProg.decls[0]!).body [0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1]), ⟨none, 3, 0⟩, [(13, .reg 8),
  (12, .reg 7), (10, .reg 6), (11, .erased), (9, .ctorTag 0 [.reg 6, .erased]), (8, .reg 5), (7, .reg 4), (6,
  .reg 3), (5, .reg 2), (3, .reg 1), (4, .erased), (2, .ctorTag 0 [.reg 1, .erased]), (1, .erased), (0, .reg 0)],
  [], some 0, .val, [14], .direct (none)⟩,
  ⟨14, (subCode (monoProg.decls[0]!).body [0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0]), ⟨none, 3, 1⟩, [(14, .reg 9),
  (13, .reg 8), (12, .reg 7), (10, .reg 6), (11, .erased), (9, .ctorTag 0 [.reg 6, .erased]), (8, .reg 5), (7,
  .reg 4), (6, .reg 3), (5, .reg 2), (3, .reg 1), (4, .erased), (2, .ctorTag 0 [.reg 1, .erased]), (1, .erased), (0,
  .reg 0)], [], some 0, .mem, [15], .direct (none)⟩,
  ⟨15, (subCode (monoProg.decls[0]!).body [0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0]), ⟨none, 3, 2⟩, [(15,
  .ctorTag 0 [.reg 10, .erased]), (14, .reg 9), (13, .reg 8), (12, .reg 7), (10, .reg 6), (11, .erased), (9,
  .ctorTag 0 [.reg 6, .erased]), (8, .reg 5), (7, .reg 4), (6, .reg 3), (5, .reg 2), (3, .reg 1), (4, .erased), (2,
  .ctorTag 0 [.reg 1, .erased]), (1, .erased), (0, .reg 0)], [], some 0, .control, [16], .direct (none)⟩,
  ⟨16, (subCode (monoProg.decls[0]!).body [0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1]), ⟨none, 3, 2⟩, [(16,
  .reg 10), (17, .erased), (15, .ctorTag 0 [.reg 10, .erased]), (14, .reg 9), (13, .reg 8), (12, .reg 7), (10,
  .reg 6), (11, .erased), (9, .ctorTag 0 [.reg 6, .erased]), (8, .reg 5), (7, .reg 4), (6, .reg 3), (5, .reg 2), (3,
  .reg 1), (4, .erased), (2, .ctorTag 0 [.reg 1, .erased]), (1, .erased), (0, .reg 0)], [], some 0, .syscall, [17],
  .direct (none)⟩,
  ⟨17, (subCode (monoProg.decls[0]!).body [0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0]), ⟨none, 3, 3⟩, [(18,
  .reg 11), (16, .reg 10), (17, .erased), (15, .ctorTag 0 [.reg 10, .erased]), (14, .reg 9), (13, .reg 8), (12,
  .reg 7), (10, .reg 6), (11, .erased), (9, .ctorTag 0 [.reg 6, .erased]), (8, .reg 5), (7, .reg 4), (6, .reg 3),
  (5, .reg 2), (3, .reg 1), (4, .erased), (2, .ctorTag 0 [.reg 1, .erased]), (1, .erased), (0, .reg 0)], [], some 0,
  .layout, [18], .direct (none)⟩,
  ⟨18, (subCode (monoProg.decls[0]!).body [0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0]), ⟨none, 3, 3⟩,
  [(18, .ctorTag 0 [.reg 11, .erased]), (16, .reg 10), (17, .erased), (15, .ctorTag 0 [.reg 10, .erased]), (14,
  .reg 9), (13, .reg 8), (12, .reg 7), (10, .reg 6), (11, .erased), (9, .ctorTag 0 [.reg 6, .erased]), (8, .reg 5),
  (7, .reg 4), (6, .reg 3), (5, .reg 2), (3, .reg 1), (4, .erased), (2, .ctorTag 0 [.reg 1, .erased]), (1, .erased),
  (0, .reg 0)], [], some 0, .control, [19], .direct (none)⟩,
  ⟨19, (subCode (monoProg.decls[0]!).body [0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1]), ⟨none, 3, 3⟩,
  [(19, .reg 11), (20, .erased), (18, .ctorTag 0 [.reg 11, .erased]), (16, .reg 10), (17, .erased), (15,
  .ctorTag 0 [.reg 10, .erased]), (14, .reg 9), (13, .reg 8), (12, .reg 7), (10, .reg 6), (11, .erased), (9,
  .ctorTag 0 [.reg 6, .erased]), (8, .reg 5), (7, .reg 4), (6, .reg 3), (5, .reg 2), (3, .reg 1), (4, .erased), (2,
  .ctorTag 0 [.reg 1, .erased]), (1, .erased), (0, .reg 0)], [], some 0, .mem, [20], .direct (none)⟩,
  ⟨20, (subCode (monoProg.decls[0]!).body [0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0]), ⟨none, 3,
  4⟩, [(21, .ctorTag 0 [.reg 12, .erased]), (19, .reg 11), (20, .erased), (18, .ctorTag 0 [.reg 11, .erased]), (16,
  .reg 10), (17, .erased), (15, .ctorTag 0 [.reg 10, .erased]), (14, .reg 9), (13, .reg 8), (12, .reg 7), (10,
  .reg 6), (11, .erased), (9, .ctorTag 0 [.reg 6, .erased]), (8, .reg 5), (7, .reg 4), (6, .reg 3), (5, .reg 2), (3,
  .reg 1), (4, .erased), (2, .ctorTag 0 [.reg 1, .erased]), (1, .erased), (0, .reg 0)], [], some 0, .control, [21],
  .direct (none)⟩,
  ⟨21, (subCode (monoProg.decls[0]!).body [0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1]), ⟨none,
  3, 4⟩, [(22, .reg 12), (23, .erased), (21, .ctorTag 0 [.reg 12, .erased]), (19, .reg 11), (20, .erased), (18,
  .ctorTag 0 [.reg 11, .erased]), (16, .reg 10), (17, .erased), (15, .ctorTag 0 [.reg 10, .erased]), (14, .reg 9),
  (13, .reg 8), (12, .reg 7), (10, .reg 6), (11, .erased), (9, .ctorTag 0 [.reg 6, .erased]), (8, .reg 5), (7,
  .reg 4), (6, .reg 3), (5, .reg 2), (3, .reg 1), (4, .erased), (2, .ctorTag 0 [.reg 1, .erased]), (1, .erased), (0,
  .reg 0)], [], some 0, .val, [22], .direct (none)⟩,
  ⟨22, (subCode (monoProg.decls[0]!).body [0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0]),
  ⟨none, 3, 5⟩, [(24, .reg 13), (22, .reg 12), (23, .erased), (21, .ctorTag 0 [.reg 12, .erased]), (19, .reg 11),
  (20, .erased), (18, .ctorTag 0 [.reg 11, .erased]), (16, .reg 10), (17, .erased), (15, .ctorTag 0 [.reg 10,
  .erased]), (14, .reg 9), (13, .reg 8), (12, .reg 7), (10, .reg 6), (11, .erased), (9, .ctorTag 0 [.reg 6,
  .erased]), (8, .reg 5), (7, .reg 4), (6, .reg 3), (5, .reg 2), (3, .reg 1), (4, .erased), (2, .ctorTag 0 [.reg 1,
  .erased]), (1, .erased), (0, .reg 0)], [], some 0, .scalar, [23], .direct (none)⟩,
  ⟨23, (subCode (monoProg.decls[0]!).body [0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0]),
  ⟨none, 3, 6⟩, [(25, .reg 14), (24, .reg 13), (22, .reg 12), (23, .erased), (21, .ctorTag 0 [.reg 12, .erased]),
  (19, .reg 11), (20, .erased), (18, .ctorTag 0 [.reg 11, .erased]), (16, .reg 10), (17, .erased), (15,
  .ctorTag 0 [.reg 10, .erased]), (14, .reg 9), (13, .reg 8), (12, .reg 7), (10, .reg 6), (11, .erased), (9,
  .ctorTag 0 [.reg 6, .erased]), (8, .reg 5), (7, .reg 4), (6, .reg 3), (5, .reg 2), (3, .reg 1), (4, .erased), (2,
  .ctorTag 0 [.reg 1, .erased]), (1, .erased), (0, .reg 0)], [], some 0, .mem, [24], .direct (none)⟩,
  ⟨24, (subCode (monoProg.decls[0]!).body [0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0]),
  ⟨none, 3, 7⟩, [(26, .ctorTag 0 [.erased, .erased]), (25, .reg 14), (24, .reg 13), (22, .reg 12), (23, .erased),
  (21, .ctorTag 0 [.reg 12, .erased]), (19, .reg 11), (20, .erased), (18, .ctorTag 0 [.reg 11, .erased]), (16,
  .reg 10), (17, .erased), (15, .ctorTag 0 [.reg 10, .erased]), (14, .reg 9), (13, .reg 8), (12, .reg 7), (10,
  .reg 6), (11, .erased), (9, .ctorTag 0 [.reg 6, .erased]), (8, .reg 5), (7, .reg 4), (6, .reg 3), (5, .reg 2), (3,
  .reg 1), (4, .erased), (2, .ctorTag 0 [.reg 1, .erased]), (1, .erased), (0, .reg 0)], [], some 0, .control, [25],
  .direct (none)⟩,
  ⟨25, (subCode (monoProg.decls[0]!).body [0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0,
  1]), ⟨none, 3, 7⟩, [(27, .erased), (28, .erased), (26, .ctorTag 0 [.erased, .erased]), (25, .reg 14), (24,
  .reg 13), (22, .reg 12), (23, .erased), (21, .ctorTag 0 [.reg 12, .erased]), (19, .reg 11), (20, .erased), (18,
  .ctorTag 0 [.reg 11, .erased]), (16, .reg 10), (17, .erased), (15, .ctorTag 0 [.reg 10, .erased]), (14, .reg 9),
  (13, .reg 8), (12, .reg 7), (10, .reg 6), (11, .erased), (9, .ctorTag 0 [.reg 6, .erased]), (8, .reg 5), (7,
  .reg 4), (6, .reg 3), (5, .reg 2), (3, .reg 1), (4, .erased), (2, .ctorTag 0 [.reg 1, .erased]), (1, .erased), (0,
  .reg 0)], [], some 0, .layout, [26], .direct (none)⟩,
  ⟨26, (subCode (monoProg.decls[0]!).body [0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0,
  1, 0]), ⟨none, 3, 7⟩, [(29, .ctorTag 0 []), (27, .erased), (28, .erased), (26, .ctorTag 0 [.erased, .erased]),
  (25, .reg 14), (24, .reg 13), (22, .reg 12), (23, .erased), (21, .ctorTag 0 [.reg 12, .erased]), (19, .reg 11),
  (20, .erased), (18, .ctorTag 0 [.reg 11, .erased]), (16, .reg 10), (17, .erased), (15, .ctorTag 0 [.reg 10,
  .erased]), (14, .reg 9), (13, .reg 8), (12, .reg 7), (10, .reg 6), (11, .erased), (9, .ctorTag 0 [.reg 6,
  .erased]), (8, .reg 5), (7, .reg 4), (6, .reg 3), (5, .reg 2), (3, .reg 1), (4, .erased), (2, .ctorTag 0 [.reg 1,
  .erased]), (1, .erased), (0, .reg 0)], [], some 0, .layout, [27], .direct (none)⟩,
  ⟨27, (subCode (monoProg.decls[0]!).body [0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0,
  1, 0, 0]), ⟨none, 3, 7⟩, [(30, .ctorTag 0 [.ctorTag 0 [], .erased]), (29, .ctorTag 0 []), (27, .erased), (28,
  .erased), (26, .ctorTag 0 [.erased, .erased]), (25, .reg 14), (24, .reg 13), (22, .reg 12), (23, .erased), (21,
  .ctorTag 0 [.reg 12, .erased]), (19, .reg 11), (20, .erased), (18, .ctorTag 0 [.reg 11, .erased]), (16, .reg 10),
  (17, .erased), (15, .ctorTag 0 [.reg 10, .erased]), (14, .reg 9), (13, .reg 8), (12, .reg 7), (10, .reg 6), (11,
  .erased), (9, .ctorTag 0 [.reg 6, .erased]), (8, .reg 5), (7, .reg 4), (6, .reg 3), (5, .reg 2), (3, .reg 1), (4,
  .erased), (2, .ctorTag 0 [.reg 1, .erased]), (1, .erased), (0, .reg 0)], [], some 0, .ret, [], .direct (none)⟩,
  ⟨28, (subCode (monoProg.decls[0]!).body [0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 2]), ⟨none, 4, 0⟩, [(13, .reg 8),
  (12, .reg 7), (10, .reg 6), (11, .erased), (9, .ctorTag 0 [.reg 6, .erased]), (8, .reg 5), (7, .reg 4), (6,
  .reg 3), (5, .reg 2), (3, .reg 1), (4, .erased), (2, .ctorTag 0 [.reg 1, .erased]), (1, .erased), (0, .reg 0)],
  [], some 0, .val, [29], .direct (none)⟩,
  ⟨29, (subCode (monoProg.decls[0]!).body [0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 2, 0]), ⟨none, 4, 0⟩, [(14,
  .constScalar 2), (13, .reg 8), (12, .reg 7), (10, .reg 6), (11, .erased), (9, .ctorTag 0 [.reg 6, .erased]), (8,
  .reg 5), (7, .reg 4), (6, .reg 3), (5, .reg 2), (3, .reg 1), (4, .erased), (2, .ctorTag 0 [.reg 1, .erased]), (1,
  .erased), (0, .reg 0)], [], some 0, .layout, [30], .direct (none)⟩,
  ⟨30, (subCode (monoProg.decls[0]!).body [0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 2, 0, 0]), ⟨none, 4, 0⟩, [(15,
  .ctorTag 1 [.constScalar 2, .erased]), (14, .constScalar 2), (13, .reg 8), (12, .reg 7), (10, .reg 6), (11,
  .erased), (9, .ctorTag 0 [.reg 6, .erased]), (8, .reg 5), (7, .reg 4), (6, .reg 3), (5, .reg 2), (3, .reg 1), (4,
  .erased), (2, .ctorTag 0 [.reg 1, .erased]), (1, .erased), (0, .reg 0)], [], some 0, .ret, [], .direct (none)⟩,
  ⟨31, (subCode (monoProg.decls[0]!).body [0, 0, 1, 0, 0, 2]), ⟨none, 2, 0⟩, [(6, .reg 3), (5, .reg 2), (3, .reg 1),
  (4, .erased), (2, .ctorTag 0 [.reg 1, .erased]), (1, .erased), (0, .reg 0)], [], some 0, .val, [32],
  .direct (none)⟩,
  ⟨32, (subCode (monoProg.decls[0]!).body [0, 0, 1, 0, 0, 2, 0]), ⟨none, 2, 0⟩, [(7, .constScalar 1), (6, .reg 3),
  (5, .reg 2), (3, .reg 1), (4, .erased), (2, .ctorTag 0 [.reg 1, .erased]), (1, .erased), (0, .reg 0)], [], some 0,
  .layout, [33], .direct (none)⟩,
  ⟨33, (subCode (monoProg.decls[0]!).body [0, 0, 1, 0, 0, 2, 0, 0]), ⟨none, 2, 0⟩, [(8, .ctorTag 1 [.constScalar 1,
  .erased]), (7, .constScalar 1), (6, .reg 3), (5, .reg 2), (3, .reg 1), (4, .erased), (2, .ctorTag 0 [.reg 1,
  .erased]), (1, .erased), (0, .reg 0)], [], some 0, .ret, [], .direct (none)⟩
], 0, #[]⟩

-- Precomputed facts-as-data (ZERO `computeRegFacts` / `computeNarrowFacts` in kernel)
def regFactsCert : LowerRegFacts.RegFactsCert :=
  [(("LeanSVM.Svm.RealBytesChainProg.clockCertFixtureEntry", 0), []),
  (("LeanSVM.Svm.RealBytesChainProg.clockCertFixtureEntry", 1), [.eqImm 2 0, .isBit 2, .isBit 3, .eqImm 3 0]),
  (("LeanSVM.Svm.RealBytesChainProg.clockCertFixtureEntry", 2), [.eqImm 2 0, .isBit 2, .isBit 3, .neZero 3]),
  (("LeanSVM.Svm.RealBytesChainProg.clockCertFixtureEntry", 3), [.eqImm 2 0, .isBit 2, .isBit 3, .eqImm 3 0,
  .eqImm 4 88, .eqImm 7 8, .isBit 8, .eqImm 8 0]), (("LeanSVM.Svm.RealBytesChainProg.clockCertFixtureEntry", 4),
  [.eqImm 2 0, .isBit 2, .isBit 3, .eqImm 3 0, .eqImm 4 88, .eqImm 7 8, .isBit 8, .neZero 8])]

def narrowFactsCert : LowerNarrowMask.NarrowFactsCert :=
  [(("LeanSVM.Svm.RealBytesChainProg.clockCertFixtureEntry", 1), [.reg (.eqImm 2 0), .reg (.isBit 2),
  .reg (.isBit 3), .reg (.eqImm 3 0)]), (("LeanSVM.Svm.RealBytesChainProg.clockCertFixtureEntry", 2),
  [.reg (.eqImm 2 0), .reg (.isBit 2), .reg (.isBit 3), .reg (.neZero 3), .reg (.eqImm 3 1)]),
  (("LeanSVM.Svm.RealBytesChainProg.clockCertFixtureEntry", 3), [.reg (.eqImm 2 0), .reg (.isBit 2),
  .reg (.isBit 3), .reg (.eqImm 3 0), .reg (.eqImm 4 88), .reg (.eqImm 7 8), .reg (.isBit 8), .reg (.eqImm 8 0)]),
  (("LeanSVM.Svm.RealBytesChainProg.clockCertFixtureEntry", 4), [.reg (.eqImm 2 0), .reg (.isBit 2),
  .reg (.isBit 3), .reg (.eqImm 3 0), .reg (.eqImm 4 88), .reg (.eqImm 7 8), .reg (.isBit 8), .reg (.neZero 8),
  .reg (.eqImm 8 1)])]

def optCert : OptimizeProofs.OptProgramCert :=
  {
    entryTrace := [({
      kind := LeanSVM.Compiler.OptPassKind.forwardOpt, before := {
        name := "LeanSVM.Svm.RealBytesChainProg.clockCertFixtureEntry", labelPrefix := "", isEntry := true,
        params := #[0], blocks := #[{
          id := 0, params := #[], stmts := #[.load (.b8) 1 0 0, .constImm 2 0, .cmp (.eq) 3 1 2],
          term := .brCmpImm (.eq) 3 0 1 #[] 2 #[] }, {
          id := 1, params := #[], stmts := #[.constImm 4 88, .binOp (.add64) 5 0 4, .load (.b8) 6 5 0,
          .constImm 7 8, .cmp (.ult) 8 6 7], term := .brCmpImm (.eq) 8 0 3 #[] 4 #[] }, {
          id := 2, params := #[], stmts := #[.constImm 17 1], term := .ret 17 }, {
          id := 3, params := #[], stmts := #[.constImm 9 40, .stackAddr 10 (-40),
          .syscall (some 11) "sol_get_clock_sysvar" #[10], .load (.b8) 12 10 0, .constImm 13 96,
          .binOp (.add64) 14 0 13, .store (.b8) 14 0 12, .constImm 15 0], term := .ret 15 }, {
          id := 4, params := #[], stmts := #[.constImm 16 2], term := .ret 16 }], stackAllocBytes := 40,
          nextVReg := 18 }, after := {
        name := "LeanSVM.Svm.RealBytesChainProg.clockCertFixtureEntry", labelPrefix := "", isEntry := true,
        params := #[0], blocks := #[{
          id := 0, params := #[], stmts := #[.load (.b8) 1 0 0, .constImm 2 0, .cmp (.eq) 3 1 2],
          term := .brCmpImm (.ne) 1 0 1 #[] 2 #[] }, {
          id := 1, params := #[], stmts := #[.constImm 4 88, .binImm (.add64) 5 0 88, .load (.b8) 6 0 88,
          .constImm 7 8, .cmp (.ult) 8 6 7], term := .brCmpImm (.uge) 6 8 3 #[] 4 #[] }, {
          id := 2, params := #[], stmts := #[.constImm 17 1], term := .ret 17 }, {
          id := 3, params := #[], stmts := #[.constImm 9 40, .stackAddr 10 (-40),
          .syscall (some 11) "sol_get_clock_sysvar" #[10], .loadStack (.b8) 12 (-40), .constImm 13 96,
          .binImm (.add64) 14 0 96, .store (.b8) 0 96 12, .constImm 15 0], term := .ret 15 }, {
          id := 4, params := #[], stmts := #[.constImm 16 2], term := .ret 16 }], stackAllocBytes := 40,
          nextVReg := 18 } }, LeanSVM.Compiler.OptimizeProofs.OptStepCert.forwardOpt [(0, []), (1, []), (2, []), (3,
          []), (4, [])] [0, 1, 2, 3, 4]), ({
      kind := LeanSVM.Compiler.OptPassKind.dce, before := {
        name := "LeanSVM.Svm.RealBytesChainProg.clockCertFixtureEntry", labelPrefix := "", isEntry := true,
        params := #[0], blocks := #[{
          id := 0, params := #[], stmts := #[.load (.b8) 1 0 0, .constImm 2 0, .cmp (.eq) 3 1 2],
          term := .brCmpImm (.ne) 1 0 1 #[] 2 #[] }, {
          id := 1, params := #[], stmts := #[.constImm 4 88, .binImm (.add64) 5 0 88, .load (.b8) 6 0 88,
          .constImm 7 8, .cmp (.ult) 8 6 7], term := .brCmpImm (.uge) 6 8 3 #[] 4 #[] }, {
          id := 2, params := #[], stmts := #[.constImm 17 1], term := .ret 17 }, {
          id := 3, params := #[], stmts := #[.constImm 9 40, .stackAddr 10 (-40),
          .syscall (some 11) "sol_get_clock_sysvar" #[10], .loadStack (.b8) 12 (-40), .constImm 13 96,
          .binImm (.add64) 14 0 96, .store (.b8) 0 96 12, .constImm 15 0], term := .ret 15 }, {
          id := 4, params := #[], stmts := #[.constImm 16 2], term := .ret 16 }], stackAllocBytes := 40,
          nextVReg := 18 }, after := {
        name := "LeanSVM.Svm.RealBytesChainProg.clockCertFixtureEntry", labelPrefix := "", isEntry := true,
        params := #[0], blocks := #[{
          id := 0, params := #[], stmts := #[.load (.b8) 1 0 0], term := .brCmpImm (.ne) 1 0 1 #[] 2 #[] }, {
          id := 1, params := #[], stmts := #[.load (.b8) 6 0 88], term := .brCmpImm (.uge) 6 8 3 #[] 4 #[] }, {
          id := 2, params := #[], stmts := #[.constImm 17 1], term := .ret 17 }, {
          id := 3, params := #[], stmts := #[.stackAddr 10 (-40), .syscall (some 11) "sol_get_clock_sysvar" #[10],
          .loadStack (.b8) 12 (-40), .store (.b8) 0 96 12, .constImm 15 0], term := .ret 15 }, {
          id := 4, params := #[], stmts := #[.constImm 16 2], term := .ret 16 }], stackAllocBytes := 40,
          nextVReg := 18 } }, LeanSVM.Compiler.OptimizeProofs.OptStepCert.dce [16, 0, 17, 1, 6, 10, 12, 15])],
          optHelpers := #[], helperTraces := [] }

def entryCertSpec : FuncCertSpec :=
{
  func :=
    {
      name := "LeanSVM.Svm.RealBytesChainProg.clockCertFixtureEntry", labelPrefix := "", isEntry := true,
      params := #[0], blocks := #[{
        id := 0, params := #[], stmts := #[.load (.b8) 1 0 0], term := .brCmpImm (.ne) 1 0 1 #[] 2 #[] }, {
        id := 1, params := #[], stmts := #[.load (.b8) 6 0 88], term := .brCmpImm (.uge) 6 8 3 #[] 4 #[] }, {
        id := 2, params := #[], stmts := #[.constImm 17 1], term := .ret 17 }, {
        id := 3, params := #[], stmts := #[.stackAddr 10 (-40), .syscall (some 11) "sol_get_clock_sysvar" #[10],
        .loadStack (.b8) 12 (-40), .store (.b8) 0 96 12, .constImm 15 0], term := .ret 15 }, {
        id := 4, params := #[], stmts := #[.constImm 16 2], term := .ret 16 }], stackAllocBytes := 40,
        nextVReg := 18 },
  locs :=
    [(16, .imm 2), (0, .reg {
      idx := 6 }), (17, .imm 1), (1, .reg {
      idx := 1 }), (6, .reg {
      idx := 1 }), (10, .reg {
      idx := 1 }), (11, .reg {
      idx := 1 }), (12, .reg {
      idx := 1 }), (15, .imm 0)],
  orderedBlocks :=
    #[{
      id := 0, params := #[], stmts := #[.load (.b8) 1 0 0], term := .brCmpImm (.ne) 1 0 1 #[] 2 #[] }, {
      id := 1, params := #[], stmts := #[.load (.b8) 6 0 88], term := .brCmpImm (.uge) 6 8 3 #[] 4 #[] }, {
      id := 3, params := #[], stmts := #[.stackAddr 10 (-40), .syscall (some 11) "sol_get_clock_sysvar" #[10],
      .loadStack (.b8) 12 (-40), .store (.b8) 0 96 12, .constImm 15 0], term := .ret 15 }, {
      id := 4, params := #[], stmts := #[.constImm 16 2], term := .ret 16 }, {
      id := 2, params := #[], stmts := #[.constImm 17 1], term := .ret 17 }],
  totalStackBytes := 40,
  spillCount := 0,
  usesScratch := false,
  inCert :=
    [(0, []), (1, [0]), (3, [0]), (4, []), (2, [])],
  outCert :=
    [(0, [0]), (1, [0]), (3, []), (4, []), (2, [])]
}

def helperCertSpecs : List FuncCertSpec :=
  []

def wholeInsns : Array Insn :=
  #[.label "entrypoint", .alu64Reg (.mov) {
    idx := 6 } {
    idx := 1 }, .ldx (.b8) {
    idx := 1 } {
    idx := 6 } 0, .jccImm (.eq) {
    idx := 1 } 0 "bb2", .label "bb1", .ldx (.b8) {
    idx := 1 } {
    idx := 6 } 88, .jccImm (.lt) {
    idx := 1 } 8 "bb4", .label "bb3", .alu64Reg (.mov) {
    idx := 1 } {
    idx := 10 }, .alu64Imm (.add) {
    idx := 1 } (-40), .callSyscall "sol_get_clock_sysvar", .alu64Reg (.mov) {
    idx := 1 } {
    idx := 0 }, .ldx (.b8) {
    idx := 1 } {
    idx := 10 } (-40), .stx (.b8) {
    idx := 6 } {
    idx := 1 } 96, .alu64Imm (.mov) {
    idx := 0 } 0, .exit, .label "bb4", .alu64Imm (.mov) {
    idx := 0 } 2, .exit, .label "bb2", .alu64Imm (.mov) {
    idx := 0 } 1, .exit]

def cursorBundle : CursorReplayBundle :=
  {
    frame := {
      maxDepth := 0, maxFrameBytes := 4096, entryRank := 0, helperRanks := [] }, alloc := {
      nodes := #[{
        delta := 0, retDelta? := none }, {
        delta := 0, retDelta? := none }, {
        delta := 0, retDelta? := none }, {
        delta := 0, retDelta? := none }, {
        delta := 0, retDelta? := none }, {
        delta := 0, retDelta? := none }, {
        delta := 0, retDelta? := none }, {
        delta := 0, retDelta? := none }, {
        delta := 0, retDelta? := none }, {
        delta := 0, retDelta? := none }, {
        delta := 0, retDelta? := none }, {
        delta := 0, retDelta? := none }, {
        delta := 0, retDelta? := none }, {
        delta := 0, retDelta? := none }, {
        delta := 0, retDelta? := none }, {
        delta := 18446744073709551576, retDelta? := none }, {
        delta := 18446744073709551576, retDelta? := none }, {
        delta := 18446744073709551576, retDelta? := none }, {
        delta := 18446744073709551576, retDelta? := none }, {
        delta := 18446744073709551576, retDelta? := none }, {
        delta := 18446744073709551576, retDelta? := none }, {
        delta := 18446744073709551576, retDelta? := none }, {
        delta := 18446744073709551576, retDelta? := none }, {
        delta := 18446744073709551576, retDelta? := none }, {
        delta := 18446744073709551576, retDelta? := none }, {
        delta := 18446744073709551576, retDelta? := none }, {
        delta := 18446744073709551576, retDelta? := none }, {
        delta := 18446744073709551576, retDelta? := none }, {
        delta := 0, retDelta? := none }, {
        delta := 0, retDelta? := none }, {
        delta := 0, retDelta? := none }, {
        delta := 0, retDelta? := none }, {
        delta := 0, retDelta? := none }, {
        delta := 0, retDelta? := none }], constU64 := [(4, 5, 0), (5, 5, 0), (7, 7, 88), (8, 7, 88), (9, 7, 88),
        (11, 12, 8), (12, 12, 8), (14, 14, 40), (15, 14, 40), (22, 24, 96), (23, 24, 96), (24, 24, 96), (29, 14, 2),
        (30, 14, 2), (32, 7, 1), (33, 7, 1)] }, clock := {
      buf1Off := -56, buf2Off := -96, maxSrcBump := 40, minSpillBase := 4096 }, loads := {
      allowedLoadNodes := [1, 8], allowedShaNodes := [], extraSyscallSyms := [], allowedStackLoadNodes := [19],
      allowedStackShaNodes := [] } }

def spillCert : SpillProgCert :=
  {
    frameLo := 8589934592, entry := {
      blocks := [(0, {
        entries := [(0, .inputPtr 0 0)], affRels := [], stackSlots := [], boxSlots := [] }), (1, {
        entries := [(1, .accCount), (0, .inputPtr 0 0)], affRels := [], stackSlots := [], boxSlots := [] }), (2, {
        entries := [(1, .accCount), (0, .inputPtr 0 0)], affRels := [], stackSlots := [], boxSlots := [] }), (3, {
        entries := [(6, .range 8 18446744073709551615), (1, .accCount), (0, .inputPtr 0 0)], affRels := [],
        stackSlots := [], boxSlots := [] }), (4, {
        entries := [(6, .range 0 7), (1, .accCount), (0, .inputPtr 0 0)], affRels := [], stackSlots := [],
        boxSlots := [] })], summary := {
        calleeParams := #[0], calleeEntry := {
          entries := [(0, .inputPtr 0 0)], affRels := [], stackSlots := [], boxSlots := [] },
          calleeRetVal := .range 0 2, calleeInit := [], calleeWrites := [], entryClean := false,
          preservesAccClean := false }, writtenBlocks := [], calleeWritesEq0 := [], calleeWritesNe0 := [],
          nonDupParamsEq0 := [], acc0NonDupEq0 := false, boxWrittenBlocks := [], calleeBoxWrites := [],
          calleeBoxWritesEq0 := [], calleeBoxWritesNe0 := [] }, helpers := [], useAccWalk := true }

def checkedRegFacts : CheckedRegFacts rawProg :=
  CheckedRegFacts.ofParts rawProg regFactsCert (by decide +kernel) (by decide +kernel)
    [] rfl

def checkedNarrowFacts : CheckedNarrowFacts rawProg :=
  CheckedNarrowFacts.ofParts rawProg narrowFactsCert (by decide +kernel) (by decide +kernel)
    [] rfl

def lowerReplay : LowerProgramReplay .cursorScratch :=
  ⟨monoProg, monoRodata, rawProg, lowerCert, checkedRegFacts, checkedNarrowFacts,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel,
   ⟨none, by decide +kernel⟩,
   [], rfl, by decide +kernel⟩

def optReplay : OptProgramReplay :=
  ⟨rawProg, optProg, optCert,
   FunctionOptReplay.ofTrace rawProg.entry optProg.entry optCert.entryTrace
     (by decide +kernel) (by decide +kernel),
   [],
   rfl, rfl, rfl, rfl, rfl, rfl, by decide +kernel, rfl⟩

def machReplay : MachineReplay :=
  ⟨optProg, wholeInsns,
   entryCertSpec.toFunctionReplay optProg wholeInsns optProg.entry 0 (by decide +kernel),
   [],
   by decide +kernel, rfl, rfl, rfl, rfl, rfl, rfl, trivial,
   by simp only [certifiedInsns, FuncCertSpec.toFunctionReplay,
        MachineReplayFast.mkFunctionReplayOfFast,
        show optProg.entry = entryCertSpec.toFuncCert.func from rfl,
        entryCertSpec.code_eq_codeL]
      decide +kernel⟩

def labelWitness : LabelTableWitness :=
  ⟨wholeInsns.toList, [], 0,
    [("bb2", 15), ("bb4", 13), ("bb3", 5), ("bb1", 3), ("entrypoint", 0)],
   17, by decide +kernel⟩

def textWitness : TextChunkWitness labelWitness.finalLabels
    (if optProg.rodata.size > 0 then 8 else 0) optProg.rodata.size :=
  ⟨wholeInsns.toList, 0, 17,
   match encodeSegment labelWitness.finalLabels (if optProg.rodata.size > 0 then 8 else 0)
       optProg.rodata.size 0 wholeInsns.toList with
   | .ok (b, _) => b | .error _ => ByteArray.empty, rfl⟩

def elfBytes : ByteArray :=
  ElfReplay.elfHeaderPrefix optProg.rodata textWitness.bytes.size ++ textWitness.bytes ++
    ElfReplay.elfSectionSuffix optProg.rodata textWitness.bytes.size

def elfReplay : ElfReplay wholeInsns optProg.rodata elfBytes :=
  ⟨labelWitness, textWitness, rfl, rfl, rfl, rfl, rfl, rfl⟩

def shaChunk : SHA256Chunk :=
  ⟨Verify.sha256Pad elfBytes.data.toList, (elfBytes.data.toList.length + 72) / 64,
   Verify.sha256InitState,
   Verify.sha256CompressBlocks _ (Verify.sha256Pad elfBytes.data.toList) Verify.sha256InitState,
   sha256Pad_length _, rfl⟩

def fullCert : FullCursorReplayCertificate :=
  let dig := ByteArray.mk (Verify.sha256StateToBytes shaChunk.finalState).toArray
  { lowerReplay := lowerReplay,
    optReplay := optReplay,
    hOptLink := rfl,
    machineReplay := machReplay,
    hMachLink := rfl,
    elfBytes := elfBytes,
    elfReplay := elfReplay,
    hReadback := elfReplay.readback_universal (by decide +kernel) (by decide +kernel) (by decide +kernel),
    elfSha256 := dig,
    shaTrace := ⟨shaChunk, rfl, rfl, rfl⟩,
    expectedSize := 472,
    expectedSha256Hex := "f6d75f2d77d602e0ab9197ff0e1a4be7ad14d41e7414f8a705797d3da13daacd",
    hSize := by decide +kernel,
    hHex := by decide +kernel,
    cursorBundle := cursorBundle,
    hCursorBundle := by decide +kernel,
    hFrameLayout := by decide +kernel,
    hCertFrames := by decide +kernel,
    spillCert := spillCert,
    hSpillProgFrame := by decide +kernel,
    entryParam := 0,
    hSpillEntryParams := rfl,
    hSpillEntryEnv := rfl,
    syscallPreservesRodata :=
    fun _ _ _ hSp hRo => HostSafeCert.syscallPreservesRodata_of_checkHostSafeStatic
      (fcert := cursorBundle.frame) (ec := entryCertSpec.toFuncCert)
      (hs := helperCertSpecs.map (·.toFuncCert)) (priv := fun _ => False)
      (by decide) (by decide) (hSp ▸ by decide) (hSp ▸ by decide) hRo,
    hostSafe :=
    fun _ _ _ hSp _ _ => HostSafeCert.hostSafe_of_checkHostSafeStatic
      (fcert := cursorBundle.frame) (by decide) (by decide) (by decide)
      (by decide) (hSp ▸ by decide) (hSp ▸ by decide) }

/-- Auditor-facing `ChainRefines` theorem parameterized ONLY by `NamedFrontendTcb`. -/
theorem chainRefines_of_tcb
    (hTcb : NamedFrontendTcb fullCert LeanSVM.Svm.RealBytesChainProg.clockCertFixtureEntry)
    (never : ∀ (x : LeanSVM.Compiler.LowerObservation.Input) (s : LeanSVM.SvmState),
      LeanSVM.Compiler.ExecutionContract.RuntimeInputContract x s → x.initStackSp = LeanSVM.Compiler.ExecutionContract.sbpfInitStackSp →
      ¬ LeanSVM.Compiler.LowerSemantics.SourceRefuses fullCert.lowerReplay.monoProg fullCert.lowerReplay.rodata x) :
    LeanSVM.Svm.ChainRefines fullCert.elfBytes fullCert.elfReplay.textChunk.bytes
      fullCert.optReplay.optProg.rodata
      (if fullCert.optReplay.optProg.rodata.size > 0 then 8 else 0)
      (fun cpi => cpi = defaultCpiHandler)
      LeanSVM.Svm.RealBytesChainProg.clockCertFixtureEntry :=
  fullCert.toChainRefines_defaultCpi LeanSVM.Svm.RealBytesChainProg.clockCertFixtureEntry (by decide +kernel) hTcb never

end LeanSVM.Svm.CertDumpClockTest

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Svm.CertDumpClockTest."
