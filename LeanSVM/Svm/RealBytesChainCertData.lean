/- Auto-generated facts-as-data `FullCursorReplayCertificate` data slice 2 for
   `LeanSVM.Svm.RealBytesChainProg.miniMatcherEntry`
   ELF size: 616 B, SHA-256: 79fe04667222d9ee84513a42b9c00cc2161019fd01d2caad78a279e59117e2ab -/
import LeanSVM.Svm.RealBytesChainData

set_option autoImplicit false

namespace LeanSVM.Svm.RealBytesChainCertData

open LeanSVM SBPF Verify Compiler LowerSource LowerSemantics LowerCertificate LowerProgramReplay
open LowerFactsReplay OptimizeReplay CertifiedEmission MachineReplay MachineReplayFast ElfReplay
open CertificateSHA256 CertificateSHA256Chunks LowerReachEndToEnd SpillReachability
open StrictElfDischargeCursor HostSafeCert LeanSVM.Svm.RealBytesChainData

def optCert : OptimizeProofs.OptProgramCert :=
  {
    entryTrace := [({
      kind := LeanSVM.Compiler.OptPassKind.forwardOpt, before := {
        name := "LeanSVM.Svm.RealBytesChainProg.miniMatcherEntry", labelPrefix := "", isEntry := true,
        params := #[0], blocks := #[{
          id := 0, params := #[], stmts := #[.load (.b8) 1 0 0, .constImm 2 0, .cmp (.eq) 3 1 2],
          term := .brCmpImm (.eq) 3 0 1 #[] 2 #[] }, {
          id := 1, params := #[], stmts := #[.constImm 4 88, .binOp (.add64) 5 0 4, .load (.b8) 6 5 0,
          .constImm 7 24, .cmp (.ult) 8 6 7], term := .brCmpImm (.eq) 8 0 3 #[] 4 #[] }, {
          id := 2, params := #[], stmts := #[.constImm 41 1], term := .ret 41 }, {
          id := 3, params := #[], stmts := #[.constImm 9 96, .binOp (.add64) 10 0 9, .load (.b8) 11 10 0,
          .constImm 12 104, .binOp (.add64) 13 0 12, .load (.b8) 14 13 0, .cmp (.eq) 17 11 2],
          term := .brCmpImm (.eq) 17 0 7 #[] 8 #[] }, {
          id := 4, params := #[], stmts := #[.constImm 40 2], term := .ret 40 }, {
          id := 5, params := #[15], stmts := #[], term := .jmp 15 #[15, 2] }, {
          id := 6, params := #[16], stmts := #[.constImm 25 112, .binOp (.add64) 26 0 25, .store (.b8) 26 0 16,
          .constImm 27 0], term := .ret 27 }, {
          id := 7, params := #[], stmts := #[.constImm 18 1, .cmp (.eq) 19 11 18],
          term := .brCmpImm (.eq) 19 0 9 #[] 10 #[] }, {
          id := 8, params := #[], stmts := #[.constImm 23 4, .cmp (.ule) 24 14 23],
          term := .brCmpImm (.eq) 24 0 13 #[] 14 #[] }, {
          id := 9, params := #[], stmts := #[.constImm 20 3], term := .ret 20 }, {
          id := 10, params := #[], stmts := #[.constImm 21 100, .cmp (.ule) 22 14 21],
          term := .brCmpImm (.eq) 22 0 11 #[] 12 #[] }, {
          id := 11, params := #[], stmts := #[], term := .jmp 6 #[21] }, {
          id := 12, params := #[], stmts := #[], term := .jmp 6 #[14] }, {
          id := 13, params := #[], stmts := #[], term := .jmp 5 #[23] }, {
          id := 14, params := #[], stmts := #[], term := .jmp 5 #[14] }, {
          id := 15, params := #[28, 29], stmts := #[.constImm 31 0, .cmp (.eq) 32 28 31],
          term := .brCmpImm (.eq) 32 0 17 #[] 18 #[] }, {
          id := 16, params := #[30], stmts := #[.constImm 37 112, .binOp (.add64) 38 0 37, .store (.b8) 38 0 30,
          .constImm 39 0], term := .ret 39 }, {
          id := 17, params := #[], stmts := #[.constImm 33 1, .binOp (.sub64) 34 28 33, .constImm 35 10,
          .binOp (.add64) 36 29 35], term := .jmp 15 #[34, 36] }, {
          id := 18, params := #[], stmts := #[], term := .jmp 16 #[29] }], stackAllocBytes := 0, nextVReg := 42 },
          after := {
        name := "LeanSVM.Svm.RealBytesChainProg.miniMatcherEntry", labelPrefix := "", isEntry := true,
        params := #[0], blocks := #[{
          id := 0, params := #[], stmts := #[.load (.b8) 1 0 0, .constImm 2 0, .cmp (.eq) 3 1 2],
          term := .brCmpImm (.ne) 1 0 1 #[] 2 #[] }, {
          id := 1, params := #[], stmts := #[.constImm 4 88, .binImm (.add64) 5 0 88, .load (.b8) 6 0 88,
          .constImm 7 24, .cmp (.ult) 8 6 7], term := .brCmpImm (.uge) 6 24 3 #[] 4 #[] }, {
          id := 2, params := #[], stmts := #[.constImm 41 1], term := .ret 41 }, {
          id := 3, params := #[], stmts := #[.constImm 9 96, .binImm (.add64) 10 0 96, .load (.b8) 11 0 96,
          .constImm 12 104, .binImm (.add64) 13 0 104, .load (.b8) 14 0 104, .cmp (.eq) 17 11 2],
          term := .brCmpImm (.ne) 11 0 7 #[] 8 #[] }, {
          id := 4, params := #[], stmts := #[.constImm 40 2], term := .ret 40 }, {
          id := 5, params := #[15], stmts := #[], term := .jmp 15 #[15, 2] }, {
          id := 6, params := #[16], stmts := #[.constImm 25 112, .binImm (.add64) 26 0 112, .store (.b8) 0 112 16,
          .constImm 27 0], term := .ret 27 }, {
          id := 7, params := #[], stmts := #[.constImm 18 1, .cmp (.eq) 19 11 18],
          term := .brCmpImm (.ne) 11 1 9 #[] 10 #[] }, {
          id := 8, params := #[], stmts := #[.constImm 23 4, .cmp (.ule) 24 14 23],
          term := .brCmpImm (.ugt) 14 4 13 #[] 14 #[] }, {
          id := 9, params := #[], stmts := #[.constImm 20 3], term := .ret 20 }, {
          id := 10, params := #[], stmts := #[.constImm 21 100, .cmp (.ule) 22 14 21],
          term := .brCmpImm (.ugt) 14 100 11 #[] 12 #[] }, {
          id := 11, params := #[], stmts := #[], term := .jmp 6 #[21] }, {
          id := 12, params := #[], stmts := #[], term := .jmp 6 #[14] }, {
          id := 13, params := #[], stmts := #[], term := .jmp 5 #[23] }, {
          id := 14, params := #[], stmts := #[], term := .jmp 5 #[14] }, {
          id := 15, params := #[28, 29], stmts := #[.constImm 31 0, .cmp (.eq) 32 28 31],
          term := .brCmpImm (.ne) 28 0 17 #[] 18 #[] }, {
          id := 16, params := #[30], stmts := #[.constImm 37 112, .binImm (.add64) 38 0 112, .store (.b8) 0 112 29,
          .constImm 39 0], term := .ret 39 }, {
          id := 17, params := #[], stmts := #[.constImm 33 1, .binImm (.add64) 34 28 (-1), .constImm 35 10,
          .binImm (.add64) 36 29 10], term := .jmp 15 #[34, 36] }, {
          id := 18, params := #[], stmts := #[], term := .jmp 16 #[29] }], stackAllocBytes := 0, nextVReg := 42 } },
          LeanSVM.Compiler.OptimizeProofs.OptStepCert.forwardOpt [(0, []), (1,
          [LeanSVM.Compiler.OptimizeProofs.SymFact.isConst 2 0, LeanSVM.Compiler.OptimizeProofs.SymFact.inRange 2 {
      lo := 0, hi := 0 }, LeanSVM.Compiler.OptimizeProofs.SymFact.isConst 2 0,
      LeanSVM.Compiler.OptimizeProofs.SymFact.inRange 2 {
      lo := 0, hi := 0 }]), (2, []), (3, [LeanSVM.Compiler.OptimizeProofs.SymFact.isConst 2 0,
      LeanSVM.Compiler.OptimizeProofs.SymFact.inRange 2 {
      lo := 0, hi := 0 }, LeanSVM.Compiler.OptimizeProofs.SymFact.isConst 2 0,
      LeanSVM.Compiler.OptimizeProofs.SymFact.inRange 2 {
      lo := 0, hi := 0 }]), (4, []), (7, [LeanSVM.Compiler.OptimizeProofs.SymFact.inRange 14 {
      lo := 0, hi := 18446744073709551615 }, LeanSVM.Compiler.OptimizeProofs.SymFact.inRange 14 {
      lo := 0, hi := 18446744073709551615 }, LeanSVM.Compiler.OptimizeProofs.SymFact.inRange 11 {
      lo := 0, hi := 18446744073709551615 }, LeanSVM.Compiler.OptimizeProofs.SymFact.inRange 11 {
      lo := 0, hi := 18446744073709551615 }]), (8, [LeanSVM.Compiler.OptimizeProofs.SymFact.inRange 14 {
      lo := 0, hi := 18446744073709551615 }, LeanSVM.Compiler.OptimizeProofs.SymFact.inRange 14 {
      lo := 0, hi := 18446744073709551615 }, LeanSVM.Compiler.OptimizeProofs.SymFact.isConst 2 0,
      LeanSVM.Compiler.OptimizeProofs.SymFact.inRange 2 {
      lo := 0, hi := 0 }, LeanSVM.Compiler.OptimizeProofs.SymFact.isConst 2 0,
      LeanSVM.Compiler.OptimizeProofs.SymFact.inRange 2 {
      lo := 0, hi := 0 }]), (9, []), (10, [LeanSVM.Compiler.OptimizeProofs.SymFact.inRange 14 {
      lo := 0, hi := 18446744073709551615 }, LeanSVM.Compiler.OptimizeProofs.SymFact.inRange 14 {
      lo := 0, hi := 18446744073709551615 }]), (13, [LeanSVM.Compiler.OptimizeProofs.SymFact.isConst 23 4,
      LeanSVM.Compiler.OptimizeProofs.SymFact.inRange 23 {
      lo := 4, hi := 4 }, LeanSVM.Compiler.OptimizeProofs.SymFact.isConst 23 4,
      LeanSVM.Compiler.OptimizeProofs.SymFact.inRange 23 {
      lo := 4, hi := 4 }, LeanSVM.Compiler.OptimizeProofs.SymFact.isConst 2 0,
      LeanSVM.Compiler.OptimizeProofs.SymFact.inRange 2 {
      lo := 0, hi := 0 }, LeanSVM.Compiler.OptimizeProofs.SymFact.isConst 2 0,
      LeanSVM.Compiler.OptimizeProofs.SymFact.inRange 2 {
      lo := 0, hi := 0 }]), (14, [LeanSVM.Compiler.OptimizeProofs.SymFact.inRange 14 {
      lo := 0, hi := 18446744073709551615 }, LeanSVM.Compiler.OptimizeProofs.SymFact.inRange 14 {
      lo := 0, hi := 18446744073709551615 }, LeanSVM.Compiler.OptimizeProofs.SymFact.isConst 2 0,
      LeanSVM.Compiler.OptimizeProofs.SymFact.inRange 2 {
      lo := 0, hi := 0 }, LeanSVM.Compiler.OptimizeProofs.SymFact.isConst 2 0,
      LeanSVM.Compiler.OptimizeProofs.SymFact.inRange 2 {
      lo := 0, hi := 0 }]), (11, [LeanSVM.Compiler.OptimizeProofs.SymFact.isConst 21 100,
      LeanSVM.Compiler.OptimizeProofs.SymFact.inRange 21 {
      lo := 100, hi := 100 }, LeanSVM.Compiler.OptimizeProofs.SymFact.isConst 21 100,
      LeanSVM.Compiler.OptimizeProofs.SymFact.inRange 21 {
      lo := 100, hi := 100 }]), (12, [LeanSVM.Compiler.OptimizeProofs.SymFact.inRange 14 {
      lo := 0, hi := 18446744073709551615 }, LeanSVM.Compiler.OptimizeProofs.SymFact.inRange 14 {
      lo := 0, hi := 18446744073709551615 }]), (5, [LeanSVM.Compiler.OptimizeProofs.SymFact.isConst 2 0,
      LeanSVM.Compiler.OptimizeProofs.SymFact.inRange 2 {
      lo := 0, hi := 0 }, LeanSVM.Compiler.OptimizeProofs.SymFact.isConst 2 0,
      LeanSVM.Compiler.OptimizeProofs.SymFact.inRange 2 {
      lo := 0, hi := 0 }]), (6, []), (15, []), (17, []), (18, []), (16,
      [LeanSVM.Compiler.OptimizeProofs.SymFact.isAlias 30 29])] [0, 1, 2, 3, 4, 7, 8, 9, 10, 13, 14, 11, 12, 5, 6,
      15, 17, 18, 16]), ({
      kind := LeanSVM.Compiler.OptPassKind.dce, before := {
        name := "LeanSVM.Svm.RealBytesChainProg.miniMatcherEntry", labelPrefix := "", isEntry := true,
        params := #[0], blocks := #[{
          id := 0, params := #[], stmts := #[.load (.b8) 1 0 0, .constImm 2 0, .cmp (.eq) 3 1 2],
          term := .brCmpImm (.ne) 1 0 1 #[] 2 #[] }, {
          id := 1, params := #[], stmts := #[.constImm 4 88, .binImm (.add64) 5 0 88, .load (.b8) 6 0 88,
          .constImm 7 24, .cmp (.ult) 8 6 7], term := .brCmpImm (.uge) 6 24 3 #[] 4 #[] }, {
          id := 2, params := #[], stmts := #[.constImm 41 1], term := .ret 41 }, {
          id := 3, params := #[], stmts := #[.constImm 9 96, .binImm (.add64) 10 0 96, .load (.b8) 11 0 96,
          .constImm 12 104, .binImm (.add64) 13 0 104, .load (.b8) 14 0 104, .cmp (.eq) 17 11 2],
          term := .brCmpImm (.ne) 11 0 7 #[] 8 #[] }, {
          id := 4, params := #[], stmts := #[.constImm 40 2], term := .ret 40 }, {
          id := 5, params := #[15], stmts := #[], term := .jmp 15 #[15, 2] }, {
          id := 6, params := #[16], stmts := #[.constImm 25 112, .binImm (.add64) 26 0 112, .store (.b8) 0 112 16,
          .constImm 27 0], term := .ret 27 }, {
          id := 7, params := #[], stmts := #[.constImm 18 1, .cmp (.eq) 19 11 18],
          term := .brCmpImm (.ne) 11 1 9 #[] 10 #[] }, {
          id := 8, params := #[], stmts := #[.constImm 23 4, .cmp (.ule) 24 14 23],
          term := .brCmpImm (.ugt) 14 4 13 #[] 14 #[] }, {
          id := 9, params := #[], stmts := #[.constImm 20 3], term := .ret 20 }, {
          id := 10, params := #[], stmts := #[.constImm 21 100, .cmp (.ule) 22 14 21],
          term := .brCmpImm (.ugt) 14 100 11 #[] 12 #[] }, {
          id := 11, params := #[], stmts := #[], term := .jmp 6 #[21] }, {
          id := 12, params := #[], stmts := #[], term := .jmp 6 #[14] }, {
          id := 13, params := #[], stmts := #[], term := .jmp 5 #[23] }, {
          id := 14, params := #[], stmts := #[], term := .jmp 5 #[14] }, {
          id := 15, params := #[28, 29], stmts := #[.constImm 31 0, .cmp (.eq) 32 28 31],
          term := .brCmpImm (.ne) 28 0 17 #[] 18 #[] }, {
          id := 16, params := #[30], stmts := #[.constImm 37 112, .binImm (.add64) 38 0 112, .store (.b8) 0 112 29,
          .constImm 39 0], term := .ret 39 }, {
          id := 17, params := #[], stmts := #[.constImm 33 1, .binImm (.add64) 34 28 (-1), .constImm 35 10,
          .binImm (.add64) 36 29 10], term := .jmp 15 #[34, 36] }, {
          id := 18, params := #[], stmts := #[], term := .jmp 16 #[29] }], stackAllocBytes := 0, nextVReg := 42 },
          after := {
        name := "LeanSVM.Svm.RealBytesChainProg.miniMatcherEntry", labelPrefix := "", isEntry := true,
        params := #[0], blocks := #[{
          id := 0, params := #[], stmts := #[.load (.b8) 1 0 0, .constImm 2 0],
          term := .brCmpImm (.ne) 1 0 1 #[] 2 #[] }, {
          id := 1, params := #[], stmts := #[.load (.b8) 6 0 88], term := .brCmpImm (.uge) 6 24 3 #[] 4 #[] }, {
          id := 2, params := #[], stmts := #[.constImm 41 1], term := .ret 41 }, {
          id := 3, params := #[], stmts := #[.load (.b8) 11 0 96, .load (.b8) 14 0 104],
          term := .brCmpImm (.ne) 11 0 7 #[] 8 #[] }, {
          id := 4, params := #[], stmts := #[.constImm 40 2], term := .ret 40 }, {
          id := 5, params := #[15], stmts := #[], term := .jmp 15 #[15, 2] }, {
          id := 6, params := #[16], stmts := #[.store (.b8) 0 112 16, .constImm 27 0], term := .ret 27 }, {
          id := 7, params := #[], stmts := #[], term := .brCmpImm (.ne) 11 1 9 #[] 10 #[] }, {
          id := 8, params := #[], stmts := #[.constImm 23 4], term := .brCmpImm (.ugt) 14 4 13 #[] 14 #[] }, {
          id := 9, params := #[], stmts := #[.constImm 20 3], term := .ret 20 }, {
          id := 10, params := #[], stmts := #[.constImm 21 100], term := .brCmpImm (.ugt) 14 100 11 #[] 12 #[] }, {
          id := 11, params := #[], stmts := #[], term := .jmp 6 #[21] }, {
          id := 12, params := #[], stmts := #[], term := .jmp 6 #[14] }, {
          id := 13, params := #[], stmts := #[], term := .jmp 5 #[23] }, {
          id := 14, params := #[], stmts := #[], term := .jmp 5 #[14] }, {
          id := 15, params := #[28, 29], stmts := #[], term := .brCmpImm (.ne) 28 0 17 #[] 18 #[] }, {
          id := 16, params := #[], stmts := #[.store (.b8) 0 112 29, .constImm 39 0], term := .ret 39 }, {
          id := 17, params := #[], stmts := #[.binImm (.add64) 34 28 (-1), .binImm (.add64) 36 29 10],
          term := .jmp 15 #[34, 36] }, {
          id := 18, params := #[], stmts := #[], term := .jmp 16 #[] }], stackAllocBytes := 0, nextVReg := 42 } },
          LeanSVM.Compiler.OptimizeProofs.OptStepCert.dce [0, 1, 34, 2, 36, 6, 39, 40, 41, 11, 14, 15, 16, 20, 21,
          23, 27, 28, 29]), ({
      kind := LeanSVM.Compiler.OptPassKind.cfgCleanup, before := {
        name := "LeanSVM.Svm.RealBytesChainProg.miniMatcherEntry", labelPrefix := "", isEntry := true,
        params := #[0], blocks := #[{
          id := 0, params := #[], stmts := #[.load (.b8) 1 0 0, .constImm 2 0],
          term := .brCmpImm (.ne) 1 0 1 #[] 2 #[] }, {
          id := 1, params := #[], stmts := #[.load (.b8) 6 0 88], term := .brCmpImm (.uge) 6 24 3 #[] 4 #[] }, {
          id := 2, params := #[], stmts := #[.constImm 41 1], term := .ret 41 }, {
          id := 3, params := #[], stmts := #[.load (.b8) 11 0 96, .load (.b8) 14 0 104],
          term := .brCmpImm (.ne) 11 0 7 #[] 8 #[] }, {
          id := 4, params := #[], stmts := #[.constImm 40 2], term := .ret 40 }, {
          id := 5, params := #[15], stmts := #[], term := .jmp 15 #[15, 2] }, {
          id := 6, params := #[16], stmts := #[.store (.b8) 0 112 16, .constImm 27 0], term := .ret 27 }, {
          id := 7, params := #[], stmts := #[], term := .brCmpImm (.ne) 11 1 9 #[] 10 #[] }, {
          id := 8, params := #[], stmts := #[.constImm 23 4], term := .brCmpImm (.ugt) 14 4 13 #[] 14 #[] }, {
          id := 9, params := #[], stmts := #[.constImm 20 3], term := .ret 20 }, {
          id := 10, params := #[], stmts := #[.constImm 21 100], term := .brCmpImm (.ugt) 14 100 11 #[] 12 #[] }, {
          id := 11, params := #[], stmts := #[], term := .jmp 6 #[21] }, {
          id := 12, params := #[], stmts := #[], term := .jmp 6 #[14] }, {
          id := 13, params := #[], stmts := #[], term := .jmp 5 #[23] }, {
          id := 14, params := #[], stmts := #[], term := .jmp 5 #[14] }, {
          id := 15, params := #[28, 29], stmts := #[], term := .brCmpImm (.ne) 28 0 17 #[] 18 #[] }, {
          id := 16, params := #[], stmts := #[.store (.b8) 0 112 29, .constImm 39 0], term := .ret 39 }, {
          id := 17, params := #[], stmts := #[.binImm (.add64) 34 28 (-1), .binImm (.add64) 36 29 10],
          term := .jmp 15 #[34, 36] }, {
          id := 18, params := #[], stmts := #[], term := .jmp 16 #[] }], stackAllocBytes := 0, nextVReg := 42 },
          after := {
        name := "LeanSVM.Svm.RealBytesChainProg.miniMatcherEntry", labelPrefix := "", isEntry := true,
        params := #[0], blocks := #[{
          id := 0, params := #[], stmts := #[.load (.b8) 1 0 0, .constImm 2 0],
          term := .brCmpImm (.ne) 1 0 1 #[] 2 #[] }, {
          id := 1, params := #[], stmts := #[.load (.b8) 6 0 88], term := .brCmpImm (.uge) 6 24 3 #[] 4 #[] }, {
          id := 2, params := #[], stmts := #[.constImm 41 1], term := .ret 41 }, {
          id := 3, params := #[], stmts := #[.load (.b8) 11 0 96, .load (.b8) 14 0 104],
          term := .brCmpImm (.ne) 11 0 7 #[] 8 #[] }, {
          id := 4, params := #[], stmts := #[.constImm 40 2], term := .ret 40 }, {
          id := 5, params := #[15], stmts := #[], term := .jmp 15 #[15, 2] }, {
          id := 6, params := #[16], stmts := #[.store (.b8) 0 112 16, .constImm 27 0], term := .ret 27 }, {
          id := 7, params := #[], stmts := #[], term := .brCmpImm (.ne) 11 1 9 #[] 10 #[] }, {
          id := 8, params := #[], stmts := #[.constImm 23 4], term := .brCmpImm (.ugt) 14 4 13 #[] 14 #[] }, {
          id := 9, params := #[], stmts := #[.constImm 20 3], term := .ret 20 }, {
          id := 10, params := #[], stmts := #[.constImm 21 100], term := .brCmpImm (.ugt) 14 100 11 #[] 12 #[] }, {
          id := 11, params := #[], stmts := #[], term := .jmp 6 #[21] }, {
          id := 12, params := #[], stmts := #[], term := .jmp 6 #[14] }, {
          id := 13, params := #[], stmts := #[], term := .jmp 5 #[23] }, {
          id := 14, params := #[], stmts := #[], term := .jmp 5 #[14] }, {
          id := 15, params := #[28, 29], stmts := #[], term := .brCmpImm (.ne) 28 0 17 #[] 16 #[] }, {
          id := 16, params := #[], stmts := #[.store (.b8) 0 112 29, .constImm 39 0], term := .ret 39 }, {
          id := 17, params := #[], stmts := #[.binImm (.add64) 34 28 (-1), .binImm (.add64) 36 29 10],
          term := .jmp 15 #[34, 36] }], stackAllocBytes := 0, nextVReg := 42 } },
          LeanSVM.Compiler.OptimizeProofs.OptStepCert.cfgCleanup [])], optHelpers := #[], helperTraces := [] }

def entryCertSpec : FuncCertSpec :=
{
  func :=
    {
      name := "LeanSVM.Svm.RealBytesChainProg.miniMatcherEntry", labelPrefix := "", isEntry := true, params := #[0],
      blocks := #[{
        id := 0, params := #[], stmts := #[.load (.b8) 1 0 0, .constImm 2 0],
        term := .brCmpImm (.ne) 1 0 1 #[] 2 #[] }, {
        id := 1, params := #[], stmts := #[.load (.b8) 6 0 88], term := .brCmpImm (.uge) 6 24 3 #[] 4 #[] }, {
        id := 2, params := #[], stmts := #[.constImm 41 1], term := .ret 41 }, {
        id := 3, params := #[], stmts := #[.load (.b8) 11 0 96, .load (.b8) 14 0 104],
        term := .brCmpImm (.ne) 11 0 7 #[] 8 #[] }, {
        id := 4, params := #[], stmts := #[.constImm 40 2], term := .ret 40 }, {
        id := 5, params := #[15], stmts := #[], term := .jmp 15 #[15, 2] }, {
        id := 6, params := #[16], stmts := #[.store (.b8) 0 112 16, .constImm 27 0], term := .ret 27 }, {
        id := 7, params := #[], stmts := #[], term := .brCmpImm (.ne) 11 1 9 #[] 10 #[] }, {
        id := 8, params := #[], stmts := #[.constImm 23 4], term := .brCmpImm (.ugt) 14 4 13 #[] 14 #[] }, {
        id := 9, params := #[], stmts := #[.constImm 20 3], term := .ret 20 }, {
        id := 10, params := #[], stmts := #[.constImm 21 100], term := .brCmpImm (.ugt) 14 100 11 #[] 12 #[] }, {
        id := 11, params := #[], stmts := #[], term := .jmp 6 #[21] }, {
        id := 12, params := #[], stmts := #[], term := .jmp 6 #[14] }, {
        id := 13, params := #[], stmts := #[], term := .jmp 5 #[23] }, {
        id := 14, params := #[], stmts := #[], term := .jmp 5 #[14] }, {
        id := 15, params := #[28, 29], stmts := #[], term := .brCmpImm (.ne) 28 0 17 #[] 16 #[] }, {
        id := 16, params := #[], stmts := #[.store (.b8) 0 112 29, .constImm 39 0], term := .ret 39 }, {
        id := 17, params := #[], stmts := #[.binImm (.add64) 34 28 (-1), .binImm (.add64) 36 29 10],
        term := .jmp 15 #[34, 36] }], stackAllocBytes := 0, nextVReg := 42 },
  locs :=
    [(0, .reg {
      idx := 1 }), (1, .reg {
      idx := 2 }), (34, .reg {
      idx := 2 }), (2, .imm 0), (36, .reg {
      idx := 4 }), (6, .reg {
      idx := 2 }), (39, .imm 0), (40, .imm 2), (41, .imm 1), (11, .reg {
      idx := 2 }), (14, .reg {
      idx := 3 }), (15, .reg {
      idx := 2 }), (16, .reg {
      idx := 2 }), (20, .imm 3), (21, .imm 100), (23, .imm 4), (27, .imm 0), (28, .reg {
      idx := 2 }), (29, .reg {
      idx := 3 })],
  orderedBlocks :=
    #[{
      id := 0, params := #[], stmts := #[.load (.b8) 1 0 0, .constImm 2 0],
      term := .brCmpImm (.ne) 1 0 1 #[] 2 #[] }, {
      id := 1, params := #[], stmts := #[.load (.b8) 6 0 88], term := .brCmpImm (.uge) 6 24 3 #[] 4 #[] }, {
      id := 3, params := #[], stmts := #[.load (.b8) 11 0 96, .load (.b8) 14 0 104],
      term := .brCmpImm (.ne) 11 0 7 #[] 8 #[] }, {
      id := 7, params := #[], stmts := #[], term := .brCmpImm (.ne) 11 1 9 #[] 10 #[] }, {
      id := 10, params := #[], stmts := #[.constImm 21 100], term := .brCmpImm (.ugt) 14 100 11 #[] 12 #[] }, {
      id := 11, params := #[], stmts := #[], term := .jmp 6 #[21] }, {
      id := 12, params := #[], stmts := #[], term := .jmp 6 #[14] }, {
      id := 6, params := #[16], stmts := #[.store (.b8) 0 112 16, .constImm 27 0], term := .ret 27 }, {
      id := 9, params := #[], stmts := #[.constImm 20 3], term := .ret 20 }, {
      id := 8, params := #[], stmts := #[.constImm 23 4], term := .brCmpImm (.ugt) 14 4 13 #[] 14 #[] }, {
      id := 13, params := #[], stmts := #[], term := .jmp 5 #[23] }, {
      id := 14, params := #[], stmts := #[], term := .jmp 5 #[14] }, {
      id := 5, params := #[15], stmts := #[], term := .jmp 15 #[15, 2] }, {
      id := 15, params := #[28, 29], stmts := #[], term := .brCmpImm (.ne) 28 0 17 #[] 16 #[] }, {
      id := 17, params := #[], stmts := #[.binImm (.add64) 34 28 (-1), .binImm (.add64) 36 29 10],
      term := .jmp 15 #[34, 36] }, {
      id := 16, params := #[], stmts := #[.store (.b8) 0 112 29, .constImm 39 0], term := .ret 39 }, {
      id := 4, params := #[], stmts := #[.constImm 40 2], term := .ret 40 }, {
      id := 2, params := #[], stmts := #[.constImm 41 1], term := .ret 41 }],
  totalStackBytes := 0,
  spillCount := 0,
  usesScratch := false,
  inCert :=
    [(0, []), (1, [0, 2]), (3, [0, 2]), (7, [0, 11, 14]), (10, [0, 14]), (11, [0, 21]), (12, [0, 14]), (6, [0]), (9,
    []), (8, [0, 2, 14]), (13, [0, 2, 23]), (14, [0, 2, 14]), (5, [0, 2]), (15, [0]), (17, [0, 28, 29]), (16, [0,
    29]), (4, []), (2, [])],
  outCert :=
    [(0, [0, 2]), (1, [0, 2]), (3, [0, 2, 11, 14]), (7, [0, 14]), (10, [0, 21, 14]), (11, [0, 21]), (12, [0, 14]),
    (6, []), (9, []), (8, [0, 2, 23, 14]), (13, [0, 2, 23]), (14, [0, 2, 14]), (5, [0, 2, 15]), (15, [0, 28, 29]),
    (17, [0, 34, 36]), (16, []), (4, []), (2, [])]
}

def helperCertSpecs : List FuncCertSpec :=
  []

def wholeInsns : Array Insn :=
  #[.label "entrypoint", .ldx (.b8) {
    idx := 2 } {
    idx := 1 } 0, .jccImm (.eq) {
    idx := 2 } 0 "bb2", .label "bb1", .ldx (.b8) {
    idx := 2 } {
    idx := 1 } 88, .jccImm (.lt) {
    idx := 2 } 24 "bb4", .label "bb3", .ldx (.b8) {
    idx := 2 } {
    idx := 1 } 96, .ldx (.b8) {
    idx := 3 } {
    idx := 1 } 104, .jccImm (.eq) {
    idx := 2 } 0 "bb8", .label "bb7", .jccImm (.ne) {
    idx := 2 } 1 "bb9", .label "bb10", .jccImm (.le) {
    idx := 3 } 100 "bb12", .label "bb11", .alu64Imm (.mov) {
    idx := 2 } 100, .ja "bb6", .label "bb12", .alu64Reg (.mov) {
    idx := 2 } {
    idx := 3 }, .label "bb6", .stx (.b8) {
    idx := 1 } {
    idx := 2 } 112, .alu64Imm (.mov) {
    idx := 0 } 0, .exit, .label "bb9", .alu64Imm (.mov) {
    idx := 0 } 3, .exit, .label "bb8", .jccImm (.le) {
    idx := 3 } 4 "bb14", .label "bb13", .alu64Imm (.mov) {
    idx := 2 } 4, .ja "bb5", .label "bb14", .alu64Reg (.mov) {
    idx := 2 } {
    idx := 3 }, .label "bb5", .alu64Imm (.mov) {
    idx := 3 } 0, .label "bb15", .jccImm (.eq) {
    idx := 2 } 0 "bb16", .label "bb17", .alu64Imm (.add) {
    idx := 2 } (-1), .alu64Reg (.mov) {
    idx := 4 } {
    idx := 3 }, .alu64Imm (.add) {
    idx := 4 } 10, .alu64Reg (.mov) {
    idx := 3 } {
    idx := 4 }, .ja "bb15", .label "bb16", .stx (.b8) {
    idx := 1 } {
    idx := 3 } 112, .alu64Imm (.mov) {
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
        delta := 0, retDelta? := none }], constU64 := [] }, clock := {
      buf1Off := -56, buf2Off := -96, maxSrcBump := 0, minSpillBase := 4096 }, loads := {
      allowedLoadNodes := [1, 8, 15, 19], allowedShaNodes := [], extraSyscallSyms := [],
      allowedStackLoadNodes := [], allowedStackShaNodes := [] } }

def spillCert : SpillProgCert :=
  {
    frameLo := 8589934592, entry := {
      blocks := [(0, {
        entries := [(0, .inputPtr 0 0)], affRels := [], stackSlots := [], boxSlots := [] }), (1, {
        entries := [(1, .accCount), (2, .const 0), (0, .inputPtr 0 0)], affRels := [], stackSlots := [],
        boxSlots := [] }), (2, {
        entries := [(1, .accCount), (2, .const 0), (0, .inputPtr 0 0)], affRels := [], stackSlots := [],
        boxSlots := [] }), (3, {
        entries := [(6, .range 24 18446744073709551615), (1, .accCount), (2, .const 0), (0, .inputPtr 0 0)],
        affRels := [], stackSlots := [], boxSlots := [] }), (4, {
        entries := [(6, .range 0 23), (1, .accCount), (2, .const 0), (0, .inputPtr 0 0)], affRels := [],
        stackSlots := [], boxSlots := [] }), (5, {
        entries := [(15, .range 0 4), (14, .range 0 18446744073709551615), (23, .const 4), (11, .const 0), (6,
        .range 24 18446744073709551615), (1, .accCount), (2, .const 0), (0, .inputPtr 0 0)], affRels := [],
        stackSlots := [], boxSlots := [] }), (6, {
        entries := [(16, .range 0 100), (14, .range 0 18446744073709551615), (21, .const 100), (11, .const 1), (6,
        .range 24 18446744073709551615), (1, .accCount), (2, .const 0), (0, .inputPtr 0 0)], affRels := [],
        stackSlots := [], boxSlots := [] }), (7, {
        entries := [(11, .range 1 18446744073709551615), (6, .range 24 18446744073709551615), (1, .accCount), (2,
        .const 0), (0, .inputPtr 0 0)], affRels := [], stackSlots := [], boxSlots := [] }), (8, {
        entries := [(11, .const 0), (6, .range 24 18446744073709551615), (1, .accCount), (2, .const 0), (0,
        .inputPtr 0 0)], affRels := [], stackSlots := [], boxSlots := [] }), (9, {
        entries := [(11, .range 1 18446744073709551615), (6, .range 24 18446744073709551615), (1, .accCount), (2,
        .const 0), (0, .inputPtr 0 0)], affRels := [], stackSlots := [], boxSlots := [] }), (10, {
        entries := [(11, .const 1), (6, .range 24 18446744073709551615), (1, .accCount), (2, .const 0), (0,
        .inputPtr 0 0)], affRels := [], stackSlots := [], boxSlots := [] }), (11, {
        entries := [(14, .range 101 18446744073709551615), (21, .const 100), (11, .const 1), (6,
        .range 24 18446744073709551615), (1, .accCount), (2, .const 0), (0, .inputPtr 0 0)], affRels := [],
        stackSlots := [], boxSlots := [] }), (12, {
        entries := [(14, .range 0 100), (21, .const 100), (11, .const 1), (6, .range 24 18446744073709551615), (1,
        .accCount), (2, .const 0), (0, .inputPtr 0 0)], affRels := [], stackSlots := [], boxSlots := [] }), (13, {
        entries := [(14, .range 5 18446744073709551615), (23, .const 4), (11, .const 0), (6,
        .range 24 18446744073709551615), (1, .accCount), (2, .const 0), (0, .inputPtr 0 0)], affRels := [],
        stackSlots := [], boxSlots := [] }), (14, {
        entries := [(14, .range 0 4), (23, .const 4), (11, .const 0), (6, .range 24 18446744073709551615), (1,
        .accCount), (2, .const 0), (0, .inputPtr 0 0)], affRels := [], stackSlots := [], boxSlots := [] }), (15, {
        entries := [(28, .range 0 4), (15, .range 0 4), (14, .range 0 18446744073709551615), (23, .const 4), (11,
        .const 0), (6, .range 24 18446744073709551615), (1, .accCount), (2, .const 0), (0, .inputPtr 0 0)],
        affRels := [], stackSlots := [], boxSlots := [] }), (16, {
        entries := [(28, .const 0), (15, .range 0 4), (14, .range 0 18446744073709551615), (23, .const 4), (11,
        .const 0), (6, .range 24 18446744073709551615), (1, .accCount), (2, .const 0), (0, .inputPtr 0 0)],
        affRels := [], stackSlots := [], boxSlots := [] }), (17, {
        entries := [(28, .range 1 4), (15, .range 0 4), (14, .range 0 18446744073709551615), (23, .const 4), (11,
        .const 0), (6, .range 24 18446744073709551615), (1, .accCount), (2, .const 0), (0, .inputPtr 0 0)],
        affRels := [], stackSlots := [], boxSlots := [] })], summary := {
        calleeParams := #[0], calleeEntry := {
          entries := [(0, .inputPtr 0 0)], affRels := [], stackSlots := [], boxSlots := [] },
          calleeRetVal := .range 0 3, calleeInit := [], calleeWrites := [], entryClean := false,
          preservesAccClean := false }, writtenBlocks := [], calleeWritesEq0 := [], calleeWritesNe0 := [],
          nonDupParamsEq0 := [], acc0NonDupEq0 := false, boxWrittenBlocks := [], calleeBoxWrites := [],
          calleeBoxWritesEq0 := [], calleeBoxWritesNe0 := [] }, helpers := [], useAccWalk := true }

def labelWitness : LabelTableWitness :=
  ⟨wholeInsns.toList, [], 0,
    [("bb2", 33), ("bb4", 31), ("bb16", 28), ("bb17", 23), ("bb15", 22), ("bb5", 21), ("bb14", 20), ("bb13", 18),
    ("bb8", 17), ("bb9", 15), ("bb6", 12), ("bb12", 11), ("bb11", 9), ("bb10", 8), ("bb7", 7), ("bb3", 4), ("bb1",
    2), ("entrypoint", 0)],
   35, by decide +kernel⟩

def textWitness : TextChunkWitness labelWitness.finalLabels
    (if optProg.rodata.size > 0 then 8 else 0) optProg.rodata.size :=
  ⟨wholeInsns.toList, 0, 35,
   match encodeSegment labelWitness.finalLabels (if optProg.rodata.size > 0 then 8 else 0)
       optProg.rodata.size 0 wholeInsns.toList with
   | .ok (b, _) => b | .error _ => ByteArray.empty, rfl⟩

def elfBytes : ByteArray :=
  ElfReplay.elfHeaderPrefix optProg.rodata textWitness.bytes.size ++ textWitness.bytes ++
    ElfReplay.elfSectionSuffix optProg.rodata textWitness.bytes.size


end LeanSVM.Svm.RealBytesChainCertData
