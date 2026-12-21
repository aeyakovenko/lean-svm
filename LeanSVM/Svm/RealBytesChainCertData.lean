/-
  LeanSVM.Svm.RealBytesChainCertData (`lean-svm#127`):
  Backend machine/layout/spill certificate data emitted by `lean-svm certify --dump-cert` for
  `LeanSVM.Svm.RealBytesChainProg.miniMatcherEntry` (31 sBPF v3 instructions, 584-byte ELF,
  SHA-256 `444f54b4b788f31e884c67de217664ea72318e82503a60836e115d3e84cd57ce`).
-/
import LeanSVM.Svm.RealBytesChainData

set_option autoImplicit false

namespace LeanSVM.Svm.RealBytesChainCertData

open LeanSVM SBPF Verify Compiler LowerSource LowerSemantics LowerCertificate LowerProgramReplay
open LowerFactsReplay OptimizeReplay CertifiedEmission MachineReplay MachineReplayFast ElfReplay
open CertificateSHA256 CertificateSHA256Chunks LowerReachEndToEnd SpillReachability
open StrictElfDischargeCursor HostSafeCert LeanSVM.Svm.RealBytesChainData

def entryCertSpec : FuncCertSpec :=
{
  func := optProg.entry,
  locs :=
    [(0, .reg { idx := 1 }), (1, .reg { idx := 2 }), (2, .imm 0), (6, .reg { idx := 2 }),
     (9, .reg { idx := 3 }), (10, .reg { idx := 2 }), (11, .reg { idx := 2 }), (15, .imm 2),
     (16, .imm 100), (18, .imm 4), (20, .imm 0), (21, .reg { idx := 2 }),
     (22, .reg { idx := 3 }), (27, .reg { idx := 2 }), (29, .reg { idx := 4 }),
     (30, .imm 0), (31, .imm 1)],
  orderedBlocks :=
    #[{
      id := 0, params := #[], stmts := #[.load (.b8) 1 0 0, .constImm 2 0],
      term := .brCmpImm (.ne) 1 0 1 #[] 2 #[] }, {
      id := 1, params := #[], stmts := #[.load (.b8) 6 0 8, .load (.b8) 9 0 16],
      term := .brCmpImm (.ne) 6 0 5 #[] 6 #[] }, {
      id := 5, params := #[], stmts := #[], term := .brCmpImm (.ne) 6 1 7 #[] 8 #[] }, {
      id := 8, params := #[], stmts := #[.constImm 16 100], term := .brCmpImm (.ugt) 9 100 9 #[] 10 #[] }, {
      id := 9, params := #[], stmts := #[], term := .jmp 4 #[16] }, {
      id := 10, params := #[], stmts := #[], term := .jmp 4 #[9] }, {
      id := 4, params := #[11], stmts := #[.store (.b8) 0 16 11, .constImm 20 0], term := .ret 20 }, {
      id := 7, params := #[], stmts := #[.constImm 15 2], term := .ret 15 }, {
      id := 6, params := #[], stmts := #[.constImm 18 4], term := .brCmpImm (.ugt) 9 4 11 #[] 12 #[] }, {
      id := 11, params := #[], stmts := #[], term := .jmp 3 #[18] }, {
      id := 12, params := #[], stmts := #[], term := .jmp 3 #[9] }, {
      id := 3, params := #[10], stmts := #[], term := .jmp 13 #[10, 2] }, {
      id := 13, params := #[21, 22], stmts := #[], term := .brCmpImm (.ne) 21 0 15 #[] 14 #[] }, {
      id := 15, params := #[], stmts := #[.binImm (.add64) 27 21 (-1), .binImm (.add64) 29 22 10],
      term := .jmp 13 #[27, 29] }, {
      id := 14, params := #[], stmts := #[.store (.b8) 0 16 22, .constImm 30 0], term := .ret 30 }, {
      id := 2, params := #[], stmts := #[.constImm 31 1], term := .ret 31 }],
  totalStackBytes := 0,
  spillCount := 0,
  usesScratch := false,
  inCert :=
    [(0, []), (1, [0, 2]), (5, [0, 6, 9]), (8, [0, 9]), (9, [0, 16]), (10, [0, 9]), (4, [0]), (7, []), (6, [0, 2,
    9]), (11, [0, 2, 18]), (12, [0, 2, 9]), (3, [0, 2]), (13, [0]), (15, [0, 21, 22]), (14, [0, 22]), (2, [])],
  outCert :=
    [(0, [0, 2]), (1, [0, 2, 6, 9]), (5, [0, 9]), (8, [16, 0, 9]), (9, [0, 16]), (10, [0, 9]), (4, []), (7, []), (6,
    [0, 18, 2, 9]), (11, [0, 2, 18]), (12, [0, 2, 9]), (3, [0, 2, 10]), (13, [0, 21, 22]), (15, [0, 27, 29]), (14,
    []), (2, [])]
}

def helperCertSpecs : List FuncCertSpec := []

def wholeInsns : Array Insn :=
  #[.label "entrypoint", .ldx (.b8) ⟨2⟩ ⟨1⟩ 0, .jccImm (.eq) ⟨2⟩ 0 "bb2", .label "bb1",
    .ldx (.b8) ⟨2⟩ ⟨1⟩ 8, .ldx (.b8) ⟨3⟩ ⟨1⟩ 16, .jccImm (.eq) ⟨2⟩ 0 "bb6", .label "bb5",
    .jccImm (.ne) ⟨2⟩ 1 "bb7", .label "bb8", .jccImm (.le) ⟨3⟩ 100 "bb10", .label "bb9",
    .alu64Imm (.mov) ⟨2⟩ 100, .ja "bb4", .label "bb10", .alu64Reg (.mov) ⟨2⟩ ⟨3⟩,
    .label "bb4", .stx (.b8) ⟨1⟩ ⟨2⟩ 16, .alu64Imm (.mov) ⟨0⟩ 0, .exit, .label "bb7",
    .alu64Imm (.mov) ⟨0⟩ 2, .exit, .label "bb6", .jccImm (.le) ⟨3⟩ 4 "bb12", .label "bb11",
    .alu64Imm (.mov) ⟨2⟩ 4, .ja "bb3", .label "bb12", .alu64Reg (.mov) ⟨2⟩ ⟨3⟩,
    .label "bb3", .alu64Imm (.mov) ⟨3⟩ 0, .label "bb13", .jccImm (.eq) ⟨2⟩ 0 "bb14",
    .label "bb15", .alu64Imm (.add) ⟨2⟩ (-1), .alu64Reg (.mov) ⟨4⟩ ⟨3⟩,
    .alu64Imm (.add) ⟨4⟩ 10, .alu64Reg (.mov) ⟨3⟩ ⟨4⟩, .ja "bb13", .label "bb14",
    .stx (.b8) ⟨1⟩ ⟨3⟩ 16, .alu64Imm (.mov) ⟨0⟩ 0, .exit, .label "bb2",
    .alu64Imm (.mov) ⟨0⟩ 1, .exit]

def cursorBundle : CursorReplayBundle :=
  { frame := { maxDepth := 0, maxFrameBytes := 4096, entryRank := 0, helperRanks := [] },
    alloc := { nodes := Array.replicate 58 ⟨0, none⟩, constU64 := [] },
    clock := { buf1Off := -56, buf2Off := -96, maxSrcBump := 0, minSpillBase := 4096 },
    loads := {
      allowedLoadNodes := [1, 8, 12], allowedShaNodes := [], extraSyscallSyms := [],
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
        entries := [(10, .range 0 4), (9, .range 0 18446744073709551615), (18, .const 4), (6, .const 0), (1,
        .accCount), (2, .const 0), (0, .inputPtr 0 0)], affRels := [], stackSlots := [], boxSlots := [] }), (4, {
        entries := [(11, .range 0 100), (9, .range 0 18446744073709551615), (16, .const 100), (6, .const 1), (1,
        .accCount), (2, .const 0), (0, .inputPtr 0 0)], affRels := [], stackSlots := [], boxSlots := [] }), (5, {
        entries := [(6, .range 1 18446744073709551615), (1, .accCount), (2, .const 0), (0, .inputPtr 0 0)],
        affRels := [], stackSlots := [], boxSlots := [] }), (6, {
        entries := [(6, .const 0), (1, .accCount), (2, .const 0), (0, .inputPtr 0 0)], affRels := [],
        stackSlots := [], boxSlots := [] }), (7, {
        entries := [(6, .range 1 18446744073709551615), (1, .accCount), (2, .const 0), (0, .inputPtr 0 0)],
        affRels := [], stackSlots := [], boxSlots := [] }), (8, {
        entries := [(6, .const 1), (1, .accCount), (2, .const 0), (0, .inputPtr 0 0)], affRels := [],
        stackSlots := [], boxSlots := [] }), (9, {
        entries := [(9, .range 101 18446744073709551615), (16, .const 100), (6, .const 1), (1, .accCount), (2,
        .const 0), (0, .inputPtr 0 0)], affRels := [], stackSlots := [], boxSlots := [] }), (10, {
        entries := [(9, .range 0 100), (16, .const 100), (6, .const 1), (1, .accCount), (2, .const 0), (0,
        .inputPtr 0 0)], affRels := [], stackSlots := [], boxSlots := [] }), (11, {
        entries := [(9, .range 5 18446744073709551615), (18, .const 4), (6, .const 0), (1, .accCount), (2,
        .const 0), (0, .inputPtr 0 0)], affRels := [], stackSlots := [], boxSlots := [] }), (12, {
        entries := [(9, .range 0 4), (18, .const 4), (6, .const 0), (1, .accCount), (2, .const 0), (0,
        .inputPtr 0 0)], affRels := [], stackSlots := [], boxSlots := [] }), (13, {
        entries := [(21, .range 0 4), (10, .range 0 4), (9, .range 0 18446744073709551615), (18, .const 4), (6,
        .const 0), (1, .accCount), (2, .const 0), (0, .inputPtr 0 0)], affRels := [], stackSlots := [],
        boxSlots := [] }), (14, {
        entries := [(21, .const 0), (10, .range 0 4), (9, .range 0 18446744073709551615), (18, .const 4), (6,
        .const 0), (1, .accCount), (2, .const 0), (0, .inputPtr 0 0)], affRels := [], stackSlots := [],
        boxSlots := [] }), (15, {
        entries := [(21, .range 1 4), (10, .range 0 4), (9, .range 0 18446744073709551615), (18, .const 4), (6,
        .const 0), (1, .accCount), (2, .const 0), (0, .inputPtr 0 0)], affRels := [], stackSlots := [],
        boxSlots := [] })], summary := {
        calleeParams := #[0], calleeEntry := {
          entries := [(0, .inputPtr 0 0)], affRels := [], stackSlots := [], boxSlots := [] },
          calleeRetVal := .range 0 2, calleeInit := [], calleeWrites := [], entryClean := false,
          preservesAccClean := false }, writtenBlocks := [], calleeWritesEq0 := [], calleeWritesNe0 := [],
          nonDupParamsEq0 := [], acc0NonDupEq0 := false, boxWrittenBlocks := [], calleeBoxWrites := [],
          calleeBoxWritesEq0 := [], calleeBoxWritesNe0 := [] }, helpers := [], useAccWalk := true }

def labelWitness : LabelTableWitness :=
  ⟨wholeInsns.toList, [], 0,
   [("bb2", 29), ("bb14", 26), ("bb15", 21), ("bb13", 20), ("bb3", 19), ("bb12", 18),
    ("bb11", 16), ("bb6", 15), ("bb7", 13), ("bb4", 10), ("bb10", 9), ("bb9", 7),
    ("bb8", 6), ("bb5", 5), ("bb1", 2), ("entrypoint", 0)], 31, by decide +kernel⟩

def textWitness : TextChunkWitness labelWitness.finalLabels
    (if optProg.rodata.size > 0 then 8 else 0) optProg.rodata.size :=
  ⟨wholeInsns.toList, 0, 31,
   match encodeSegment labelWitness.finalLabels (if optProg.rodata.size > 0 then 8 else 0)
       optProg.rodata.size 0 wholeInsns.toList with
   | .ok (b, _) => b | .error _ => ByteArray.empty, rfl⟩

def elfBytes : ByteArray :=
  ElfReplay.elfHeaderPrefix optProg.rodata textWitness.bytes.size ++ textWitness.bytes ++
    ElfReplay.elfSectionSuffix optProg.rodata textWitness.bytes.size

end LeanSVM.Svm.RealBytesChainCertData
