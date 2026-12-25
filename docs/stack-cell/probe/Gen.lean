import LeanSVM.SBPF.ELF
open LeanSVM.SBPF

def lo : UInt64 := 0x200000000
def above : UInt64 := 0x200001000
def top : UInt64 := 0x200040000

def fail (c : Int32) : List Insn := [.alu64Imm .mov .r0 c, .exit]

/- every word of [a,b) is zero, else return `code` -/
def scanZero (n : String) (a b : UInt64) (code : Int32) : List Insn :=
  [.lddw .r6 a, .lddw .r7 b, .label (n ++ "_l"), .ldx .b8 .r3 .r6 0, .jccImm .eq .r3 0 (n ++ "_ok")] ++ fail code ++
  [.label (n ++ "_ok"), .alu64Imm .add .r6 8, .jccReg .lt .r6 .r7 (n ++ "_l")]
def fill (n : String) (a b : UInt64) : List Insn :=
  [.lddw .r6 a, .lddw .r7 b, .label (n ++ "_l"), .stx .b8 .r6 .r6 0, .alu64Imm .add .r6 8, .jccReg .lt .r6 .r7 (n ++ "_l")]
def checkFill (n : String) (a b : UInt64) (code : Int32) : List Insn :=
  [.lddw .r6 a, .lddw .r7 b, .label (n ++ "_l"), .ldx .b8 .r3 .r6 0, .jccReg .eq .r3 .r6 (n ++ "_ok")] ++ fail code ++
  [.label (n ++ "_ok"), .alu64Imm .add .r6 8, .jccReg .lt .r6 .r7 (n ++ "_l")]

def logR10 (tag : Int32) : List Insn :=
  [.alu64Imm .mov .r1 tag, .alu64Reg .mov .r2 .r10, .alu64Imm .mov .r3 0, .alu64Imm .mov .r4 0,
   .alu64Imm .mov .r5 0, .callSyscall "sol_log_64_"]

/- a callee: log r10, the new frame still holds the pattern (call zeroes nothing) -/
def newFrame (n : String) : List Insn :=
  [.alu64Reg .mov .r3 .r10, .alu64Imm .add .r3 (-8), .ldx .b8 .r4 .r3 0, .jccReg .eq .r4 .r3 (n ++ "_a")] ++ fail 3 ++
  [.label (n ++ "_a"), .alu64Reg .mov .r3 .r10, .alu64Imm .add .r3 (-4096), .ldx .b8 .r4 .r3 0,
   .jccReg .eq .r4 .r3 (n ++ "_b")] ++ fail 3 ++ [.label (n ++ "_b")]

def mode0 : List Insn :=
  [.label "m0"] ++ scanZero "z0" lo top 1 ++ fill "f0" above top ++
  -- unaligned access across a frame boundary
  [.lddw .r2 0x200001FFC, .lddw .r3 0x1122334455667788, .stx .b8 .r2 .r3 0, .ldx .b8 .r4 .r2 0,
   .jccReg .eq .r4 .r3 "s_ok"] ++ fail 2 ++ [.label "s_ok"] ++ fill "f1" 0x200001FF8 0x200002008 ++
  logR10 0 ++ [.callLocal "d1"] ++
  [.jccImm .eq .r0 0 "d_ok", .exit, .label "d_ok"] ++
  -- syscalls writing into the upper region
  [.lddw .r1 0x200030000, .lddw .r2 0x200020000, .alu64Imm .mov .r3 32, .callSyscall "sol_memcpy_",
   .lddw .r2 0x200030000, .ldx .b8 .r3 .r2 0, .lddw .r4 0x200020000, .jccReg .eq .r3 .r4 "cp_ok"] ++ fail 4 ++
  [.label "cp_ok", .lddw .r1 0x200038000, .callSyscall "sol_get_clock_sysvar", .jccImm .eq .r0 0 "cl_ok"] ++ fail 5 ++
  [.label "cl_ok"] ++ fill "f2" 0x200030000 0x200030020 ++ fill "f3" 0x200038000 0x200038028 ++
  checkFill "c0" above top 6 ++ fail 0

def cpi : List Insn :=
  [.label "m6"] ++ scanZero "z6" lo top 1 ++ fill "f6" above top ++
  -- SolInstruction at r10-64, inner data (mode 0) at r10-72
  [.stImm .b8 .r10 (-72) 0, .alu64Reg .mov .r2 .r9, .alu64Imm .add .r2 24, .stx .b8 .r10 .r2 (-64),
   .alu64Reg .mov .r3 .r10, .alu64Imm .add .r3 (-80), .stx .b8 .r10 .r3 (-56), .stImm .b8 .r10 (-48) 0,
   .alu64Reg .mov .r4 .r10, .alu64Imm .add .r4 (-72), .stx .b8 .r10 .r4 (-40), .stImm .b8 .r10 (-32) 8,
   .alu64Reg .mov .r1 .r10, .alu64Imm .add .r1 (-64), .alu64Reg .mov .r2 .r3, .alu64Imm .mov .r3 0,
   .alu64Imm .mov .r4 0, .alu64Imm .mov .r5 0, .callSyscall "sol_invoke_signed_c",
   .jccImm .eq .r0 0 "cpi_ok"] ++ fail 8 ++ [.label "cpi_ok"] ++ checkFill "c6" above top 6 ++ fail 0

def rec_ (depth : Int32) (n : String) : List Insn :=
  [.label n, .alu64Imm .mov .r1 depth, .callLocal "rec", .alu64Reg .mov .r6 .r0, .alu64Imm .mov .r1 99,
   .alu64Reg .mov .r2 .r6, .alu64Imm .mov .r3 0, .alu64Imm .mov .r4 0, .alu64Imm .mov .r5 0,
   .callSyscall "sol_log_64_", .lddw .r2 top, .jccReg .eq .r6 .r2 (n ++ "_ok")] ++ fail 7 ++ [.label (n ++ "_ok")] ++ fail 0

def prog : List Insn :=
  -- r9 = input pointer; data = 8 bytes at +16, program id at +24
  [.ldx .b8 .r3 .r1 0, .jccImm .eq .r3 0 "plain", .alu64Reg .mov .r9 .r2, .alu64Imm .add .r9 (-16), .ja "m6", .label "plain",
   .alu64Reg .mov .r9 .r1, .ldx .b1 .r2 .r1 16,
   .jccImm .eq .r2 0 "m0", .jccImm .eq .r2 1 "m1", .jccImm .eq .r2 2 "m2", .jccImm .eq .r2 3 "m3",
   .jccImm .eq .r2 4 "m4", .jccImm .eq .r2 5 "m5", .jccImm .eq .r2 6 "m6", .jccImm .eq .r2 7 "m7"] ++ fail 9 ++
  mode0 ++ rec_ 62 "m1" ++ rec_ 63 "m2" ++
  [.label "m3", .lddw .r2 0x20003FFF9, .stImm .b8 .r2 0 1] ++ fail 0 ++
  [.label "m4", .lddw .r2 0x1FFFFFFF8, .ldx .b8 .r3 .r2 0] ++ fail 0 ++
  [.label "m5", .lddw .r2 0x200020000, .stImm .b8 .r2 0 1] ++ scanZero "z5" lo top 1 ++ fail 0 ++
  cpi ++
  [.label "m7", .lddw .r2 0x200040000, .stImm .b1 .r2 0 1] ++ fail 0 ++
  -- three nested calls
  [.label "d1"] ++ newFrame "n1" ++ logR10 1 ++ [.callLocal "d2", .exit] ++
  [.label "d2"] ++ newFrame "n2" ++ logR10 2 ++ [.callLocal "d3", .exit] ++
  [.label "d3"] ++ newFrame "n3" ++ logR10 3 ++ [.alu64Imm .mov .r0 0, .exit] ++
  -- rec(n): r10 of the deepest frame
  [.label "rec", .jccImm .eq .r1 0 "rec_end", .alu64Imm .add .r1 (-1), .callLocal "rec", .exit,
   .label "rec_end", .alu64Reg .mov .r0 .r10, .exit]

def main (args : List String) : IO Unit := do
  match emitElf prog.toArray ByteArray.empty with
  | .ok (elf, _) => IO.FS.writeBinFile args.head! elf; IO.println s!"wrote {elf.size} bytes"
  | .error e => throw (IO.userError e)
