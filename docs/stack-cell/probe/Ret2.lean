import LeanSVM.SBPF.ELF
open LeanSVM.SBPF

/- Does the caller read what the callee left in r1..r5? Return code 0: yes. -/
def set (r : Reg) (v : Int32) : Insn := .alu64Imm .mov r v
def expect (r : Reg) (v code : Int32) (n : String) : List Insn :=
  [.jccImm .eq r v n, .alu64Imm .mov .r0 code, .exit, .label n]

def regs : List Insn := [set .r0 7, set .r1 11, set .r2 12, set .r3 13, set .r4 14, set .r5 15]

def prog : List Insn :=
  [.callLocal "f"] ++ expect .r0 7 1 "a0" ++ expect .r1 11 2 "a1" ++ expect .r2 12 3 "a2" ++ expect .r3 13 4 "a3" ++
    expect .r4 14 5 "a4" ++ expect .r5 15 6 "a5" ++
  -- two levels: the inner callee sets them, the outer one returns at once
  [set .r1 0, .callLocal "g"] ++ expect .r1 11 7 "b1" ++ [set .r0 0, .exit] ++
  [.label "f"] ++ regs ++ [.exit] ++
  [.label "g", .callLocal "f", .exit]

def main (args : List String) : IO Unit := do
  match emitElf prog.toArray ByteArray.empty with
  | .ok (elf, _) => IO.FS.writeBinFile args.head! elf; IO.println s!"wrote {elf.size} bytes"
  | .error e => throw (IO.userError e)
