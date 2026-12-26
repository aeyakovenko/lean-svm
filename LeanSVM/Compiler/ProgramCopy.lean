/-
  LeanSVM.Compiler.ProgramCopy
  Private structural copy of an IR program (`aeyakovenko/lean-svm#91`).

  Handing a value to `Task.spawn` makes the Lean runtime switch every object reachable from it to
  atomic reference counting, for the rest of the process. If the certification worker received
  the lowered program itself, every later stage on the calling thread would pay that cost on the
  program it keeps using. `Program.privateCopy` rebuilds the blocks, statements, terminators and
  labels of a program as fresh heap objects, so the worker gets a copy that shares no mutable
  structure with the original. In the logic it is the identity (`Program.privateCopy_eq`), so it
  only ever appears on the runtime side of a `@[csimp]` equation.

  `fresh` is an out-of-line identity. Passing one field of each constructor through it keeps the
  compiler from recognising the rebuilt constructor as the matched value and returning that.
-/
import LeanSVM.Compiler.IR
import LeanSVM.Verify.Hygiene

namespace LeanSVM.Compiler.ProgramCopy

/-- Out-of-line identity, opaque to the code generator's constructor-reuse simplification. -/
@[noinline] def fresh {α : Type} (a : α) : α := a

theorem fresh_eq {α : Type} (a : α) : fresh a = a := rfl

/-- A string with the same contents in a fresh buffer. Appending to an opaque empty prefix
    always allocates, and the code generator cannot fold the append away. -/
def copyString (s : String) : String := fresh "" ++ s

theorem copyString_eq (s : String) : copyString s = s := by
  unfold copyString
  rw [fresh_eq, String.empty_append]

/-- A fresh array holding the same registers (registers are unboxed scalars). -/
def copyRegs (rs : Array VReg) : Array VReg := rs.map fresh

theorem copyRegs_eq (rs : Array VReg) : copyRegs rs = rs := by
  unfold copyRegs
  have h : (fresh : VReg → VReg) = id := funext fresh_eq
  rw [h, Array.map_id]

def copyStmt : Stmt → Stmt
  | .constImm dst val => .constImm (fresh dst) val
  | .constRodata dst roOff => .constRodata (fresh dst) roOff
  | .mov dst src => .mov (fresh dst) src
  | .binOp op dst lhs rhs => .binOp op (fresh dst) lhs rhs
  | .binImm op dst lhs imm => .binImm op (fresh dst) lhs imm
  | .neg64 dst src => .neg64 (fresh dst) src
  | .cmp op dst lhs rhs => .cmp op (fresh dst) lhs rhs
  | .load sz dst base off => .load sz (fresh dst) base off
  | .store sz base off val => .store sz (fresh base) off val
  | .storeImm sz base off imm => .storeImm sz (fresh base) off imm
  | .loadStack sz dst stackOff => .loadStack sz (fresh dst) stackOff
  | .storeStack sz stackOff val => .storeStack sz stackOff (fresh val)
  | .storeStackImm sz stackOff imm => .storeStackImm sz (fresh stackOff) imm
  | .stackAddr dst stackOff => .stackAddr (fresh dst) stackOff
  | .syscall dst? sym args => .syscall (dst?.map fresh) (copyString sym) (copyRegs args)
  | .call dst? fnLabel args => .call (dst?.map fresh) (copyString fnLabel) (copyRegs args)
  | .rodataLoad sz dst idx roOff nElems => .rodataLoad sz (fresh dst) idx roOff nElems
  | .alloc dst size => .alloc (fresh dst) size
  | .callTagWord tag word fnLabel args =>
    .callTagWord (fresh tag) (fresh word) (copyString fnLabel) (copyRegs args)

theorem option_map_fresh (o : Option VReg) : o.map fresh = o := by
  cases o with
  | none => rfl
  | some r => rfl

theorem copyStmt_eq (s : Stmt) : copyStmt s = s := by
  cases s
  all_goals simp only [copyStmt, fresh_eq, option_map_fresh, copyString_eq, copyRegs_eq]

def copyTerm : Term → Term
  | .jmp target args => .jmp target (copyRegs args)
  | .br cond tBlk tArgs eBlk eArgs => .br cond tBlk (copyRegs tArgs) eBlk (copyRegs eArgs)
  | .brCmp op lhs rhs tBlk tArgs eBlk eArgs =>
    .brCmp op lhs rhs tBlk (copyRegs tArgs) eBlk (copyRegs eArgs)
  | .brCmpImm op lhs imm tBlk tArgs eBlk eArgs =>
    .brCmpImm op lhs imm tBlk (copyRegs tArgs) eBlk (copyRegs eArgs)
  | .ret val => .ret (fresh val)
  | .unreach => .unreach
  | .retTagWord tag word => .retTagWord (fresh tag) (fresh word)

theorem copyTerm_eq (t : Term) : copyTerm t = t := by
  cases t
  all_goals simp only [copyTerm, fresh_eq, copyRegs_eq]

def copyBlock (b : Block) : Block :=
  { id := b.id, params := copyRegs b.params, stmts := b.stmts.map copyStmt, term := copyTerm b.term }

theorem copyBlock_eq (b : Block) : copyBlock b = b := by
  unfold copyBlock
  have h : copyStmt = id := funext copyStmt_eq
  rw [copyRegs_eq, h, Array.map_id, copyTerm_eq]

def copyFunc (f : Func) : Func :=
  { name := copyString f.name, labelPrefix := copyString f.labelPrefix, isEntry := f.isEntry,
    params := copyRegs f.params, blocks := f.blocks.map copyBlock,
    stackAllocBytes := f.stackAllocBytes, nextVReg := f.nextVReg }

theorem copyFunc_eq (f : Func) : copyFunc f = f := by
  unfold copyFunc
  have h : copyBlock = id := funext copyBlock_eq
  rw [copyString_eq, copyString_eq, copyRegs_eq, h, Array.map_id]

end LeanSVM.Compiler.ProgramCopy

namespace LeanSVM.Compiler

open ProgramCopy in
/-- The same program rebuilt from fresh functions, blocks, statements and labels. The read-only
    data pool and its table certificate are immutable leaves and stay shared. -/
def Program.privateCopy (p : Program) : Program :=
  { entry := copyFunc p.entry, helpers := p.helpers.map copyFunc, rodata := p.rodata,
    rodataTables := p.rodataTables }

open ProgramCopy in
/-- The private copy is the program itself. -/
theorem ProgramCopy.privateCopy_eq (p : Program) : p.privateCopy = p := by
  unfold Program.privateCopy
  have h : copyFunc = id := funext copyFunc_eq
  rw [copyFunc_eq, h, Array.map_id]

end LeanSVM.Compiler

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.ProgramCopy."
