/-
  LeanSVM.Compiler.LowerProofs
  The semantics of `SbfIR`, and facts about its states that the lowering and the backend proofs share.
-/
import LeanSVM.Compiler.IR
import LeanSVM.Compiler.Lower
import LeanSVM.Compiler.Validate
import LeanSVM.Compiler.CodeGen
import LeanSVM.Compiler.Proofs

namespace LeanSVM.Compiler.LowerProofs

open LeanSVM.SBPF
open LeanSVM.Compiler
open LeanSVM.Compiler.Proofs

deriving instance DecidableEq for Stmt, Term, Block

instance : BEq Block := ⟨fun a b => decide (a = b)⟩

instance : LawfulBEq Block where
  eq_of_beq h := of_decide_eq_true h
  rfl := decide_eq_true rfl

/-! ## The semantics of `SbfIR` -/

/-- Runtime state of an `SbfIR` execution: SSA virtual registers, byte-addressable flat memory,
    stack frame pointer (`r10`), and `.rodata` base virtual address. -/
structure IRState where
  vregs      : VReg → UInt64
  mem        : UInt64 → UInt8
  stackPtr   : UInt64
  rodataBase : UInt64
  /-- Immutable `.rodata` pool image (`Program.rodata`) read by `.rodataLoad` (lean-svm#47). No
      statement, store, call or syscall ever changes it. -/
  rodataBytes : ByteArray

def IRState.setVReg (st : IRState) (r : VReg) (v : UInt64) : IRState :=
  { st with vregs := fun r' => if r' == r then v else st.vregs r' }

def IRState.setMem (st : IRState) (m : UInt64 → UInt8) : IRState :=
  { st with mem := m }

@[simp] theorem IRState.setVReg_same (st : IRState) (r : VReg) (v : UInt64) :
    (st.setVReg r v).vregs r = v := by
  simp [IRState.setVReg]

@[simp] theorem IRState.setVReg_ne (st : IRState) (r r' : VReg) (v : UInt64) (h : r' ≠ r) :
    (st.setVReg r v).vregs r' = st.vregs r' := by
  simp [IRState.setVReg, h]

@[simp] theorem IRState.setVReg_mem (st : IRState) (r : VReg) (v : UInt64) :
    (st.setVReg r v).mem = st.mem := rfl

@[simp] theorem IRState.setVReg_stackPtr (st : IRState) (r : VReg) (v : UInt64) :
    (st.setVReg r v).stackPtr = st.stackPtr := rfl

@[simp] theorem IRState.setVReg_rodata (st : IRState) (r : VReg) (v : UInt64) :
    (st.setVReg r v).rodataBase = st.rodataBase := rfl

@[simp] theorem IRState.setVReg_rodataBytes (st : IRState) (r : VReg) (v : UInt64) :
    (st.setVReg r v).rodataBytes = st.rodataBytes := rfl

@[simp] theorem IRState.setMem_rodataBytes (st : IRState) (m : UInt64 → UInt8) :
    (st.setMem m).rodataBytes = st.rodataBytes := rfl

@[simp] theorem IRState.setMem_vregs (st : IRState) (m : UInt64 → UInt8) :
    (st.setMem m).vregs = st.vregs := rfl

@[simp] theorem IRState.setMem_mem (st : IRState) (m : UInt64 → UInt8) :
    (st.setMem m).mem = m := rfl

@[simp] theorem IRState.setMem_stackPtr (st : IRState) (m : UInt64 → UInt8) :
    (st.setMem m).stackPtr = st.stackPtr := rfl

@[simp] theorem IRState.setMem_rodata (st : IRState) (m : UInt64 → UInt8) :
    (st.setMem m).rodataBase = st.rodataBase := rfl

/-- Apply a list of `(param, value)` bindings to `st` (used for parallel SSA block-parameter transfer). -/
def bindParallelVals (st : IRState) : List (VReg × UInt64) → IRState
  | [] => st
  | (p, v) :: rest => bindParallelVals (st.setVReg p v) rest

/-- Parallel SSA block-parameter binding: evaluates ALL `args` in the pre-state `st` before
    updating `params`, matching `CodeGen.emitParallelLocMoves`. -/
def bindBlockParams (params args : Array VReg) (st : IRState) : IRState :=
  bindParallelVals st (params.toList.zip (args.toList.map st.vregs))

@[simp] theorem bindParallelVals_mem (st : IRState) (bs : List (VReg × UInt64)) :
    (bindParallelVals st bs).mem = st.mem := by
  induction bs generalizing st with
  | nil => rfl
  | cons kv rest ih =>
    rcases kv with ⟨p, v⟩
    exact ih (st.setVReg p v)

@[simp] theorem bindParallelVals_stackPtr (st : IRState) (bs : List (VReg × UInt64)) :
    (bindParallelVals st bs).stackPtr = st.stackPtr := by
  induction bs generalizing st with
  | nil => rfl
  | cons kv rest ih =>
    rcases kv with ⟨p, v⟩
    exact ih (st.setVReg p v)

@[simp] theorem bindParallelVals_rodata (st : IRState) (bs : List (VReg × UInt64)) :
    (bindParallelVals st bs).rodataBase = st.rodataBase := by
  induction bs generalizing st with
  | nil => rfl
  | cons kv rest ih =>
    rcases kv with ⟨p, v⟩
    exact ih (st.setVReg p v)

@[simp] theorem bindParallelVals_rodataBytes (st : IRState) (bs : List (VReg × UInt64)) :
    (bindParallelVals st bs).rodataBytes = st.rodataBytes := by
  induction bs generalizing st with
  | nil => rfl
  | cons kv rest ih =>
    rcases kv with ⟨p, v⟩
    exact ih (st.setVReg p v)

theorem bindParallelVals_vregs_not_mem (st : IRState) (bs : List (VReg × UInt64)) (v : VReg)
    (hNot : ∀ p u, (p, u) ∈ bs → p ≠ v) :
    (bindParallelVals st bs).vregs v = st.vregs v := by
  induction bs generalizing st with
  | nil => rfl
  | cons kv rest ih =>
    rcases kv with ⟨p, u⟩
    have hpv : v ≠ p := (hNot p u (List.mem_cons_self ..)).symm
    have hRest : ∀ p' u', (p', u') ∈ rest → p' ≠ v :=
      fun p' u' hm => hNot p' u' (List.mem_cons_of_mem _ hm)
    rw [bindParallelVals, ih (st.setVReg p u) hRest, IRState.setVReg_ne st p v u hpv]

theorem bindParallelVals_vregs_mem_nodup (st : IRState) (ps : List VReg) (vs : List UInt64)
    (hLen : ps.length = vs.length) (hNoDup : listNoDup ps = true)
    (i : Nat) (hi : i < ps.length) :
    (bindParallelVals st (ps.zip vs)).vregs ps[i] = vs[i]'(by omega) := by
  induction ps generalizing st vs i with
  | nil => exact absurd hi (Nat.not_lt_zero i)
  | cons p rest ih =>
    cases vs with
    | nil => simp at hLen
    | cons u us =>
      simp only [listNoDup, Bool.and_eq_true, Bool.not_eq_true'] at hNoDup
      rcases hNoDup with ⟨hNotIn, hNoDupRest⟩
      simp only [List.zip_cons_cons, bindParallelVals]
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero]
        have hNotMem : ∀ p' u', (p', u') ∈ rest.zip us → p' ≠ p := by
          intro p' u' hmem hEq
          subst hEq
          have hc : rest.contains p' = true := List.contains_iff_mem.mpr (List.of_mem_zip hmem).1
          rw [hNotIn] at hc; cases hc
        rw [bindParallelVals_vregs_not_mem _ _ _ hNotMem, IRState.setVReg_same]
      | succ j =>
        simp only [List.getElem_cons_succ]
        have hj : j < rest.length := Nat.lt_of_succ_lt_succ hi
        exact ih (st.setVReg p u) us (by simp at hLen; exact hLen) hNoDupRest j hj

@[simp] theorem bindBlockParams_empty (st : IRState) :
    bindBlockParams #[] #[] st = st := rfl

@[simp] theorem bindBlockParams_singleton (p a : VReg) (st : IRState) :
    bindBlockParams #[p] #[a] st = st.setVReg p (st.vregs a) := rfl

-- `rodataByte` is defined in `LeanSVM.SBPF.IsaSemantics` (same namespace).

/-- Value of `.rodataLoad sz _ idx roOff n` over the immutable pool image `ro` (lean-svm#47):
    the little-endian zero-extended `sz`-wide element at pool offset `roOff + idx * stride` when
    `idx < n`, and `0` otherwise. Offsets are exact naturals (no wraparound) and no mutable
    memory is consulted. -/
def rodataLoadVal (ro : ByteArray) (sz : MemSize) (roOff : UInt32) (n : Nat) (idx : UInt64) : UInt64 :=
  if idx.toNat < n then
    loadBytes (fun a => rodataByte ro (roOff.toNat + idx.toNat * rodataStride sz + a.toNat)) 0 sz
  else 0

@[simp] theorem rodataLoadVal_oob (ro : ByteArray) (sz : MemSize) (roOff : UInt32) (n : Nat)
    (idx : UInt64) (h : n ≤ idx.toNat) : rodataLoadVal ro sz roOff n idx = 0 := by
  simp [rodataLoadVal, Nat.not_lt.mpr h]

/-- Small-step operational semantics of a single `SbfIR` statement.
    Returns `none` on hardware-trapping division/modulo by zero or external calls/syscalls. -/
def evalIRStmt (s : Stmt) (st : IRState) : Option IRState :=
  match s with
  | .constImm d val => some (st.setVReg d val)
  | .constRodata d off => some (st.setVReg d (st.rodataBase + off.toUInt64))
  | .mov d src => some (st.setVReg d (st.vregs src))
  | .binOp op d l r =>
    if (op == .div64 || op == .mod64) && st.vregs r == 0 then none
    else if (op == .div32 || op == .mod32) && (st.vregs r).toUInt32 == 0 then none
    else some (st.setVReg d (evalBinOp op (st.vregs l) (st.vregs r)))
  | .binImm op d l imm =>
    if (op == .div64 || op == .mod64) && signExt32 imm == 0 then none
    else if (op == .div32 || op == .mod32) && imm.toUInt32 == 0 then none
    else some (st.setVReg d (evalBinImm op (st.vregs l) imm))
  | .neg64 d src => some (st.setVReg d (0 - st.vregs src))
  | .cmp op d l r =>
    some (st.setVReg d (if op.evalU64 (st.vregs l) (st.vregs r) then 1 else 0))
  | .load sz d base off =>
    some (st.setVReg d (loadBytes st.mem (st.vregs base + signExt16 off) sz))
  | .store sz base off val =>
    some (st.setMem (storeBytes st.mem (st.vregs base + signExt16 off) sz (st.vregs val)))
  | .storeImm sz base off imm =>
    some (st.setMem (storeBytes st.mem (st.vregs base + signExt16 off) sz (signExt32 imm)))
  | .alloc d size =>
    let total := evalBinImm .add64 (loadBytes st.mem stackCell .b8) size
    some ((st.setMem (storeBytes st.mem stackCell .b8 total)).setVReg d (stackCell - total))
  | .loadStack sz d off =>
    some (st.setVReg d (loadBytes st.mem (st.stackPtr + signExt16 off) sz))
  | .storeStack sz off val =>
    some (st.setMem (storeBytes st.mem (st.stackPtr + signExt16 off) sz (st.vregs val)))
  | .storeStackImm sz off imm =>
    some (st.setMem (storeBytes st.mem (st.stackPtr + signExt16 off) sz (signExt32 imm)))
  | .stackAddr d off =>
    some (st.setVReg d (st.stackPtr + signExt16 off))
  | .syscall .. | .call .. | .callTagWord .. => none
  | .rodataLoad sz d idx roOff n =>
    some (st.setVReg d (rodataLoadVal st.rodataBytes sz roOff n (st.vregs idx)))

/-- Sequential evaluation of a list of `SbfIR` statements. -/
def evalIRStmts : List Stmt → IRState → Option IRState
  | [], st => some st
  | s :: rest, st =>
    match evalIRStmt s st with
    | some st' => evalIRStmts rest st'
    | none => none

@[simp] theorem evalIRStmts_nil (st : IRState) : evalIRStmts [] st = some st := rfl

@[simp] theorem evalIRStmts_cons (s : Stmt) (rest : List Stmt) (st : IRState) :
    evalIRStmts (s :: rest) st =
      match evalIRStmt s st with
      | some st' => evalIRStmts rest st'
      | none => none := rfl

/-- Outcome of evaluating a basic block terminator. -/
inductive IRTermResult where
  | jump (target : BlockId) (args : Array VReg)
  | ret (val : UInt64)
  | trap
  | retTagWord (tag word : UInt64)

/-- Operational semantics of a block terminator `Term`. -/
def evalIRTerm (t : Term) (st : IRState) : IRTermResult :=
  match t with
  | .jmp tgt args => .jump tgt args
  | .br cond tBlk tArgs eBlk eArgs =>
    if st.vregs cond != 0 then .jump tBlk tArgs else .jump eBlk eArgs
  | .brCmp op l r tBlk tArgs eBlk eArgs =>
    if op.evalU64 (st.vregs l) (st.vregs r) then .jump tBlk tArgs else .jump eBlk eArgs
  | .brCmpImm op l imm tBlk tArgs eBlk eArgs =>
    if op.evalU64 (st.vregs l) (signExt32 imm) then .jump tBlk tArgs else .jump eBlk eArgs
  | .ret v => .ret (st.vregs v)
  | .unreach => .trap
  | .retTagWord t w => .retTagWord (st.vregs t) (st.vregs w)

/-! ## Straight-line statements on the machine -/

/-- True iff `s` is an intra-procedural straight-line `SbfIR` statement (no external call/syscall
    and no internal branch diamond). -/
def isStraightIRStmt : Stmt → Bool
  | .constImm _ _ | .constRodata _ _ | .mov _ _ | .binOp _ _ _ _ | .binImm _ _ _ _
  | .neg64 _ _ | .load _ _ _ _ | .store _ _ _ _ | .storeImm _ _ _ _
  | .loadStack _ _ _ | .storeStack _ _ _ | .storeStackImm _ _ _ | .stackAddr _ _ | .alloc _ _ => true
  | .cmp .. | .syscall .. | .call .. | .callTagWord .. => false
  | .rodataLoad .. => false -- needs the `.rodata` mirror side condition: handled on its own path

/-- Live-set backward step matching `checkStmtsBackward` for a single statement `s`. -/
def liveBeforeStmt (s : Stmt) (liveAfter : List VReg) : List VReg :=
  (liveAfter.filter (fun u => !s.defRegs.contains u)) ++
  (s.usedRegs.toList.filter (fun u => !liveAfter.contains u || s.defRegs.contains u))

/-- Soundness of `CodeGen.emitStmt` on `.constRodata` (completing `Proofs.lean`'s straight-line set). -/
theorem emitStmt_constRodata_sound (f : Func) (alloc : AllocResult) (dst : VReg) (roOff : UInt32)
    (cnt : Nat) (st : MachState)
    (hDstNotImm : ∀ v, getLoc alloc dst ≠ .imm v)
    (hDstNotR10 : getLoc alloc dst ≠ .reg Reg.r10) :
    let (insns, _) := emitStmt f alloc (.constRodata dst roOff) cnt #[]
    let st' := execStraight insns.toList st
    readLoc st' (getLoc alloc dst) = st.rodataBase + roOff.toUInt64 ∧
    (∀ r', r' ≠ Reg.r0 → Loc.reg r' ≠ getLoc alloc dst → st'.regs r' = st.regs r') ∧
    st'.regs Reg.r10 = st.regs Reg.r10 ∧
    st'.rodataBase = st.rodataBase ∧
    (∀ dr, getLoc alloc dst = .reg dr → st'.mem = st.mem) := by
  unfold emitStmt emitStmtWith
  dsimp only
  cases hloc : getLoc alloc dst with
  | imm v => exact absurd hloc (hDstNotImm v)
  | reg dr =>
    have hdrR10 : dr ≠ Reg.r10 := fun h => hDstNotR10 (hloc.trans (congrArg Loc.reg h))
    simp only [Array.toList_push, List.nil_append, execStraight_cons, execStraight_nil,
      execInsn, readLoc, setReg_same, setReg_mem, setReg_rodata]
    refine ⟨trivial, ?_, setReg_ne st dr Reg.r10 _ hdrR10.symm, trivial, fun _ _ => trivial⟩
    intro r' _ hne
    exact setReg_ne st dr r' _ (fun h => hne (congrArg Loc.reg h))
  | stack off =>
    simp only [Array.toList_push, List.nil_append, List.cons_append, execStraight_cons, execStraight_nil,
      execInsn, readLoc, setMem_regs, setMem_mem, setReg_same, setReg_mem, setReg_rodata,
      setMem_rodata]
    have hR10Ne : Reg.r10 ≠ Reg.r0 := by decide
    refine ⟨?_, ?_, setReg_ne st Reg.r0 Reg.r10 _ hR10Ne, trivial, fun dr hd => by cases hd⟩
    · rw [setReg_ne st Reg.r0 Reg.r10 _ hR10Ne, loadBytes_storeBytes_b8_same]
    · intro r' hr0 _; exact setReg_ne st Reg.r0 r' _ hr0

/-- Every instruction in `execStraight` unconditionally preserves `rodataBase`. -/
theorem execStraight_rodata (insns : List Insn) (st : MachState) :
    (execStraight insns st).rodataBase = st.rodataBase := by
  induction insns generalizing st with
  | nil => rfl
  | cons i rest ih =>
    rw [execStraight_cons, ih]
    cases i <;> simp only [execInsn] <;> (try split) <;> rfl

/-- Non-memory-writing `SbfIR` statement predicate. -/
def stmtIsNonMem : Stmt → Bool
  | .store .. | .storeImm .. | .storeStack .. | .storeStackImm .. | .alloc .. => false
  | _ => true

/-- Any `Stmt` whose `defRegs` do not hold `r` leaves `st.vregs r` unchanged. -/
theorem evalIRStmt_vreg_of_defReg_ne (s : Stmt) (st st' : IRState) (r : VReg)
    (hNe : r ∉ s.defRegs) (hExec : evalIRStmt s st = some st') :
    st'.vregs r = st.vregs r := by
  cases s with
  | store _ _ _ _ | storeImm _ _ _ _ | storeStack _ _ _ | storeStackImm _ _ _ =>
    simp only [evalIRStmt, Option.some.injEq] at hExec
    rw [← hExec]; rfl
  | syscall _ _ _ | call _ _ _ | callTagWord _ _ _ _ =>
    simp only [evalIRStmt] at hExec; cases hExec
  | constImm d _ | constRodata d _ | mov d _ | neg64 d _ | cmp _ d _ _ | load _ d _ _
  | loadStack _ d _ | stackAddr d _ | rodataLoad _ d _ _ _ =>
    simp only [Stmt.defRegs, List.mem_singleton] at hNe
    simp only [evalIRStmt, Option.some.injEq] at hExec
    rw [← hExec, IRState.setVReg_ne _ d r _ hNe]
  | alloc d _ =>
    simp only [Stmt.defRegs, List.mem_singleton] at hNe
    simp only [evalIRStmt, Option.some.injEq] at hExec
    rw [← hExec, IRState.setVReg_ne _ d r _ hNe]
    rfl
  | binOp _ d _ _ | binImm _ d _ _ =>
    simp only [Stmt.defRegs, List.mem_singleton] at hNe
    simp only [evalIRStmt] at hExec
    split at hExec
    · cases hExec
    · split at hExec
      · cases hExec
      · simp only [Option.some.injEq] at hExec
        rw [← hExec, IRState.setVReg_ne _ d r _ hNe]

end LeanSVM.Compiler.LowerProofs
