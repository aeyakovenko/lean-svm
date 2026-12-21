/-
  LeanSVM.Compiler.DataLenBoundsVC
  Kernel-verified Read/Write Data-Length Bounds VC on compiled SbfIR programs
  (`aeyakovenko/lean-svm#136`).

  Tracks an abstract pointer and account-data-length domain (`PtrKind`, `DataLenEnv`) per basic
  block across entry and helper functions:
  - `slotBase slot + 88` (`ABI.accDataOffset`) produces `slotData slot 0`
  - `slotData slot off + c` produces `slotData slot (off + c)`
  - `load.b8 (slotBase slot + 80)` (`ABI.accDataLenOffset`) produces `slotDataLen slot`
  - `slotBase slot + ((slotDataLen slot + 10343) &&& ~7)` advances to `slotBase (slot + 1)`
  - Conditional branches (`brCmpImm`, `brCmp`, `cmp` + `br`) refine `minLen[slot]`
  - Every `load` / `store` / `storeImm` on `slotData` or `slotBase` checks bounds against
    `minLen[slot]`, rejecting unguarded or unknown-pointer dereferences
  - CFG edge subsumption (`envSrc ⊑ envDst`) and helper call contracts are checked in a single
    pass over all functions and basic blocks (`checkDataLenBounds`).

  Also provides an executable worklist synthesizer `synthDataLenBoundsCert`.
-/
import LeanSVM.Compiler.IR
import LeanSVM.SBPF.IsaSemantics
import LeanSVM.Types

set_option autoImplicit false

namespace LeanSVM.Compiler.DataLenBounds

open LeanSVM LeanSVM.SBPF LeanSVM.Compiler LeanSVM.Compiler.Proofs

/-! ### 1. Abstract Pointer & Length Domain -/

/-- Maximum tracked byte offset within a single account data buffer (`MAX_ACCOUNT_DATA_LEN`). -/
abbrev maxTrackedDataOff : Int := 10485760

/-- Maximum tracked byte offset within serialized instruction data (above Solana 1232B MTU). -/
abbrev maxTrackedIxOff : Int := 1280

/-- Maximum tracked byte offset within a `.rodata` slice. -/
abbrev maxTrackedRodataOff : Int := 65536

/-- Abstract pointer and scalar classification for an IR virtual register. -/
inductive PtrKind where
  | inputPtr
  | slotBase (slot : Nat)
  | slotData (slot : Nat) (off : Int)
  | slotDataLen (slot : Nat)
  | slotStrideUnaligned (slot : Nat)
  | slotStride (slot : Nat)
  | ixData (off : Int)
  | stackPtr
  | rodataPtr
  | constVal (v : UInt64)
  | cmpLen (op : CmpOp) (slot : Nat) (bound : UInt64)
  | unknown
  deriving Repr, DecidableEq, Inhabited

instance : BEq PtrKind := ⟨fun a b => decide (a = b)⟩

instance : LawfulBEq PtrKind where
  rfl := decide_eq_true rfl
  eq_of_beq h := of_decide_eq_true h

/-- Flat lattice order on `PtrKind` with `.unknown` as top. -/
def PtrKind.le (a b : PtrKind) : Bool :=
  match b with
  | .unknown => true
  | _ => decide (a = b)

/-- Flat lattice join on `PtrKind`. -/
def PtrKind.join (a b : PtrKind) : PtrKind :=
  if a == b then a else .unknown

/-- Slot index referenced by a `PtrKind`, if any. -/
def PtrKind.slot? : PtrKind → Option Nat
  | .slotBase s => some s
  | .slotData s _ => some s
  | .slotDataLen s => some s
  | .slotStrideUnaligned s => some s
  | .slotStride s => some s
  | .cmpLen _ s _ => some s
  | _ => none

/-- True iff `k` depends on a slot's runtime `data_len` (invalidated across CPI). -/
def PtrKind.dependsOnDataLen : PtrKind → Bool
  | .slotDataLen _ => true
  | .slotStrideUnaligned _ => true
  | .slotStride _ => true
  | .cmpLen _ _ _ => true
  | _ => false

/-! ### 2. Association List Helpers & Per-Block Abstract Environment -/

def assocGet {α β : Type} [BEq α] (xs : List (α × β)) (k : α) : Option β :=
  match xs with
  | [] => none
  | (k', v) :: rest => if k' == k then some v else assocGet rest k

def assocSet {α β : Type} [BEq α] (xs : List (α × β)) (k : α) (v : β) : List (α × β) :=
  (k, v) :: xs.filter (fun p => !(p.1 == k))

def assocErase {α β : Type} [BEq α] (xs : List (α × β)) (k : α) : List (α × β) :=
  xs.filter (fun p => !(p.1 == k))

def listNoDupNat : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && listNoDupNat xs

/-- Per-block abstract environment mapping IR `VReg`s to `PtrKind`, recording proven lower
    bounds `minLen[slot] ≤ slot.curDataLen`, and tracking whether no CPI has run yet (`preCpi`). -/
structure DataLenEnv where
  regs   : List (VReg × PtrKind) := []
  minLen : List (Nat × Nat) := []
  preCpi : Bool := true
  deriving Repr, BEq, DecidableEq, Inhabited

namespace DataLenEnv

def getReg (env : DataLenEnv) (r : VReg) : PtrKind :=
  (assocGet env.regs r).getD .unknown

def setReg (env : DataLenEnv) (r : VReg) (k : PtrKind) : DataLenEnv :=
  match k with
  | .unknown => { env with regs := assocErase env.regs r }
  | _ => { env with regs := assocSet env.regs r k }

def getMinLen (env : DataLenEnv) (slot : Nat) : Nat :=
  (assocGet env.minLen slot).getD 0

def raiseMinLen (env : DataLenEnv) (slot : Nat) (bound : Nat) : DataLenEnv :=
  let cur := env.getMinLen slot
  let nxt := max cur bound
  if nxt == 0 then env
  else { env with minLen := assocSet env.minLen slot nxt }

/-- Forget all proven `minLen` bounds, `data_len`-derived registers, and `preCpi` (after CPI).
    Maps invalidated entries to `.unknown` in place so shadowed duplicate keys are never exposed. -/
def scrubDataLen (env : DataLenEnv) : DataLenEnv :=
  { regs := env.regs.map (fun p => if p.2.dependsOnDataLen then (p.1, .unknown) else p)
    minLen := []
    preCpi := false }

/-- Subsumption `a ⊑ b`: every fact guaranteed by `b` is at least as strongly guaranteed by `a`. -/
def le (a b : DataLenEnv) : Bool :=
  (!b.preCpi || a.preCpi) &&
  b.regs.all (fun p => PtrKind.le (a.getReg p.1) p.2) &&
  b.minLen.all (fun p => decide (p.2 ≤ a.getMinLen p.1))

/-- Least upper bound `a ⊔ b` for worklist certificate synthesis. -/
def join (a b : DataLenEnv) : DataLenEnv :=
  let regs' := a.regs.filterMap fun p =>
    if b.getReg p.1 == p.2 && p.2 != .unknown then some p else none
  let minLen' := a.minLen.filterMap fun p =>
    let m := min p.2 (b.getMinLen p.1)
    if m > 0 then some (p.1, m) else none
  { regs := regs', minLen := minLen', preCpi := a.preCpi && b.preCpi }

/-- Check that all slot references in `env` lie strictly below `numSlots`. -/
def slotsInRange (numSlots : Nat) (env : DataLenEnv) : Bool :=
  env.regs.all (fun p => match p.2.slot? with | some s => decide (s < numSlots) | none => true) &&
  env.minLen.all (fun p => decide (p.1 < numSlots))

/-- Parallel SSA block-parameter transfer matching `bindBlockParams`. -/
def bindParams (params args : Array VReg) (env : DataLenEnv) : DataLenEnv :=
  let argKinds := args.toList.map env.getReg
  (params.toList.zip argKinds).foldl (fun acc kv => acc.setReg kv.1 kv.2) env

/-- Build initial environment for function parameters from `paramKinds`, `paramMinLens`, and `preCpi`. -/
def ofParams (params : Array VReg) (paramKinds : Array PtrKind)
    (paramMinLens : List (Nat × Nat)) (preCpi : Bool := true) : DataLenEnv :=
  let env0 : DataLenEnv := { regs := [], minLen := paramMinLens, preCpi := preCpi }
  (params.toList.zip paramKinds.toList).foldl (fun acc kv => acc.setReg kv.1 kv.2) env0

end DataLenEnv

/-! ### 3. Certificate Structures -/

/-- Per-function data-length bounds certificate. `rank` enforces an acyclic call DAG so helper
    calls have statically bounded stack depth (`callee.rank < caller.rank`). -/
structure FuncDataLenCert where
  paramKinds   : Array PtrKind
  paramMinLens : List (Nat × Nat) := []
  paramPreCpi  : Bool := true
  retKind      : PtrKind := .unknown
  rank         : Nat := 0
  blocks       : List (BlockId × DataLenEnv)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Whole-program data-length bounds certificate covering `prog.entry` and `prog.helpers`. -/
structure DataLenBoundsCert where
  minSlots : Nat := 1
  entry    : FuncDataLenCert
  helpers  : List (String × FuncDataLenCert) := []
  deriving Repr, BEq, DecidableEq, Inhabited

/-! ### 4. Memory Access & Syscall Policy -/

/-- Syscalls that neither read nor write flat memory (`s'.mem = s.mem`). -/
def isPureSyscall (sym : String) : Bool :=
  sym == "sol_log_64_" || sym == "sol_log_compute_units_"

/-- Syscalls that read `[args[0], args[0] + args[1])` from flat memory without modifying memory. -/
def isMemReadSyscall (sym : String) : Bool :=
  sym == "sol_log_" || sym == "sol_set_return_data"

/-- Sysvar syscalls that write a fixed-size struct (`≤ 40` bytes) only to `args[0]`. -/
def isStackOutSyscall (sym : String) : Bool :=
  sym == "sol_get_clock_sysvar" || sym == "sol_get_rent_sysvar"

/-- Syscalls that may perform CPI and therefore invalidate cached `data_len` bounds. -/
def isCpiSyscall (sym : String) : Bool :=
  sym == "sol_invoke_signed_c"

/-- Check whether a memory load (`isWrite = false`) or store (`isWrite = true`) of byte width `w`
    at `[baseKind + disp, baseKind + disp + w)` is strictly within bounds and never touches the
    SIMD-0460 10 KiB growth reserve or overwrites the serialized `data_len` header. -/
def checkMemAccess (env : DataLenEnv) (isWrite : Bool) (baseKind : PtrKind)
    (disp : Int) (w : Nat) : Bool :=
  match baseKind with
  | .inputPtr =>
    !isWrite && decide (disp = 0 ∧ w = 8)
  | .slotBase slot =>
    let wi : Int := (w : Int)
    if isWrite then
      decide (0 ≤ disp ∧ disp + wi ≤ 80) ||
      decide (88 ≤ disp ∧ (disp - 88).toNat + w ≤ env.getMinLen slot)
    else
      decide (0 ≤ disp ∧ disp + wi ≤ 88) ||
      decide (88 ≤ disp ∧ (disp - 88).toNat + w ≤ env.getMinLen slot)
  | .slotData slot off0 =>
    let eff := off0 + disp
    let wi : Int := (w : Int)
    if isWrite then
      decide (-88 ≤ eff ∧ eff + wi ≤ -8) ||
      decide (0 ≤ eff ∧ eff.toNat + w ≤ env.getMinLen slot)
    else
      decide (-88 ≤ eff ∧ eff + wi ≤ 0) ||
      decide (0 ≤ eff ∧ eff.toNat + w ≤ env.getMinLen slot)
  | .ixData off0 =>
    let eff := off0 + disp
    !isWrite && decide (0 ≤ eff ∧ eff + (w : Int) ≤ maxTrackedIxOff)
  | .stackPtr =>
    decide (w ≤ 1024)
  | .rodataPtr =>
    !isWrite && decide (0 ≤ disp ∧ disp + (w : Int) ≤ maxTrackedRodataOff)
  | _ => false

/-! ### 5. Abstract Statement & Branch Transfer -/

/-- Abstract arithmetic transfer for `binImm`. Uses nested matching on `lhs` first to avoid
    decision-tree blowup over `BinOp × PtrKind`. -/
def transferBinImm (numSlots : Nat) (preCpi : Bool) (op : BinOp) (lhs : PtrKind)
    (imm : Int32) : PtrKind :=
  let cInt : Int := imm.toInt
  let cU64 : UInt64 := if op.is32 then zeroExt32 imm else signExt32 imm
  match lhs with
  | .inputPtr =>
    match op with
    | .add64 => if imm == 8 && decide (0 < numSlots) then .slotBase 0 else .unknown
    | _ => .unknown
  | .slotBase slot =>
    match op with
    | .add64 =>
      if decide (0 ≤ cInt ∧ cInt ≤ maxTrackedDataOff + 88) then .slotData slot (cInt - 88)
      else .unknown
    | _ => .unknown
  | .slotData slot off =>
    match op with
    | .add64 =>
      let off' := off + cInt
      if decide (-88 ≤ off' ∧ off' ≤ maxTrackedDataOff) then .slotData slot off' else .unknown
    | .sub64 =>
      let off' := off - cInt
      if decide (-88 ≤ off' ∧ off' ≤ maxTrackedDataOff) then .slotData slot off' else .unknown
    | _ => .unknown
  | .slotDataLen slot =>
    match op with
    | .add64 =>
      if preCpi && signExt32 imm == ABI.accStrideRoundAdd then .slotStrideUnaligned slot
      else .unknown
    | _ => .unknown
  | .slotStrideUnaligned slot =>
    match op with
    | .and64 => if signExt32 imm == ABI.align8Mask then .slotStride slot else .unknown
    | _ => .unknown
  | .ixData off =>
    match op with
    | .add64 =>
      let off' := off + cInt
      if decide (0 ≤ off' ∧ off' ≤ maxTrackedIxOff) then .ixData off' else .unknown
    | _ => .unknown
  | .constVal a =>
    match op.evalConst a cU64 with
    | some v => .constVal v
    | none => .unknown
  | _ => .unknown

/-- Helper for commutative `ptr + const` / `stride + base` binary ops. -/
def transferAddPtrConst (numSlots : Nat) (preCpi : Bool) (p : PtrKind) (c : UInt64) : PtrKind :=
  match p with
  | .inputPtr => if c == 8 && decide (0 < numSlots) then .slotBase 0 else .unknown
  | .slotBase slot =>
    if decide (c.toNat ≤ 10485760 + 88) then .slotData slot ((c.toNat : Int) - 88) else .unknown
  | .slotData slot off =>
    let off' := off + (c.toNat : Int)
    if decide (-88 ≤ off' ∧ off' ≤ maxTrackedDataOff) then .slotData slot off' else .unknown
  | .slotDataLen slot =>
    if preCpi && c == ABI.accStrideRoundAdd then .slotStrideUnaligned slot else .unknown
  | .ixData off =>
    let off' := off + (c.toNat : Int)
    if decide (0 ≤ off' ∧ off' ≤ maxTrackedIxOff) then .ixData off' else .unknown
  | _ => .unknown

/-- Helper for commutative `and64` stride alignment. -/
def transferAndPtrConst (p : PtrKind) (c : UInt64) : PtrKind :=
  match p with
  | .slotStrideUnaligned slot => if c == ABI.align8Mask then .slotStride slot else .unknown
  | _ => .unknown

/-- Abstract arithmetic transfer for `binOp`. Uses nested matching for fast kernel reduction. -/
def transferBinOp (numSlots : Nat) (preCpi : Bool) (op : BinOp) (lhs rhs : PtrKind) : PtrKind :=
  match lhs, rhs with
  | .constVal a, .constVal b =>
    match op.evalConst a b with
    | some v => .constVal v
    | none => .unknown
  | p, .constVal c =>
    match op with
    | .add64 => transferAddPtrConst numSlots preCpi p c
    | .and64 => transferAndPtrConst p c
    | _ => .unknown
  | .constVal c, p =>
    match op with
    | .add64 => transferAddPtrConst numSlots preCpi p c
    | .and64 => transferAndPtrConst p c
    | _ => .unknown
  | .slotBase slot, .slotStride slot' | .slotStride slot', .slotBase slot =>
    match op with
    | .add64 => if slot == slot' && decide (slot + 1 < numSlots) then .slotBase (slot + 1) else .unknown
    | _ => .unknown
  | _, _ => .unknown

/-- Check a single IR statement and compute the post-statement `DataLenEnv`.
    Returns `none` if the statement violates data-length bounds, syscall memory safety, or
    helper call contracts. -/
def checkAndStepStmt (numSlots curRank : Nat) (helpers : List Func)
    (helperCerts : List (String × FuncDataLenCert))
    (env : DataLenEnv) (s : Stmt) : Option DataLenEnv :=
  match s with
  | .constImm d val => some (env.setReg d (.constVal val))
  | .constRodata d _ => some (env.setReg d .rodataPtr)
  | .mov d src => some (env.setReg d (env.getReg src))
  | .binImm op d lhs imm =>
    some (env.setReg d (transferBinImm numSlots env.preCpi op (env.getReg lhs) imm))
  | .binOp op d lhs rhs =>
    some (env.setReg d (transferBinOp numSlots env.preCpi op (env.getReg lhs) (env.getReg rhs)))
  | .neg64 d src =>
    match env.getReg src with
    | .constVal v => some (env.setReg d (.constVal (0 - v)))
    | _ => some (env.setReg d .unknown)
  | .cmp op d lhs rhs =>
    let k := match env.getReg lhs, env.getReg rhs with
      | .slotDataLen slot, .constVal b => .cmpLen op slot b
      | .constVal b, .slotDataLen slot => .cmpLen op.flip slot b
      | _, _ => .unknown
    some (env.setReg d k)
  | .load sz d base off =>
    let bk := env.getReg base
    let disp : Int := off.toInt
    let w := rodataStride sz
    if !checkMemAccess env false bk disp w then none
    else
      let resKind :=
        if sz == .b8 then
          match bk with
          | .slotBase slot => if disp == 80 then .slotDataLen slot else .unknown
          | .slotData slot off0 => if off0 + disp == -8 then .slotDataLen slot else .unknown
          | _ => .unknown
        else .unknown
      some (env.setReg d resKind)
  | .store sz base off _ =>
    if checkMemAccess env true (env.getReg base) off.toInt (rodataStride sz) then some env
    else none
  | .storeImm sz base off _ =>
    if checkMemAccess env true (env.getReg base) off.toInt (rodataStride sz) then some env
    else none
  | .loadStack _ d _ => some (env.setReg d .unknown)
  | .storeStack _ _ _ => some env
  | .storeStackImm _ _ _ => some env
  | .stackAddr d _ => some (env.setReg d .stackPtr)
  | .rodataLoad _ d _ _ _ => some (env.setReg d .unknown)
  | .syscall dst? sym args =>
    if isPureSyscall sym then
      some (match dst? with | some d => env.setReg d .unknown | none => env)
    else if isMemReadSyscall sym then
      if h1 : 1 < args.size then
        match env.getReg args[1] with
        | .constVal lenVal =>
          if decide (lenVal.toNat ≤ 1024) &&
              checkMemAccess env false (env.getReg args[0]) 0 lenVal.toNat then
            some (match dst? with | some d => env.setReg d .unknown | none => env)
          else none
        | _ => none
      else none
    else if isStackOutSyscall sym then
      if h0 : 0 < args.size then
        if env.getReg args[0] == .stackPtr then
          some (match dst? with | some d => env.setReg d .unknown | none => env)
        else none
      else none
    else if isCpiSyscall sym then
      let env1 := env.scrubDataLen
      some (match dst? with | some d => env1.setReg d .unknown | none => env1)
    else
      none
  | .call dst? lbl args =>
    match helpers.find? (fun h => h.labelPrefix == lbl), assocGet helperCerts lbl with
    | some hf, some hc =>
      if decide (hc.rank < curRank) &&
         (!hc.paramPreCpi || env.preCpi) &&
         args.size == hf.params.size && hc.paramKinds.size == hf.params.size then
        let argsOk := (List.range args.size).all fun i =>
          PtrKind.le (env.getReg args[i]!) hc.paramKinds[i]!
        let minOk := hc.paramMinLens.all fun p => decide (p.2 ≤ env.getMinLen p.1)
        if argsOk && minOk then
          some (match dst? with | some d => env.setReg d hc.retKind | none => env)
        else none
      else none
    | _, _ => none

/-- Step through a list of statements, failing immediately on any violation. -/
def checkAndStepStmts (numSlots curRank : Nat) (helpers : List Func)
    (helperCerts : List (String × FuncDataLenCert)) :
    List Stmt → DataLenEnv → Option DataLenEnv
  | [], env => some env
  | s :: rest, env =>
    match checkAndStepStmt numSlots curRank helpers helperCerts env s with
    | some env' => checkAndStepStmts numSlots curRank helpers helperCerts rest env'
    | none => none

/-- Refine `env.minLen` under the proven fact `op.evalU64 (slot.dataLen) bound = true`. -/
def refineCmpTrue (op : CmpOp) (slot : Nat) (bound : UInt64) (env : DataLenEnv) : DataLenEnv :=
  match op with
  | .eq | .uge => env.raiseMinLen slot bound.toNat
  | .ugt => env.raiseMinLen slot (bound.toNat + 1)
  | .ne => if bound == 0 then env.raiseMinLen slot 1 else env
  | _ => env

/-- Compute the `(thenEnv, elseEnv)` pair produced by refining `env` along a terminator. -/
def refineTerm (t : Term) (env : DataLenEnv) : DataLenEnv × DataLenEnv :=
  match t with
  | .br cond _ _ _ _ =>
    match env.getReg cond with
    | .cmpLen op slot bound =>
      (refineCmpTrue op slot bound env, refineCmpTrue op.invert slot bound env)
    | _ => (env, env)
  | .brCmp op lhs rhs _ _ _ _ =>
    match env.getReg lhs, env.getReg rhs with
    | .slotDataLen slot, .constVal bound =>
      (refineCmpTrue op slot bound env, refineCmpTrue op.invert slot bound env)
    | .constVal bound, .slotDataLen slot =>
      (refineCmpTrue op.flip slot bound env, refineCmpTrue op.flip.invert slot bound env)
    | _, _ => (env, env)
  | .brCmpImm op lhs imm _ _ _ _ =>
    match env.getReg lhs with
    | .slotDataLen slot =>
      let bound := signExt32 imm
      (refineCmpTrue op slot bound env, refineCmpTrue op.invert slot bound env)
    | _ => (env, env)
  | _ => (env, env)

/-! ### 6. Single-Pass Executable Certificate Checker -/

def findBlockById? (blocks : List Block) (bid : BlockId) : Option Block :=
  blocks.find? (fun b => b.id == bid)

/-- Check one CFG edge `srcEnv --(args)--> tgtBlk(params)` against `certBlocks`. -/
def checkEdge (blocks : List Block) (certBlocks : List (BlockId × DataLenEnv))
    (srcEnv : DataLenEnv) (tgt : BlockId) (args : Array VReg) : Bool :=
  match findBlockById? blocks tgt, assocGet certBlocks tgt with
  | some tb, some dstEnv =>
    args.size == tb.params.size &&
    listNoDupNat tb.params.toList &&
    (srcEnv.bindParams tb.params args).le dstEnv
  | _, _ => false

/-- Check a single basic block's statements and terminator edges. -/
def checkBlock (numSlots : Nat) (helpers : List Func)
    (helperCerts : List (String × FuncDataLenCert))
    (blocks : List Block) (fcert : FuncDataLenCert) (blk : Block) : Bool :=
  match assocGet fcert.blocks blk.id with
  | none => true
  | some env0 =>
    env0.slotsInRange numSlots &&
    match checkAndStepStmts numSlots fcert.rank helpers helperCerts blk.stmts.toList env0 with
    | none => false
    | some env1 =>
      match blk.term with
      | .jmp tgt args =>
        checkEdge blocks fcert.blocks env1 tgt args
      | .br _ tBlk tArgs eBlk eArgs
      | .brCmp _ _ _ tBlk tArgs eBlk eArgs
      | .brCmpImm _ _ _ tBlk tArgs eBlk eArgs =>
        let (tEnv, eEnv) := refineTerm blk.term env1
        checkEdge blocks fcert.blocks tEnv tBlk tArgs &&
        checkEdge blocks fcert.blocks eEnv eBlk eArgs
      | .ret v =>
        PtrKind.le (env1.getReg v) fcert.retKind
      | .unreach => true

/-- Check that every block in `f` satisfies its certificate entry, and block 0 subsumes the
    function's parameter contract. -/
def checkFuncDataLenBounds (numSlots : Nat) (helpers : List Func)
    (helperCerts : List (String × FuncDataLenCert))
    (f : Func) (fcert : FuncDataLenCert) : Bool :=
  let blocks := f.blocks.toList
  fcert.paramKinds.size == f.params.size &&
  listNoDupNat f.params.toList &&
  (match findBlockById? blocks 0, assocGet fcert.blocks 0 with
   | some _, some env0 =>
     let initEnv := DataLenEnv.ofParams f.params fcert.paramKinds fcert.paramMinLens fcert.paramPreCpi
     initEnv.slotsInRange numSlots && initEnv.le env0
   | _, _ => false) &&
  blocks.all (checkBlock numSlots helpers helperCerts blocks fcert)

/-- Whole-program executable data-length bounds checker.
    For `prog.entry`, parameter 0 (when present) must be `.inputPtr` with `paramMinLens = []`
    and `paramPreCpi = true` (matching `serializeTx` entry ABI). Every reachable helper must
    pass `checkFuncDataLenBounds` and contain no CPI syscalls (`funcHasNoCpi`). -/
def checkEntryAbi (entry : Func) (ecert : FuncDataLenCert) : Bool :=
  ecert.paramMinLens.isEmpty &&
  ecert.paramPreCpi &&
  ecert.paramKinds.size == entry.params.size &&
  (if entry.params.size == 0 then true
   else ecert.paramKinds[0]! == .inputPtr &&
     (List.range (entry.params.size - 1)).all (fun i => ecert.paramKinds[i + 1]! == .unknown))

/-- Check that a helper function contains no CPI syscalls (so caller `minLen` is preserved). -/
def funcHasNoCpi (f : Func) : Bool :=
  f.blocks.toList.all fun b =>
    b.stmts.toList.all fun s =>
      match s with
      | .syscall _ sym _ => !isCpiSyscall sym
      | _ => true

/-- Pure executable certificate checker `checkDataLenBounds : DataLenBoundsCert → Program → Bool`. -/
def checkDataLenBounds (cert : DataLenBoundsCert) (prog : Program) : Bool :=
  let helpers := prog.helpers.toList
  checkEntryAbi prog.entry cert.entry &&
  checkFuncDataLenBounds cert.minSlots helpers cert.helpers prog.entry cert.entry &&
  helpers.all fun hf =>
    match assocGet cert.helpers hf.labelPrefix with
    | none => true
    | some hc =>
      funcHasNoCpi hf &&
      checkFuncDataLenBounds cert.minSlots helpers cert.helpers hf hc

/-! ### 7. Executable Worklist Certificate Synthesizer -/

/-- Join a candidate environment into block `bid`'s map entry, returning `(updatedMap, changed)`. -/
private def joinBlockEnv (envMap : List (BlockId × DataLenEnv)) (bid : BlockId)
    (cand : DataLenEnv) : List (BlockId × DataLenEnv) × Bool :=
  match assocGet envMap bid with
  | none => (assocSet envMap bid cand, true)
  | some old =>
    if cand.le old then (envMap, false)
    else (assocSet envMap bid (old.join cand), true)

/-- Push outgoing edges of `blk` under `env1` into the worklist state. -/
private def propagateTerm (blocks : List Block) (blk : Block) (env1 : DataLenEnv)
    (envMap : List (BlockId × DataLenEnv)) (wl : List BlockId) :
    Option (List (BlockId × DataLenEnv) × List BlockId) :=
  let pushEdge (st : List (BlockId × DataLenEnv) × List BlockId)
      (tgt : BlockId) (args : Array VReg) (e : DataLenEnv) :
      Option (List (BlockId × DataLenEnv) × List BlockId) :=
    match findBlockById? blocks tgt with
    | none => none
    | some tb =>
      if args.size == tb.params.size && listNoDupNat tb.params.toList then
        let (m', chg) := joinBlockEnv st.1 tgt (e.bindParams tb.params args)
        some (m', if chg then tgt :: st.2 else st.2)
      else none
  match blk.term with
  | .jmp tgt args => pushEdge (envMap, wl) tgt args env1
  | .br _ tBlk tArgs eBlk eArgs
  | .brCmp _ _ _ tBlk tArgs eBlk eArgs
  | .brCmpImm _ _ _ tBlk tArgs eBlk eArgs =>
    let (tEnv, eEnv) := refineTerm blk.term env1
    match pushEdge (envMap, wl) tBlk tArgs tEnv with
    | none => none
    | some st1 => pushEdge st1 eBlk eArgs eEnv
  | .ret _ | .unreach => some (envMap, wl)

/-- Bounded worklist abstract interpreter synthesizing a `FuncDataLenCert` for one function. -/
private def synthFuncWorklist (numSlots curRank : Nat) (helpers : List Func)
    (helperCerts : List (String × FuncDataLenCert))
    (blocks : List Block) :
    Nat → List (BlockId × DataLenEnv) → List BlockId → Option (List (BlockId × DataLenEnv))
  | 0, _, _ => none
  | _ + 1, envMap, [] => some envMap
  | fuel + 1, envMap, bid :: rest =>
    match findBlockById? blocks bid, assocGet envMap bid with
    | some blk, some env0 =>
      match checkAndStepStmts numSlots curRank helpers helperCerts blk.stmts.toList env0 with
      | none => none
      | some env1 =>
        match propagateTerm blocks blk env1 envMap rest with
        | none => none
        | some (envMap', wl') =>
          synthFuncWorklist numSlots curRank helpers helperCerts blocks fuel envMap' wl'
    | _, _ => none

/-- Compute the smallest `minSlots` covering all slot indices referenced in a block table. -/
private def neededSlotsOfBlocks (bs : List (BlockId × DataLenEnv)) : Nat :=
  bs.foldl (fun acc (_, env) =>
    let rMax := env.regs.foldl (fun a p => match p.2.slot? with | some s => max a (s + 1) | none => a) acc
    env.minLen.foldl (fun a p => max a (p.1 + 1)) rMax) 0

/-- Synthesize a `FuncDataLenCert` for `f` given its parameter contract. -/
def synthFuncDataLenCert (numSlots curRank : Nat) (helpers : List Func)
    (helperCerts : List (String × FuncDataLenCert))
    (f : Func) (paramKinds : Array PtrKind) (paramMinLens : List (Nat × Nat) := [])
    (retKind : PtrKind := .unknown) : Option FuncDataLenCert :=
  let initEnv := DataLenEnv.ofParams f.params paramKinds paramMinLens
  let fuel := (f.blocks.size + 1) * 32
  match synthFuncWorklist numSlots curRank helpers helperCerts f.blocks.toList fuel [(0, initEnv)] [0] with
  | none => none
  | some envMap =>
    let fcert : FuncDataLenCert :=
      { paramKinds := paramKinds
        paramMinLens := paramMinLens
        retKind := retKind
        rank := curRank
        blocks := envMap }
    if checkFuncDataLenBounds numSlots helpers helperCerts f fcert then some fcert else none

/-- Synthesize a verified `DataLenBoundsCert` for `prog` (entry + helpers with unknown params by
    default, or with supplied helper contracts) and validate it with `checkDataLenBounds`. -/
def synthDataLenBoundsCert (prog : Program) (maxSlots : Nat := 16)
    (helperSpecs : List (String × Array PtrKind × List (Nat × Nat) × PtrKind) := []) :
    Option DataLenBoundsCert :=
  let helpers := prog.helpers.toList
  let helperCerts? : Option (Nat × List (String × FuncDataLenCert)) :=
    helpers.foldlM (fun (r, acc) hf =>
      match assocGet helperSpecs hf.labelPrefix with
      | none => some (r, acc)
      | some (pk, pml, rk) =>
        match synthFuncDataLenCert maxSlots r helpers acc hf pk pml rk with
        | none => none
        | some hc => some (r + 1, (hf.labelPrefix, hc) :: acc)) (0, [])
  match helperCerts? with
  | none => none
  | some (entryRank, hcerts) =>
    let entryParams : Array PtrKind :=
      if prog.entry.params.size == 0 then #[]
      else #[.inputPtr] ++ Array.replicate (prog.entry.params.size - 1) .unknown
    match synthFuncDataLenCert maxSlots entryRank helpers hcerts prog.entry entryParams [] .unknown with
    | none => none
    | some ecert =>
      let used := max (neededSlotsOfBlocks ecert.blocks)
        (hcerts.foldl (fun a p => max a (neededSlotsOfBlocks p.2.blocks)) 0)
      let cands := (List.range (maxSlots + 1)).filter (fun n => used ≤ n)
      match cands.find? (fun n => checkDataLenBounds { minSlots := n, entry := ecert, helpers := hcerts } prog) with
      | some n => some { minSlots := n, entry := ecert, helpers := hcerts }
      | none => none

end LeanSVM.Compiler.DataLenBounds
