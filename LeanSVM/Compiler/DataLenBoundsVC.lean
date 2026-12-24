/-
  LeanSVM.Compiler.DataLenBoundsVC
  Kernel-verified Read/Write Data-Length Bounds VC on compiled SbfIR programs
  (`aeyakovenko/lean-svm#136`).

  Tracks an abstract pointer and account-data-length domain (`PtrKind`, `DataLenEnv`) per basic
  block across entry and helper functions:
  - `slotBase slot + 88` (`ABI.accDataOffset`) produces `slotData slot 0`
  - `slotData slot off + c` produces `slotData slot (off + c)`
  - `input + 8` is `slotBase 0`, and a larger folded offset `input + c` is `slotData 0 (c - 96)`
  - `load.b8 (slotBase slot + 80)` (`ABI.accDataLenOffset`) produces `slotDataLen slot`
  - `slotBase slot + ((slotDataLen slot + 10343) &&& ~7)` advances to `slotBase (slot + 1)`
  - Conditional branches (`brCmpImm`, `brCmp`, `cmp` + `br`) refine `minLen[slot]`
  - Instruction data: `[input + 0]` gives the account count. Once it is guarded to be exactly
    `n`, stepping past slot `n - 1` (or `input + 8` when `n = 0`) reaches the `ix_len` field.
    `brCmpImm` / `brCmp` guards on `ix_len` refine `ixMin`, and ix reads are checked against it.
  - A loop over a runtime account count (`skipAccounts`) is followed by the relational walk
    facts of `DataLenBoundsWalk`.  The duplicate-marker byte of a slot is `0xff` before any CPI,
    so the duplicate branch of the walk is infeasible and is not checked.
  - Every `load` / `store` / `storeImm` on `slotData` or `slotBase` checks bounds against
    `minLen[slot]`, rejecting unguarded or unknown-pointer dereferences
  - CFG edge subsumption (`envSrc ⊑ envDst`) and helper call contracts are checked in a single
    pass over all functions and basic blocks (`checkDataLenBounds`).  A helper may carry one
    contract per kind of call site, so it can be applied to different accounts.

  The worklist synthesizer `synthDataLenBoundsCert` lives in `DataLenBoundsSynth`, and helper
  contracts are inferred from call sites in `DataLenBoundsInfer`.
-/
import LeanSVM.Compiler.DataLenBoundsWalk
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
  | ixLen
  /-- The `program_id` behind the instruction data. -/
  | progId
  | numAccs
  | stackPtr
  | rodataPtr
  | constVal (v : UInt64)
  /-- A number at most `n`. -/
  | atMost (n : Nat)
  /-- A pointer into the data of `slot`, at an offset from 0 to `max`. -/
  | slotDataTo (slot max : Nat)
  /-- A pointer into the instruction data with at least `n` bytes of it left. -/
  | ixRoom (n : Nat)
  | cmpLen (op : CmpOp) (slot : Nat) (bound : UInt64)
  | unknown
  deriving Repr, DecidableEq, Inhabited

instance : BEq PtrKind := ⟨fun a b => decide (a = b)⟩

instance : LawfulBEq PtrKind where
  rfl := decide_eq_true rfl
  eq_of_beq h := of_decide_eq_true h

/-- Order on `PtrKind`: flat with `.unknown` on top, and a constant lies below a bound that
    covers it. -/
def PtrKind.le (a b : PtrKind) : Bool :=
  match b with
  | .unknown => true
  | .atMost n =>
    match a with
    | .constVal v => decide (v.toNat ≤ n)
    | _ => decide (a = b)
  | _ => decide (a = b)

/-- Join on `PtrKind`.  A bound absorbs a constant that it covers and never grows, so a loop
    counter does not climb. -/
def PtrKind.join (a b : PtrKind) : PtrKind :=
  if a == b then a
  else if PtrKind.le a b then b
  else if PtrKind.le b a then a
  else .unknown

/-- Slot index referenced by a `PtrKind`, if any. -/
def PtrKind.slot? : PtrKind → Option Nat
  | .slotBase s => some s
  | .slotData s _ => some s
  | .slotDataLen s => some s
  | .slotStrideUnaligned s => some s
  | .slotStride s => some s
  | .cmpLen _ s _ => some s
  | .slotDataTo s _ => some s
  | _ => none

/-- A number at most `n`, when `n` is small enough to add to a pointer. -/
def PtrKind.upTo (n : Nat) : PtrKind :=
  if n ≤ 10485760 then .atMost n else .unknown

/-- The largest value a register of this kind can hold, when known. -/
def PtrKind.upper? : PtrKind → Option Nat
  | .atMost n => some n
  | .constVal v => some v.toNat
  | _ => none

/-- The kind to check an access at displacement `disp` with: a pointer with a range of offsets is
    checked at its last offset, and the access may then not start before the pointer. -/
def PtrKind.worst (k : PtrKind) (disp : Int) : PtrKind :=
  match k with
  | .slotDataTo slot max => if 0 ≤ disp then .slotData slot max else .unknown
  | _ => k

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
    bounds `minLen[slot] ≤ slot.curDataLen`, and tracking whether no CPI has run yet (`preCpi`).
    `ixMin ≤ ix_len` and `numAccs` (exact account count) are facts about the immutable transaction,
    so they survive CPI. -/
structure DataLenEnv where
  regs   : List (VReg × PtrKind) := []
  minLen : List (Nat × Nat) := []
  preCpi : Bool := true
  ixMin  : Nat := 0
  numAccs : Option Nat := none
  walk   : List (VReg × WalkFact) := []
  deriving Repr, BEq, DecidableEq, Inhabited

namespace DataLenEnv

def getReg (env : DataLenEnv) (r : VReg) : PtrKind :=
  (assocGet env.regs r).getD .unknown

def setReg (env : DataLenEnv) (r : VReg) (k : PtrKind) : DataLenEnv :=
  match k with
  | .unknown => { env with regs := assocErase env.regs r, walk := walkKill env.walk r }
  | _ => { env with regs := assocSet env.regs r k, walk := walkKill env.walk r }

/-- Record a walk fact for `d`.  A fact mentioning `d` itself is not recorded. -/
def addWalk (env : DataLenEnv) (d : VReg) (f : WalkFact) : DataLenEnv :=
  if f.ref == some d then env else { env with walk := (d, f) :: env.walk }

/-- Say more about the value that `r` already holds.  Walk facts about `r` stay. -/
def learn (env : DataLenEnv) (r : VReg) (k : PtrKind) : DataLenEnv :=
  { env with regs := assocSet env.regs r k }

/-- Give `r` the bound `u`, unless its kind already says as much. -/
def bound (env : DataLenEnv) (r : VReg) (u : Nat) : DataLenEnv :=
  match env.getReg r with
  | .unknown => env.learn r (.upTo u)
  | .atMost m => if u < m then env.learn r (.upTo u) else env
  | _ => env

/-- Bound a register under `op.evalU64 r w = true` with `w ≤ limit`. -/
def sharpen (env : DataLenEnv) (r : VReg) (op : CmpOp) (limit : Option Nat) : DataLenEnv :=
  match limit with
  | some b =>
    match op with
    | .ule | .eq => env.bound r b
    | .ult => env.bound r (b - 1)
    | _ => env
  | none => env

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
  { env with
    regs := env.regs.map (fun p => if p.2.dependsOnDataLen then (p.1, .unknown) else p)
    minLen := []
    preCpi := false
    walk := [] }

/-- Subsumption `a ⊑ b`: every fact guaranteed by `b` is at least as strongly guaranteed by `a`. -/
def le (a b : DataLenEnv) : Bool :=
  ((!b.preCpi || a.preCpi) &&
    b.regs.all (fun p => PtrKind.le (a.getReg p.1) p.2) &&
    b.minLen.all (fun p => decide (p.2 ≤ a.getMinLen p.1))) &&
  (decide (b.ixMin ≤ a.ixMin) && (b.numAccs == none || a.numAccs == b.numAccs)) &&
  b.walk.all (fun p => a.walk.contains p)

/-- Least upper bound `a ⊔ b` for worklist certificate synthesis. -/
def join (a b : DataLenEnv) : DataLenEnv :=
  let regs' := a.regs.filterMap fun p =>
    let k := PtrKind.join p.2 (b.getReg p.1)
    if k == .unknown then none else some (p.1, k)
  let minLen' := a.minLen.filterMap fun p =>
    let m := min p.2 (b.getMinLen p.1)
    if m > 0 then some (p.1, m) else none
  { regs := regs', minLen := minLen', preCpi := a.preCpi && b.preCpi, ixMin := min a.ixMin b.ixMin
    numAccs := if a.numAccs == b.numAccs then a.numAccs else none
    walk := a.walk.filter (fun p => b.walk.contains p) }

/-- Check that all slot references in `env` lie strictly below `numSlots`. -/
def slotsInRange (numSlots : Nat) (env : DataLenEnv) : Bool :=
  env.regs.all (fun p => match p.2.slot? with | some s => decide (s < numSlots) | none => true) &&
  env.minLen.all (fun p => decide (p.1 < numSlots))

/-- Parallel SSA block-parameter transfer matching `bindBlockParams`. -/
def bindParams (params args : Array VReg) (env : DataLenEnv) : DataLenEnv :=
  let argKinds := args.toList.map env.getReg
  let env' := (params.toList.zip argKinds).foldl (fun acc kv => acc.setReg kv.1 kv.2) env
  let pairs := params.toList.zip args.toList
  pairs.foldl (fun acc q =>
    match walkBind env.walk params.toList pairs q.2 with
    | some f => acc.addWalk q.1 f
    | none => acc) env'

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
  /-- Walk facts of the parameters, by position.  A call must give them. -/
  paramWalk    : List (Nat × WalkFact) := []
  /-- The first parameter, when it holds an account header and every `ret` returns the boundary
      after that account. -/
  retAfter     : Option VReg := none
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Whole-program data-length bounds certificate covering `prog.entry` and `prog.helpers`.
    A helper label may carry several contracts.  Each call site uses the first that accepts it. -/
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

/-- Access at byte displacement `disp` from a non-duplicate account entry base: header reads in
    `[0, 88)`, header writes in `[0, 80)` (never `data_len`), data accesses within `minLen`. -/
def checkSlotBaseAccess (env : DataLenEnv) (isWrite : Bool) (slot : Nat)
    (disp : Int) (w : Nat) : Bool :=
  let wi : Int := (w : Int)
  if isWrite then
    decide (1 ≤ disp ∧ disp + wi ≤ 80) ||
    decide (88 ≤ disp ∧ (disp - 88).toNat + w ≤ env.getMinLen slot)
  else
    decide (0 ≤ disp ∧ disp + wi ≤ 88) ||
    decide (88 ≤ disp ∧ (disp - 88).toNat + w ≤ env.getMinLen slot)

/-- Check whether a memory load (`isWrite = false`) or store (`isWrite = true`) of byte width `w`
    at `[baseKind + disp, baseKind + disp + w)` is strictly within bounds and never touches the
    SIMD-0460 10 KiB growth reserve or overwrites the serialized `data_len` header. -/
def checkMemAccess (env : DataLenEnv) (isWrite : Bool) (baseKind : PtrKind)
    (disp : Int) (w : Nat) : Bool :=
  match baseKind with
  | .inputPtr =>
    -- Compiled code folds account 0's offsets into the input pointer (`base 0 = input + 8`).
    (!isWrite && decide (disp = 0 ∧ w = 8)) ||
      (decide (env.numAccs ≠ some 0) && checkSlotBaseAccess env isWrite 0 (disp - 8) w)
  | .slotBase slot => checkSlotBaseAccess env isWrite slot disp w
  | .slotData slot off0 =>
    let eff := off0 + disp
    let wi : Int := (w : Int)
    if isWrite then
      decide (-87 ≤ eff ∧ eff + wi ≤ -8) ||
      decide (0 ≤ eff ∧ eff.toNat + w ≤ env.getMinLen slot)
    else
      decide (-88 ≤ eff ∧ eff + wi ≤ 0) ||
      decide (0 ≤ eff ∧ eff.toNat + w ≤ env.getMinLen slot)
  | .ixData off0 =>
    let eff := off0 + disp
    !isWrite && (decide (eff = -8 ∧ w = 8) || decide (0 ≤ eff ∧ eff + (w : Int) ≤ env.ixMin))
  | .progId =>
    !isWrite && decide (0 ≤ disp ∧ disp + (w : Int) ≤ 32)
  | .ixRoom n =>
    !isWrite && decide (0 ≤ disp ∧ disp + (w : Int) ≤ n)
  | .stackPtr =>
    decide (w ≤ 1024)
  | .rodataPtr =>
    !isWrite && decide (0 ≤ disp ∧ disp + (w : Int) ≤ maxTrackedRodataOff)
  | _ => false

/-- An access folded into the input pointer (other than the account-count read) is into account 0,
    so the certificate must require that account to exist.  Otherwise it could reach past `ix_len`. -/
def foldedBaseOk (numSlots : Nat) (k : PtrKind) (disp : Int) (w : Nat) : Bool :=
  k != .inputPtr || (disp == 0 && w == 8) || decide (0 < numSlots)

/-! ### 5. Abstract Statement & Branch Transfer -/

/-- `binImm` on a number at most `n`. -/
def transferAtMost (op : BinOp) (n : Nat) (imm : Int32) : PtrKind :=
  if imm.toInt < 0 then .unknown else
  match op with
  | .add64 => .upTo (n + imm.toInt.toNat)
  | .lsh64 => if imm.toInt < 64 then .upTo (n * 2 ^ imm.toInt.toNat) else .unknown
  | _ => .unknown

/-- A data pointer plus a number at most `n`. -/
def transferAddRange (slot : Nat) (off : Int) (n : Nat) : PtrKind :=
  if 0 ≤ off ∧ off + n ≤ maxTrackedDataOff then .slotDataTo slot (off.toNat + n) else .unknown

/-- Abstract arithmetic transfer for `binImm`. Uses nested matching on `lhs` first to avoid
    decision-tree blowup over `BinOp × PtrKind`. -/
def transferBinImm (numSlots : Nat) (preCpi : Bool) (op : BinOp) (lhs : PtrKind)
    (imm : Int32) : PtrKind :=
  let cInt : Int := imm.toInt
  let cU64 : UInt64 := if op.is32 then zeroExt32 imm else signExt32 imm
  match lhs with
  | .inputPtr =>
    match op with
    | .add64 =>
      if imm == 8 && decide (0 < numSlots) then .slotBase 0
      -- A folded account-0 field or data pointer (`input + 96` is `data`).
      else if decide (8 < cInt ∧ cInt ≤ maxTrackedDataOff + 96 ∧ 0 < numSlots) then
        .slotData 0 (cInt - 96)
      else .unknown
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
      if decide (-8 ≤ off' ∧ off' ≤ maxTrackedIxOff) then .ixData off' else .unknown
    | _ => .unknown
  | .constVal a =>
    match op.evalConst a cU64 with
    | some v => .constVal v
    | none => .unknown
  | .atMost n => transferAtMost op n imm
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
    if decide (-8 ≤ off' ∧ off' ≤ maxTrackedIxOff) then .ixData off' else .unknown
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
  | .slotData slot off, .atMost n | .atMost n, .slotData slot off =>
    match op with
    | .add64 => transferAddRange slot off n
    | _ => .unknown
  | .slotBase slot, .slotStride slot' | .slotStride slot', .slotBase slot =>
    match op with
    | .add64 => if slot == slot' && decide (slot + 1 < numSlots) then .slotBase (slot + 1) else .unknown
    | _ => .unknown
  | _, _ => .unknown

/-- `input + 8` with zero accounts is the `ix_len` field, typed `ixData (-8)`. -/
def endKindImm (numAccs : Option Nat) (op : BinOp) (lhs : PtrKind) (imm : Int32) :
    Option PtrKind :=
  match lhs, numAccs with
  | .inputPtr, some 0 => if op == .add64 && imm == 8 then some (.ixData (-8)) else none
  | _, _ => none

/-- The stride step past the last account slot lands on the `ix_len` field, and stepping over
    `ix_len` bytes of instruction data lands on the `program_id`. -/
def endKindOp (numAccs : Option Nat) (op : BinOp) (lhs rhs : PtrKind) : Option PtrKind :=
  match lhs, rhs, numAccs with
  | .ixData off, .ixLen, _ => if op == .add64 && off == 0 then some .progId else none
  | .slotBase s, .slotStride s', some n
  | .slotStride s', .slotBase s, some n =>
    if op == .add64 && s == s' && s + 1 == n then some (.ixData (-8)) else none
  | _, _, _ => none

/-- Result kind of an 8-byte load from `base + disp`. -/
def loadKind (numSlots : Nat) (preCpi : Bool) (bk : PtrKind) (disp : Int) : PtrKind :=
  match bk with
  | .inputPtr =>
    if disp == 88 && decide (0 < numSlots) then .slotDataLen 0
    else if disp == 0 && preCpi then .numAccs else .unknown
  | .slotBase slot => if disp == 80 then .slotDataLen slot else .unknown
  | .slotData slot off0 => if off0 + disp == -8 then .slotDataLen slot else .unknown
  | .ixData off0 => if off0 + disp == -8 && preCpi then .ixLen else .unknown
  | _ => .unknown

/-- A header read through a walk slot. -/
def walkReadOk (env : DataLenEnv) (base : VReg) (disp : Int) (w : Nat) : Bool :=
  match walkGet env.walk base with
  | some (.slot _) | some .hdr => decide (0 ≤ disp ∧ disp + (w : Int) ≤ 88)
  | _ => false

/-- `[base + disp]` is the duplicate-marker byte of a non-duplicate account slot. -/
def isMarkerAddr (numSlots : Nat) (env : DataLenEnv) (base : VReg) (disp : Int) : Bool :=
  (match walkGet env.walk base with
   | some (.slot _) | some .hdr => disp == 0
   | _ => false) ||
  (match env.getReg base with
   | .slotBase _ => disp == 0
   | .inputPtr => disp == 8 && decide (0 < numSlots)
   | _ => false)

/-- The fact `c * r + k` about a sum or product, when the bound on `r` shows that it cannot
    wrap. -/
def timesFact (env : DataLenEnv) (r : VReg) (c k : Nat) : Option WalkFact :=
  match env.getReg r with
  | .atMost n => if c * n + k ≤ 10485760 then some (.times c k r) else none
  | _ => none

/-- The kind of the pointer `lhs + rhs` when `rhs` is an offset moved by a loop.
    Instruction data: `rhs` is `c * j + k` with `j < s`, and `C * s + K` bytes are known to
    exist.  Account data: `rhs + c * n ≤ k` with `0 < n`. -/
def indexedPtr (env : DataLenEnv) (lhs rhs : VReg) : Option PtrKind :=
  match env.getReg lhs, walkGet env.walk rhs with
  | .ixData off, some (.times c k j) =>
    match walkGet env.walk j with
    | some (.below s) =>
      match walkGet env.walk s with
      | some (.ixFits C K) =>
        if 0 ≤ off ∧ c ≤ C ∧ off.toNat + k ≤ K + c then some (.ixRoom (K + c - off.toNat - k))
        else none
      | _ => none
    | _ => none
  | .slotData slot off, some (.sumPos c k _) =>
    if 0 ≤ off ∧ c ≤ k ∧ off + (k - c : Nat) ≤ maxTrackedDataOff then
      some (.slotDataTo slot (off.toNat + (k - c)))
    else none
  | _, _ => none

/-- `f` is about an offset that moved while `r` has yet to count down. -/
def WalkFact.countsDown (r : VReg) : WalkFact → Bool
  | .sumNext _ _ s => s == r
  | _ => false

/-- Add a fact when there is one. -/
def DataLenEnv.addWalk? (env : DataLenEnv) (d : VReg) (f : Option WalkFact) : DataLenEnv :=
  match f with
  | some f => env.addWalk d f
  | none => env

/-- Walk facts gained by a statement, read off the pre-state `env` and added to `env'`. -/
def walkPost (numSlots : Nat) (env : DataLenEnv) (s : Stmt) (env' : DataLenEnv) : DataLenEnv :=
  match s with
  | .load sz d base off =>
    match sz with
    | .b1 =>
      if env.preCpi && isMarkerAddr numSlots env base off.toInt then
        env'.setReg d (.constVal 255)
      else env'
    | .b8 =>
      match walkGet env.walk base with
      | some (.slot r) =>
        if env.preCpi && off.toInt == 80 then env'.addWalk d (.len r) else env'
      | some .hdr =>
        if env.preCpi && off.toInt == 80 then env'.addWalk d (.lenOf base) else env'
      | _ => env'
    | _ => env'
  | .binImm op d lhs imm =>
    match op with
    | .add64 =>
      match walkGet env.walk lhs with
      | some (.len r) =>
        if signExt32 imm == ABI.accStrideRoundAdd then env'.addWalk d (.strideU r) else env'
      | some (.lenOf r) =>
        if signExt32 imm == ABI.accStrideRoundAdd then env'.addWalk d (.strideUOf r) else env'
      | some (.times c k r) =>
        if 0 ≤ imm.toInt then env'.addWalk? d (timesFact env r c (k + imm.toInt.toNat)) else env'
      | some (.sumPos c k r) =>
        if imm.toInt = c ∧ k + c ≤ 10485760 then env'.addWalk d (.sumNext c k r) else env'
      | _ =>
        let k := (0 - signExt32 imm).toNat
        if env.getReg lhs == .numAccs && decide (imm.toInt < 0 ∧ k ≤ numSlots) then
          env'.addWalk d (.numDec k)
        else if imm == -1 && env.walk.any (fun p => p.2 == .next lhs || p.2.countsDown lhs) then
          env'.addWalk d (.dec lhs)
        else env'
    | .and64 =>
      match walkGet env.walk lhs with
      | some (.strideU r) =>
        if signExt32 imm == ABI.align8Mask then env'.addWalk d (.stride r) else env'
      | some (.strideUOf r) =>
        if signExt32 imm == ABI.align8Mask then env'.addWalk d (.strideOf r) else env'
      | _ => env'
    | .mul64 =>
      if 0 ≤ imm.toInt then env'.addWalk? d (timesFact env lhs imm.toInt.toNat 0) else env'
    | _ => env'
  | .binOp op d lhs rhs =>
    match op with
    | .add64 =>
      match indexedPtr env lhs rhs with
      | some k => env'.setReg d k
      | none =>
      match walkGet env.walk lhs, walkGet env.walk rhs with
      | some (.slot r), some (.stride r') => if r == r' then env'.addWalk d (.next r) else env'
      | _, _ =>
        if walkGet env.walk rhs == some (.strideOf lhs) then env'.addWalk d (.after lhs) else
        match env.getReg lhs, env.getReg rhs with
        | .slotBase k, .slotStride k' =>
          if k == k' then env'.addWalk d (.first (k + 1)) else env'
        | _, _ => env'
    | _ => env'
  | _ => env'

/-- A parameter fact of `params`, said of the arguments `args`. -/
def argFact (params args : Array VReg) (f : WalkFact) : Option WalkFact :=
  match f.ref with
  | none => some f
  | some r => ((params.toList.zip args.toList).find? (fun q => q.1 == r)).map (f.withRef ·.2)

/-- Whether the value of `a` satisfies the walk fact `f`, as far as `env` shows. -/
def argSatisfies (env : DataLenEnv) (a : VReg) (f : WalkFact) : Bool :=
  match f with
  | .hdr =>
    (match walkGet env.walk a with | some (.slot _) | some .hdr => true | _ => false) ||
    (match env.getReg a with | .slotBase _ => true | _ => false)
  | .first k => walkGet env.walk a == some (.first k) || env.getReg a == .slotBase k
  | .numDec k => walkGet env.walk a == some (.numDec k) || (k == 0 && env.getReg a == .numAccs)
  | .below _ | .ixFits _ _ => walkGet env.walk a == some f
  | .sumLe c k r =>
    match env.getReg a, env.getReg r with
    | .constVal x, .constVal y => decide (x.toNat + c * y.toNat ≤ k)
    | _, _ => false
  | _ => false

/-- A call of `hf` from `env` satisfies the contract `hc`. -/
def callAccepts (curRank : Nat) (env : DataLenEnv) (hf : Func) (args : Array VReg)
    (hc : FuncDataLenCert) : Bool :=
  decide (hc.rank < curRank) && (!hc.paramPreCpi || env.preCpi) &&
    args.size == hf.params.size && hc.paramKinds.size == hf.params.size &&
    (List.range args.size).all (fun i => PtrKind.le (env.getReg args[i]!) hc.paramKinds[i]!) &&
    hc.paramMinLens.all (fun p => decide (p.2 ≤ env.getMinLen p.1)) &&
    hc.paramWalk.all (fun p => match args[p.1]? with
      | some a => (argFact hf.params args p.2).any (argSatisfies env a)
      | none => false)

/-- The fact about the boundary after the account whose header is in `a`. -/
def afterFact (env : DataLenEnv) (a : VReg) : Option WalkFact :=
  match walkGet env.walk a with
  | some (.slot r) => some (.next r)
  | _ =>
    match env.getReg a with
    | .slotBase k => some (.first (k + 1))
    | _ => none

/-- The walk fact a call gains: some accepted contract says that it returns the next boundary. -/
def callFact (curRank : Nat) (env : DataLenEnv) (helperCerts : List (String × FuncDataLenCert))
    (hf : Func) (lbl : String) (args : Array VReg) : Option WalkFact :=
  if helperCerts.any (fun p => p.1 == lbl && p.2.retAfter.isSome &&
      callAccepts curRank env hf args p.2) then
    args[0]?.bind (afterFact env)
  else none

/-- The environment after a call. -/
def callPost (env : DataLenEnv) (dst? : Option VReg) (retKind : PtrKind) (fact : Option WalkFact) :
    DataLenEnv :=
  match dst? with
  | some d =>
    match fact with
    | some f => (env.setReg d retKind).addWalk d f
    | none => env.setReg d retKind
  | none => env

/-- Check a single IR statement and compute the post-statement `DataLenEnv`.
    Returns `none` if the statement violates data-length bounds, syscall memory safety, or
    helper call contracts. -/
def checkAndStepStmtCore (numSlots curRank : Nat) (helpers : List Func)
    (helperCerts : List (String × FuncDataLenCert))
    (env : DataLenEnv) (s : Stmt) : Option DataLenEnv :=
  match s with
  | .constImm d val => some (env.setReg d (.constVal val))
  | .constRodata d _ => some (env.setReg d .rodataPtr)
  | .mov d src => some (env.setReg d (env.getReg src))
  | .binImm op d lhs imm =>
    some (env.setReg d ((endKindImm env.numAccs op (env.getReg lhs) imm).getD
      (transferBinImm numSlots env.preCpi op (env.getReg lhs) imm)))
  | .binOp op d lhs rhs =>
    some (env.setReg d ((endKindOp env.numAccs op (env.getReg lhs) (env.getReg rhs)).getD
      (transferBinOp numSlots env.preCpi op (env.getReg lhs) (env.getReg rhs))))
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
    if !((checkMemAccess env false (bk.worst disp) disp w && foldedBaseOk numSlots bk disp w) ||
        walkReadOk env base disp w) then none
    else
      let resKind := if sz == .b8 then loadKind numSlots env.preCpi bk disp else .unknown
      some (env.setReg d resKind)
  | .store sz base off _ =>
    if checkMemAccess env true ((env.getReg base).worst off.toInt) off.toInt (rodataStride sz) &&
        foldedBaseOk numSlots (env.getReg base) off.toInt (rodataStride sz) then some env
    else none
  | .storeImm sz base off _ =>
    if checkMemAccess env true ((env.getReg base).worst off.toInt) off.toInt (rodataStride sz) &&
        foldedBaseOk numSlots (env.getReg base) off.toInt (rodataStride sz) then some env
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
    match helpers.find? (fun h => h.labelPrefix == lbl) with
    | some hf =>
      match helperCerts.find? (fun p => p.1 == lbl && callAccepts curRank env hf args p.2) with
      | some p =>
        some (callPost env dst? p.2.retKind (callFact curRank env helperCerts hf lbl args))
      | none => none
    | none => none

/-- One statement: the flat `PtrKind` transfer followed by the walk facts it gains. -/
def checkAndStepStmt (numSlots curRank : Nat) (helpers : List Func)
    (helperCerts : List (String × FuncDataLenCert))
    (env : DataLenEnv) (s : Stmt) : Option DataLenEnv :=
  (checkAndStepStmtCore numSlots curRank helpers helperCerts env s).map (walkPost numSlots env s)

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

/-- Lower bound on `v` implied by `op.evalU64 v bound = true`. -/
def cmpLower (op : CmpOp) (bound : UInt64) : Nat :=
  match op with
  | .eq | .uge => bound.toNat
  | .ugt => bound.toNat + 1
  | .ne => if bound == 0 then 1 else 0
  | _ => 0

/-- Refine `env` under `op.evalU64 v bound = true`, where `v` is classified by `k`. -/
def refineKind (k : PtrKind) (op : CmpOp) (bound : UInt64) (env : DataLenEnv) : DataLenEnv :=
  match k with
  | .slotDataLen slot => refineCmpTrue op slot bound env
  | .ixLen => { env with ixMin := max env.ixMin (cmpLower op bound) }
  | .numAccs => if op == .eq then { env with numAccs := some bound.toNat } else env
  | _ => env

/-- The counter `x` of a walk is zero: every cursor tracking it is at `ix_len`. -/
def walkExit (x : VReg) (env : DataLenEnv) : DataLenEnv :=
  env.walk.foldl (fun acc p => if p.2 == .cur x then acc.setReg p.1 (.ixData (-8)) else acc) env

/-- The counter `x` of a walk is nonzero: every cursor tracking it is at a slot. -/
def walkEnter (x : VReg) (env : DataLenEnv) : DataLenEnv :=
  env.walk.foldl (fun acc p => if p.2 == .cur x then acc.addWalk p.1 (.slot x) else acc) env

/-- The counter `x` of a countdown loop is nonzero. -/
def countEnter (x : VReg) (env : DataLenEnv) : DataLenEnv :=
  env.walk.foldl (fun acc p =>
    match p.2 with
    | .sumLe c k r => if r == x then acc.addWalk p.1 (.sumPos c k x) else acc
    | _ => acc) env

/-- Refine walk facts along `op lhs imm = true`. -/
def walkRefine (op : CmpOp) (lhs : VReg) (imm : Int32) (env : DataLenEnv) : DataLenEnv :=
  if imm == 0 then
    match op with
    | .eq => walkExit lhs env
    | .ne => countEnter lhs (walkEnter lhs env)
    | _ => env
  else env

/-- Which edges of `t` can be taken.  Only a branch on a known constant prunes an edge. -/
def termFeasible (t : Term) (env : DataLenEnv) : Bool × Bool :=
  match t with
  | .brCmpImm op lhs imm _ _ _ _ =>
    match env.getReg lhs with
    | .constVal v => (op.evalU64 v (signExt32 imm), !op.evalU64 v (signExt32 imm))
    | _ => (true, true)
  | _ => (true, true)

/-- Bounds on the two registers of a comparison that holds. -/
def sharpenCmp (env : DataLenEnv) (op : CmpOp) (lhs rhs : VReg) (out : DataLenEnv) : DataLenEnv :=
  -- A loop counter on its first pass is a constant: it takes the bound like a later pass.
  let out := match env.getReg lhs, env.getReg rhs with
    | .constVal _, .atMost _ => out.learn lhs .unknown
    | _, _ => out
  (out.sharpen lhs op (env.getReg rhs).upper?).sharpen rhs op.flip (env.getReg lhs).upper?

/-- Facts about a loop index, under `op.evalU64 lhs rhs = true`: it is below a count that bounds
    the instruction data, or a multiple of a count fits into the instruction data. -/
def factsCmp (env : DataLenEnv) (op : CmpOp) (lhs rhs : VReg) (out : DataLenEnv) : DataLenEnv :=
  match op with
  | .ult =>
    match walkGet env.walk rhs, walkGet out.walk lhs with
    | some (.ixFits _ _), none => out.addWalk lhs (.below rhs)
    | _, _ => out
  | .ule =>
    match env.getReg rhs, walkGet env.walk lhs with
    | .ixLen, some (.times c k r) =>
      if walkGet out.walk r = none then out.addWalk r (.ixFits c k) else out
    | _, _ => out
  | _ => out

/-- What the two edges of a comparison of two registers say about lengths and counts. -/
def refineCmpRegs (op : CmpOp) (lhs rhs : VReg) (env : DataLenEnv) : DataLenEnv × DataLenEnv :=
  match env.getReg rhs with
  | .constVal bound =>
    (refineKind (env.getReg lhs) op bound env, refineKind (env.getReg lhs) op.invert bound env)
  | rk =>
    match env.getReg lhs with
    | .constVal bound =>
      (refineKind rk op.flip bound env, refineKind rk op.flip.invert bound env)
    | _ => (env, env)

/-- Compute the `(thenEnv, elseEnv)` pair produced by refining `env` along a terminator. -/
def refineTerm (t : Term) (env : DataLenEnv) : DataLenEnv × DataLenEnv :=
  match t with
  | .br cond _ _ _ _ =>
    match env.getReg cond with
    | .cmpLen op slot bound =>
      (refineCmpTrue op slot bound env, refineCmpTrue op.invert slot bound env)
    | _ => (env, env)
  | .brCmp op lhs rhs _ _ _ _ =>
    let p := refineCmpRegs op lhs rhs env
    (factsCmp env op lhs rhs (sharpenCmp env op lhs rhs p.1),
      factsCmp env op.invert lhs rhs (sharpenCmp env op.invert lhs rhs p.2))
  | .brCmpImm op lhs imm _ _ _ _ =>
    let bound := signExt32 imm
    ((walkRefine op lhs imm (refineKind (env.getReg lhs) op bound env)).sharpen lhs op
        (some bound.toNat),
      (walkRefine op.invert lhs imm (refineKind (env.getReg lhs) op.invert bound env)).sharpen lhs
        op.invert (some bound.toNat))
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
        let (tOk, eOk) := termFeasible blk.term env1
        (!tOk || checkEdge blocks fcert.blocks tEnv tBlk tArgs) &&
        (!eOk || checkEdge blocks fcert.blocks eEnv eBlk eArgs)
      | .ret v =>
        PtrKind.le (env1.getReg v) fcert.retKind &&
          fcert.retAfter.all (fun p => walkGet env1.walk v == some (.after p))
      | .unreach => true

/-- The register `s` writes. -/
def stmtDst : Stmt → Option VReg
  | .constImm d _ | .constRodata d _ | .mov d _ | .binImm _ d _ _ | .binOp _ d _ _ | .neg64 d _
  | .cmp _ d _ _ | .load _ d _ _ | .loadStack _ d _ | .stackAddr d _ | .rodataLoad _ d _ _ _ =>
    some d
  | .syscall d _ _ | .call d _ _ => d
  | .store _ _ _ _ | .storeImm _ _ _ _ | .storeStack _ _ _ | .storeStackImm _ _ _ => none

/-- The parameter facts mention only parameters, and the header parameter of `retAfter` is the
    first one and is never written. -/
def contractOk (f : Func) (fcert : FuncDataLenCert) : Bool :=
  fcert.paramWalk.all (fun p => p.2.ref.all f.params.contains) &&
  fcert.retAfter.all (fun r => f.params[0]? == some r && f.blocks.toList.all (fun b =>
    !b.params.contains r && b.stmts.toList.all (fun s => stmtDst s != some r)))

/-- The environment on entry to `f` under the contract `fcert`. -/
def entryEnv (f : Func) (fcert : FuncDataLenCert) : DataLenEnv :=
  fcert.paramWalk.foldl (fun acc p => match f.params[p.1]? with
      | some r => acc.addWalk r p.2
      | none => acc)
    (DataLenEnv.ofParams f.params fcert.paramKinds fcert.paramMinLens fcert.paramPreCpi)

/-- Check that every block in `f` satisfies its certificate entry, and block 0 subsumes the
    function's parameter contract. -/
def checkFuncDataLenBounds (numSlots : Nat) (helpers : List Func)
    (helperCerts : List (String × FuncDataLenCert))
    (f : Func) (fcert : FuncDataLenCert) : Bool :=
  let blocks := f.blocks.toList
  (fcert.paramKinds.size == f.params.size && contractOk f fcert) &&
  listNoDupNat f.params.toList &&
  (match findBlockById? blocks 0, assocGet fcert.blocks 0 with
   | some _, some env0 =>
     let initEnv := entryEnv f fcert
     initEnv.slotsInRange numSlots && initEnv.le env0
   | _, _ => false) &&
  blocks.all (checkBlock numSlots helpers helperCerts blocks fcert)

/-- The certificate types the second entry register as the instruction-data pointer (r2,
    SIMD-0321). Its soundness then needs `ValidDataLenIxEntry` instead of the one-argument entry. -/
def usesIxParam (cert : DataLenBoundsCert) : Bool :=
  cert.entry.paramKinds[1]? == some (.ixData 0)

/-- Whole-program executable data-length bounds checker.
    For `prog.entry`, parameter 0 (when present) must be `.inputPtr` with `paramMinLens = []`
    and `paramPreCpi = true` (matching `serializeTx` entry ABI). Every reachable helper must
    pass `checkFuncDataLenBounds` and contain no CPI syscalls (`funcHasNoCpi`). -/
def checkEntryAbi (entry : Func) (ecert : FuncDataLenCert) : Bool :=
  (ecert.paramMinLens.isEmpty && ecert.paramWalk.isEmpty) &&
  ecert.paramPreCpi &&
  ecert.paramKinds.size == entry.params.size &&
  (if entry.params.size == 0 then true
   else ecert.paramKinds[0]! == .inputPtr &&
     (List.range (entry.params.size - 1)).all (fun i =>
       ecert.paramKinds[i + 1]! == .unknown || (i == 0 && ecert.paramKinds[i + 1]! == .ixData 0)))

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
  cert.helpers.all fun p =>
    match helpers.find? (fun h => h.labelPrefix == p.1) with
    | none => true
    | some hf =>
      funcHasNoCpi hf &&
      checkFuncDataLenBounds cert.minSlots helpers cert.helpers hf p.2

end LeanSVM.Compiler.DataLenBounds
