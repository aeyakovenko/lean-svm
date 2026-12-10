/-
  LeanSVM.Compiler.Lower
  Native Lean 4 Monomorphic LCNF (`Lean.Compiler.LCNF.Code .pure`) → Zero-Allocation `SbfIR` Lowering.

  Key zero-overhead compilation features:
  1. Complete erasure of `Prop`, `Type`, `Unit`, and `LeanSVM.SvmState` ghost tokens (0 registers).
  2. Scalar Replacement of Aggregates (SROA) for flat structures (`Prod`, `ByteSlice`, custom structs).
  3. Unboxed representation of `SvmStep`, `Option`, `Except`, `Bool`, and flat enums (0 heap allocs).
  4. Automatic compile-time inlining of user helper functions & tail-call loop lowering (e.g. `skipAccounts`
     compiles into a tight zero-call, zero-stack sBPF loop!).
  5. Direct 1-to-1 lowering of `LeanSVM.rawLoad*`, `rawStore*`, `rawStackAlloc`, `sys*`, and all
     Lean `UInt8`/`UInt16`/`UInt32`/`UInt64`/`Bool`/`Nat` scalar operations.
-/
import Lean
import Lean.Compiler.LCNF.Basic
import Lean.Compiler.LCNF.PhaseExt
import LeanSVM.Runtime
import LeanSVM.Compiler.IR
import Std.Data.HashMap

namespace LeanSVM.Compiler

open Lean
open Lean.Compiler.LCNF

/-- Exact multi-register layout of a zero-allocation unboxed LCNF type.
    Every type crossing a register boundary (join point, tail-recursive loop, or outlined helper)
    is assigned a `ValLayout` determining the exact number of `VReg`s (`ValLayout.width`) and how
    values are flattened/reconstructed without ever dropping fields. -/
inductive ValLayout where
  | erased
  | scalar
  | enumTag
  | struct (fields : Array ValLayout)
  | taggedSum (ctorLayouts : Array (Array ValLayout)) (maxPayloadRegs : Nat)
  deriving Repr, Inhabited, BEq

mutual
/-- Total number of runtime `VReg`s required to represent a value with layout `l`. -/
def ValLayout.width : ValLayout → Nat
  | .erased => 0
  | .scalar => 1
  | .enumTag => 1
  | .struct fields => ValLayout.widths fields.toList
  | .taggedSum _ maxPay => 1 + maxPay

/-- Sum of widths across a list of field layouts. -/
def ValLayout.widths : List ValLayout → Nat
  | [] => 0
  | x :: xs => x.width + ValLayout.widths xs
end

/-- Compile-time unboxed representation of any LCNF value (ZERO heap objects!). -/
inductive Val where
  | erased
  | reg (v : VReg)
  | natLit (n : Nat)
  | strLit (roOff : UInt32) (byteLen : UInt64)
  | structVal (fields : Array Val)
  | ctorVal (tag : Nat) (fields : Array Val)
  /-- Dynamically-tagged unboxed constructor (e.g., `SvmStep` / `Option` / `Except` across a branch merge).
      Lives purely in virtual registers: `tag` + unboxed `payloads` regs, with optional per-ctor
      `ValLayout` metadata for reconstructing nested non-scalar payloads! -/
  | dynCtor (tag : VReg) (payloads : Array VReg)
      (ctorLayouts? : Option (Array (Array ValLayout)) := none)
  /-- Compile-time static function reference (e.g. `BEq` instance or 0-arg helper reference)
      so zero-allocation static dispatch can invoke the exact referenced function without closures. -/
  | fnRef (fnName : Name)
  deriving Repr, Inhabited

/-- Continuation describing what to do with a function/block's return `Val`. -/
inductive RetTarget where
  /-- Top-level Solana entrypoint returning `UInt64` or `SvmStep Unit` (0 = ok, code = err). -/
  | entryExit
  /-- Inlined helper call returning into join block `contBlk` expecting a `Val` shape. -/
  | jumpTo (contBlk : BlockId) (resultSlot : IO.Ref (Option Val)) (paramRegs : IO.Ref (Array VReg))

/-- Linear `SvmState` token structure carried by LCNF values (lean-svm#54).
    `Lower.lean` erases `SvmState` into imperative in-place sBPF memory without rollback; this
    tracks which live state generation (`curStateTok`) each LCNF value holds so reusing a stale
    `SvmState`, duplicating a state, or fabricating a synthetic `SvmState` is rejected. -/
private inductive STree where
  | none
  | tok (id : Nat)
  | svmStep (val : STree) (st : Nat)
  | node (fields : Array STree)
  deriving BEq, Repr, Inhabited

/-- Join point descriptor for LCNF `Code.jp` / `Code.jmp` and tail-recursive self-loops. -/
structure JpInfo where
  blockId       : BlockId
  paramRegs     : Array VReg      -- flat VReg params of the target basic block
  paramLayouts  : Array ValLayout -- exact multi-register layout of each LCNF parameter
  paramFVars    : Array FVarId := #[] -- LCNF parameters (for `trapErrVars` propagation)
  paramTypes    : Array Expr := #[] -- LCNF parameter types (for `SvmState` linearity)
  stateParamIdx : Option Nat := none -- index of the unique `SvmState`-carrying param, if any

/-- A provenance source of the IR stack-escape analysis (`stackEscapeAnalysis`, lean-svm#48). -/
inductive EscSrc where
  /-- A pointer into the analyzed function's OWN frame (identified by the `VReg` defined by its
      `stackAddr`; frame MEMORY is nevertheless modeled physically, see `EscAbs`). -/
  | frame (alloc : Nat)
  /-- Flat value parameter `k` itself. -/
  | param (k : Nat)
  /-- The value (≤ 8 bytes) loaded at exact byte offset `off` from value parameter `k`. -/
  | slot (k : Nat) (off : Int)
  /-- A value loaded at an unknown offset directly from value parameter `k`'s memory (one hop). -/
  | reach1 (k : Nat)
  /-- A value reachable only by loading through pointers found in value parameter `k`'s memory
      (two or more hops; never the one-hop values themselves). -/
  | deep (k : Nat)
  deriving BEq, Hashable, Inhabited, Repr

/-- Escape summary of an outlined helper over its flat value parameters. Bit `i` of every mask
    denotes source `srcs[i]` (never `.frame`: the gate rejects own-frame escapes). -/
structure EscSummary where
  /-- Declaration name of the helper (diagnostics, inline retry). -/
  name       : String := ""
  decl       : Name := .anonymous
  autoOutlined : Bool := false
  numVals    : Nat
  usesPack   : Bool
  fallible   : Bool
  /-- Byte offset of the fallible result slot inside the `> 5`-arg pack buffer. -/
  retPackOff : Int := 0
  /-- `false` while the helper body is still being lowered (mutual recursion through an
      in-progress outlined helper): callers then assume the worst case for every argument. -/
  final      : Bool := false
  srcs       : Array EscSrc := #[]
  /-- Sources flowing to the helper's result (return register or fallible out-slot). -/
  toRet      : Nat := 0
  /-- Sources stored into memory not attributable to any source (unknown pointers, return data). -/
  toUnknown  : Nat := 0
  /-- `(x, off?, mask)`: sources in `mask` are stored through a pointer whose provenance is source
      `srcs[x]` (a parameter, a slot loaded from one, or memory reached through one), at byte
      offset `off` from parameter `srcs[x]` when statically known. -/
  toMem      : Array (Nat × Option Int × Nat) := #[]
  /-- `(x, range?)`: the helper reads or writes memory through a pointer whose provenance is source
      `srcs[x]`, at byte offsets `[lo, hi)` relative to that source's value (`none`: unknown
      offsets). Callers check it against their own `stackAlloc` buffers (Grok R52, `Cx65`). -/
  accesses   : Array (Nat × Option (Int × Int)) := #[]
  /-- `(k, lo, hi)`: on every return path the helper's result is value parameter `k` plus a byte
      offset in `[lo, hi]` (keeps caller-buffer pointers bounded across calls). -/
  retPtr     : Option (Nat × Int × Int) := none
  /-- The helper (or a callee) runs a descriptor syscall (`isDescriptorSyscall`), which may read
      any buffer reachable from its arguments (`uninitZeroWords`). -/
  deepReads  : Bool := false
  /-- `(k, lo, hi)`: bytes `[lo, hi)` relative to value parameter `k` the helper may READ
      (`uninitZeroWords`; a superset of nothing else: writes are not listed). -/
  reads      : Array (Nat × Int × Int) := #[]
  /-- `(k, lo, hi)`: bytes `[lo, hi)` relative to value parameter `k` the helper writes on EVERY
      return path (byte-precise inside `[0, 4096)`). -/
  mustWrites : Array (Nat × Int × Int) := #[]
  deriving Inhabited

/-- Mutable builder state for lowering one Solana entrypoint into a single optimized `Func`
    plus optional outlined internal sBPF helper functions (`call local_fn`). -/
structure LowerState where
  env             : Environment
  blocks          : Array Block := #[]
  curBlock        : BlockId := 0
  nextVReg        : Nat := 0
  rodata          : RodataPool := {}
  stackAllocBytes : Nat := 0
  /-- Reusable 8-byte stack slot for fallible outlined `SolanaM α` helper out-pointers. -/
  callRetSlotOff? : Option Int16 := none
  /-- Reusable stack arg-pack buffer `(baseOff, byteCap)` for `> 5`-arg outlined helpers. -/
  callArgsPack?   : Option (Int16 × Nat) := none
  /-- Byte size of the stack buffer whose base each `stackAddr` result `VReg` of the current sBPF
      function denotes (`stackAlloc`s and compiler slots), for the frame-access check. -/
  allocExt        : Std.HashMap VReg Nat := {}
  /-- Self-recursive loops whose loop block a self TAIL call may jump to from the code currently
      being lowered. Cleared whenever a helper is inlined in NON-tail position (lean-svm#48): a
      call inside that helper is not a tail call of the enclosing loop function, so jumping to
      its loop block would silently drop the helper's continuation (e.g. a `SolanaM.fail` guard). -/
  activeRecLoops  : List (Name × BlockId × Array VReg × Array ValLayout) := []
  /-- Declarations currently being inlined (innermost first), used to fail closed on recursion
      that re-enters a statically recursive declaration through an inlined call. -/
  inlineStack     : List Name := []
  /-- Number of enclosing inlined tail-recursive loop bodies in the current sBPF function. Unlike
      `activeRecLoops` this is NOT cleared by non-tail inlining, so `stackAlloc` inside ANY code
      executed per loop iteration is still rejected. -/
  loopNesting     : Nat := 0
  /-- Outlined pure scalar helper functions (compiled once, called via 1-CU sBPF `call`). -/
  outlinedHelpers   : Array Func := #[]
  outlinedNames     : Std.HashMap Name String := {}
  /-- Per-outlined-helper (by label) escape summary. Registered as non-`final` BEFORE the helper
      body is lowered, so calls into an in-progress (mutually recursive) helper are worst-case. -/
  outlinedSummaries : Std.HashMap String EscSummary := {}
  /-- Auto-outline candidates whose outlined body failed the stack-escape gate: always inlined. -/
  outlineRejected   : Std.HashSet Name := {}
  nextHelperId      : Nat := 0
  /-- Total call-site counts in the entrypoint's call graph (for smart inline-vs-outline heuristics!). -/
  callCounts        : Std.HashMap Name Nat := {}
  /-- LCNF variables whose `SvmStep` value may carry a hardware-syscall `.err` (a trapping syscall
      result, or the result of a call that may propagate one). Compiled sBPF ABORTS on those
      errors, so branching on them is only accepted with standard error propagation. -/
  trapErrVars       : Std.HashMap FVarId Name := {}
  /-- Memo for `codeMayTrapErr` (per callee declaration). -/
  trapDeclCache     : Std.HashMap Name Bool := {}
  /-- Memo for `codeMayEscapeStackAlloc` (per auto-outline candidate). -/
  stackEscCache     : Std.HashMap Name Bool := {}
  /-- Next unique `SvmState` linearity generation ID (lean-svm#54). -/
  nextStateTok      : Nat := 1
  /-- Currently live `SvmState` token on the active execution path (`none` in pure functions or
      after state has been consumed without returning a new state). -/
  curStateTok       : Option Nat := none
  /-- Recorded incoming `curStateTok` values at every `jmp` into join points that take no
      `SvmState`-carrying parameter (captures of an outer `SvmState` remain live only if every
      incoming jump preserves the same token). -/
  jpInStates        : Std.HashMap FVarId (Array (Option Nat)) := {}
  /-- First `SvmState` linearity violation encountered during lowering (thrown right after
      `lowerCode` finishes so existing `trapErrVars` diagnostics keep precedence on trapping
      hardware-syscall recovery probes). -/
  stateReuseErr?    : Option String := none

abbrev LowerM := StateT LowerState (Except String)

/-- The inlining context that is scoped per (tail / non-tail) lowering position. -/
structure InlineCtx where
  loops   : List (Name × BlockId × Array VReg × Array ValLayout)
  stack   : List Name
  nesting : Nat

def getInlineCtx : LowerM InlineCtx := do
  let st ← get
  return { loops := st.activeRecLoops, stack := st.inlineStack, nesting := st.loopNesting }

def setInlineCtx (c : InlineCtx) : LowerM Unit :=
  modify fun st => { st with activeRecLoops := c.loops, inlineStack := c.stack, loopNesting := c.nesting }

def freshVReg : LowerM VReg := do
  let st ← get
  let v := st.nextVReg
  set { st with nextVReg := v + 1 }
  return v

def newBlock (params : Array VReg := #[]) : LowerM BlockId := do
  let st ← get
  let id := st.blocks.size
  set { st with blocks := st.blocks.push { id, params } }
  return id

def switchBlock (id : BlockId) : LowerM Unit :=
  modify fun st => { st with curBlock := id }

def emit (s : Stmt) : LowerM Unit :=
  modify fun st =>
    let bid := st.curBlock
    let blk := st.blocks[bid]!
    { st with blocks := st.blocks.set! bid { blk with stmts := blk.stmts.push s } }

def setTerm (t : Term) : LowerM Unit :=
  modify fun st =>
    let bid := st.curBlock
    let blk := st.blocks[bid]!
    { st with blocks := st.blocks.set! bid { blk with term := t } }

private def curBlockTerminated : LowerM Bool := do
  let st ← get
  return st.blocks[st.curBlock]!.term != .unreach

def emitConst (val : UInt64) : LowerM VReg := do
  let r ← freshVReg
  emit (.constImm r val)
  return r

private def internString (s : String) : LowerM (UInt32 × UInt64) := do
  let st ← get
  let (pool', off, len) := st.rodata.internString s
  set { st with rodata := pool' }
  return (off, len)

/-- Allocate `size` bytes (8-byte aligned) on the sBPF stack frame (`r10 - total`), 0 heap! -/
private def allocStack (size : Nat) : LowerM VReg := do
  let aligned := ((size + 7) / 8) * 8
  let st ← get
  let newTotal := st.stackAllocBytes + aligned
  if newTotal > 4096 then
    throw s!"stack allocation exceeds Solana 4KB frame limit ({newTotal} bytes)"
  set { st with stackAllocBytes := newTotal }
  let r ← freshVReg
  emit (.stackAddr r (Int16.ofInt (-(newTotal : Int))))
  modify fun st => { st with allocExt := st.allocExt.insert r aligned }
  return r

/-- Record that `stackAddr` result `r` is the base of a `bytes`-byte stack buffer. -/
private def noteAllocExt (r : VReg) (bytes : Nat) : LowerM Unit :=
  modify fun st => { st with allocExt := st.allocExt.insert r bytes }

/-- Reuse ONE single 8-byte stack slot per function for fallible scalar helper out-pointers. -/
private def getOrAllocCallRetSlot : LowerM (VReg × Int16) := do
  let st ← get
  match st.callRetSlotOff? with
  | some sOff =>
    let r ← freshVReg
    emit (.stackAddr r sOff)
    noteAllocExt r 8
    return (r, sOff)
  | none =>
    let newTotal := st.stackAllocBytes + 8
    if newTotal > 4096 then
      throw s!"stack allocation exceeds Solana 4KB frame limit ({newTotal} bytes)"
    let sOff := Int16.ofInt (-(newTotal : Int))
    set { st with stackAllocBytes := newTotal, callRetSlotOff? := some sOff }
    let r ← freshVReg
    emit (.stackAddr r sOff)
    noteAllocExt r 8
    return (r, sOff)

/-- Reuse a stack arg-pack buffer of at least `needBytes` bytes for `> 5`-arg outlined helpers. -/
private def getOrAllocArgsPack (needBytes : Nat) : LowerM (VReg × Int16) := do
  let aligned := ((needBytes + 7) / 8) * 8
  let st ← get
  match st.callArgsPack? with
  | some (sOff, cap) =>
    if cap >= aligned then
      let r ← freshVReg
      emit (.stackAddr r sOff)
      noteAllocExt r cap
      return (r, sOff)
    else
      let newTotal := st.stackAllocBytes + aligned
      if newTotal > 4096 then
        throw s!"stack allocation exceeds Solana 4KB frame limit ({newTotal} bytes)"
      let newOff := Int16.ofInt (-(newTotal : Int))
      set { st with stackAllocBytes := newTotal, callArgsPack? := some (newOff, aligned) }
      let r ← freshVReg
      emit (.stackAddr r newOff)
      noteAllocExt r aligned
      return (r, newOff)
  | none =>
    let newTotal := st.stackAllocBytes + aligned
    if newTotal > 4096 then
      throw s!"stack allocation exceeds Solana 4KB frame limit ({newTotal} bytes)"
    let newOff := Int16.ofInt (-(newTotal : Int))
    set { st with stackAllocBytes := newTotal, callArgsPack? := some (newOff, aligned) }
    let r ← freshVReg
    emit (.stackAddr r newOff)
    noteAllocExt r aligned
    return (r, newOff)

mutual
/-- Check if a `Val` carries zero runtime data (all fields recursively erased). -/
def valIsAllErased : Val → Bool
  | .erased => true
  | .structVal fields => valListIsAllErased fields.toList
  | .ctorVal _ fields => valListIsAllErased fields.toList
  | _ => false

/-- Check if every `Val` in a list carries zero runtime data. -/
def valListIsAllErased : List Val → Bool
  | [] => true
  | v :: vs => valIsAllErased v && valListIsAllErased vs
end

/-- Materialize a `Nat` literal into a 64-bit register, rejecting values `≥ 2^64` instead of
    silently truncating them. -/
def emitCheckedNatLit (n : Nat) : LowerM VReg :=
  if n < 18446744073709551616 then emitConst n.toUInt64
  else throw s!"Nat literal {n} exceeds 64-bit register range (>= 2^64); use explicit UInt64.ofNat if modular truncation is intended"

mutual
/-- Materialize a strictly scalar `Val` as a single `VReg`.
    Soundness invariant: NEVER silently drops payload fields from a multi-slot constructor or struct! -/
def valToReg : Val → LowerM VReg
  | .reg r => return r
  | .natLit n => emitCheckedNatLit n
  | .erased => emitConst 0
  | .ctorVal tag fields =>
    if valListIsAllErased fields.toList then
      emitConst tag.toUInt64
    else if tag == 0 then
      -- Single-ctor scalar wrapper (e.g. `UInt64.mk`, `BitVec.ofFin`, `Fin.mk`, or `SvmStep.ok v st`
      -- with 1 non-erased scalar field and erased ghost fields).
      valToRegSingleLive fields.toList "expected scalar value for register, got multi-field constructor"
    else
      throw s!"cannot coerce non-scalar tagged constructor (tag={tag}) with payload into single register"
  | .structVal fields =>
    if valListIsAllErased fields.toList then
      emitConst 0
    else
      valToRegSingleLive fields.toList "expected scalar value for register, got multi-field struct"
  | .dynCtor tag payloads _ =>
    if payloads.isEmpty then return tag
    else throw s!"cannot coerce dynamic tagged sum with {payloads.size} payload register(s) into single register"
  | other => throw s!"expected scalar value for register, got: {repr other}"

/-- Extract and materialize the unique non-erased scalar field in a field list, failing if >1 live. -/
def valToRegSingleLive : List Val → String → LowerM VReg
  | [], _ => emitConst 0
  | v :: vs, msg =>
    if valIsAllErased v then valToRegSingleLive vs msg
    else if valListIsAllErased vs then valToReg v
    else throw msg
end

/-- Extract compile-time constant `Nat` if available (for `stackAlloc`, widths, etc.). -/
private def valToConstNat? : Val → Option Nat
  | .natLit n => some n
  | _ => none

/-- Look up a declaration's LCNF in `monoExt` (falling back to `baseExt`). -/
private def lookupDecl? (env : Environment) (name : Name) : Option (Decl .pure) :=
  match getDeclCore? env monoExt name with
  | some d => some d
  | none => getDeclCore? env baseExt name

/-- Determine constructor tag index from the Lean `Environment`. -/
private def getCtorIdx (env : Environment) (ctorName : Name) : Nat :=
  match env.find? ctorName with
  | some (.ctorInfo ci) => ci.cidx
  | _ =>
    match ctorName with
    | ``Bool.false => 0
    | ``Bool.true  => 1
    | ``LeanSVM.SvmStep.ok  => 0
    | ``LeanSVM.SvmStep.err => 1
    | ``Option.none => 0
    | ``Option.some => 1
    | ``Except.error => 0
    | ``Except.ok    => 1
    | _ => 0

/-- Check if `name` is an inductive constructor in `env`. -/
private def isCtor (env : Environment) (name : Name) : Bool :=
  match env.find? name with
  | some (.ctorInfo _) => true
  | _ => false

/-- Check if an LCNF type is a zero-cost erased type (`Unit`, `PUnit`, `SvmState`, `lcErased`).
    NOTE: `lcAny` is NEVER erased (it represents an unspecialized/polymorphic runtime value). -/
private def isErasedType (ty : Expr) : Bool :=
  match ty.consumeMData.getAppFn with
  | .const n _ =>
    n == ``Unit || n == ``PUnit || n == ``LeanSVM.SvmState || n == `lcErased
  | _ => false

/-- Unfold transparent type aliases (`abbrev` / `def`) to inspect the head type constructor. -/
private partial def unfoldTypeAlias (env : Environment) (ty : Expr) (fuel : Nat := 16)
    (seen : Std.HashSet Name := {}) : Expr :=
  if fuel == 0 then ty.consumeMData
  else
    let ty := ty.consumeMData
    match ty.getAppFn with
    | .const n us =>
      if n == ``LeanSVM.SvmState || n == ``LeanSVM.SvmStep || seen.contains n then ty
      else match env.find? n with
        | some (.defnInfo dv) =>
          unfoldTypeAlias env ((dv.value.instantiateLevelParams dv.levelParams us).beta
            ty.getAppArgs) (fuel - 1) (seen.insert n)
        | _ => ty
    | _ => ty

/-- Check whether an LCNF type (unfolding aliases) is directly `LeanSVM.SvmState`. -/
private def isSvmStateType (env : Environment) (ty : Expr) : Bool :=
  match (unfoldTypeAlias env ty).getAppFn with
  | .const n _ => n == ``LeanSVM.SvmState
  | _ => false

/-- Extract field types of constructor `ctorTy` after skipping `numParams` leading parameters
    and substituting `typeArgs` for them. -/
private def ctorFieldTypes (ctorTy : Expr) (numParams : Nat) (typeArgs : Array Expr) : Array Expr := Id.run do
  let mut cur := ctorTy
  for i in [0:numParams] do
    match cur with
    | .forallE _ _ body _ =>
      let arg := typeArgs.getD i (.bvar 0)
      cur := body.instantiate1 arg
    | _ => break
  let mut out : Array Expr := #[]
  while true do
    match cur with
    | .forallE _ dom body _ =>
      out := out.push dom
      cur := body.instantiate1 (.bvar 0)
    | _ => break
  return out

/-- Can a runtime value of LCNF type `ty` contain a `LeanSVM.SvmState` (directly, inside
    `SvmStep`, or nested inside a struct/product/inductive)? -/
private partial def typeMayHoldSvmState (env : Environment) (ty : Expr) (fuel : Nat := 24)
    (seen : Std.HashSet Name := {}) : Bool :=
  if fuel == 0 then false
  else
    let ty := unfoldTypeAlias env ty
    if (ty.find? fun e => e.isConstOf ``LeanSVM.SvmState || e.isConstOf ``LeanSVM.SvmStep).isSome then true
    else if ty.isSort then false
    else match ty.getAppFn with
      | .const n _ =>
        if n == ``Unit || n == ``PUnit || n == `lcErased || n == `lcAny ||
            n == ``Nat || n == ``Int || n == ``Bool || n == ``UInt8 || n == ``UInt16 ||
            n == ``UInt32 || n == ``UInt64 || n == ``USize || n == ``Fin || n == ``BitVec ||
            n == ``Char || n == ``String || n == ``Float || n == ``LeanSVM.ByteSlice ||
            seen.contains n then false
        else match env.find? n with
          | some (.inductInfo iv) =>
            let seen := seen.insert n
            let typeArgs := ty.getAppArgs
            iv.ctors.any fun c =>
              match env.find? c with
              | some (.ctorInfo cv) =>
                (ctorFieldTypes cv.type iv.numParams typeArgs).any fun fty =>
                  typeMayHoldSvmState env fty (fuel - 1) seen
              | _ => false
          | _ => false
      | _ => false

namespace STree

private partial def collectTokens (t : STree) (acc : Array Nat := #[]) : Array Nat :=
  match t with
  | .none => acc
  | .tok id => acc.push id
  | .svmStep val st => (collectTokens val acc).push st
  | .node fields => fields.foldl (fun a f => collectTokens f a) acc

private def tokens (t : STree) : Array Nat := collectTokens t #[]
private def hasToken (t : STree) : Bool := !(t.tokens.isEmpty)

private def field (t : STree) (idx : Nat) (isSvmStepErr : Bool := false) : STree :=
  match t with
  | .svmStep val st =>
    if idx == 0 then if isSvmStepErr then .none else val
    else if idx == 1 then .tok st
    else .none
  | .node fields => fields.getD idx .none
  | _ => .none

/-- Build an initial `STree` carrying token `id` in the `SvmState` position(s) of `ty`. -/
private partial def forType (env : Environment) (ty : Expr) (id : Nat) (fuel : Nat := 16)
    (seen : Std.HashSet Name := {}) : STree :=
  if fuel == 0 then .none
  else
    let ty := unfoldTypeAlias env ty
    match ty.getAppFn with
    | .const n _ =>
      if n == ``LeanSVM.SvmState then .tok id
      else if n == ``LeanSVM.SvmStep then .svmStep .none id
      else if ty.isSort || seen.contains n then .none
      else match env.find? n with
        | some (.inductInfo iv) =>
          if iv.ctors.length == 1 then
            match env.find? iv.ctors[0]! with
            | some (.ctorInfo cv) =>
              let fieldTys := ctorFieldTypes cv.type iv.numParams ty.getAppArgs
              let fields := fieldTys.map fun fty =>
                if typeMayHoldSvmState env fty then
                  forType env fty id (fuel - 1) (seen.insert n)
                else .none
              if fields.any (·.hasToken) then .node fields else .none
            | _ => .none
          else .none
        | _ => .none
    | _ => .none

/-- Replace every token inside `t` with `id` (preserving its structural wrapper shape). -/
private partial def retag (t : STree) (id : Nat) : STree :=
  match t with
  | .none => .none
  | .tok _ => .tok id
  | .svmStep val _ => .svmStep (retag val id) id
  | .node fields => .node (fields.map (retag · id))

end STree

private def freshStateTok : LowerM Nat := do
  let st ← get
  let id := st.nextStateTok
  set { st with nextStateTok := id + 1 }
  return id

private def recordStateErr (msg : String) : LowerM Unit :=
  modify fun st =>
    if st.stateReuseErr?.isSome then st else { st with stateReuseErr? := some msg }

private def checkLiveStateTok (id : Nat) (ctx : String) : LowerM Unit := do
  let cur := (← get).curStateTok
  if cur != some id then
    recordStateErr (s!"unsupported reuse of a stale `SvmState` in {ctx}: `SvmState` is erased to " ++
      "in-place sBPF memory without rollback, so each state may be used at most once per execution " ++
      "path (thread the updated state returned by the most recent `SolanaM` step instead of an " ++
      "earlier state)")

private def checkSTreeLive (t : STree) (ctx : String) : LowerM Nat := do
  let toks := t.tokens
  if toks.size > 1 then
    recordStateErr (s!"unsupported duplication of `SvmState` in {ctx}: a single value carries " ++
      "multiple `SvmState` tokens, which cannot be represented by in-place sBPF memory")
  for id in toks do
    checkLiveStateTok id ctx
  return toks.size

private def argSTree (sEnv : Std.HashMap FVarId STree) (a : Arg .pure) : STree :=
  match a with
  | .fvar f => sEnv.getD f .none
  | _ => .none

/-- Check linear `SvmState` usage across call/constructor/jump arguments `args`.
    Returns `(hasState, firstStateSTree)`. Rejects stale tokens, multiple state tokens in one
    argument list (e.g. passing the same `s` twice), and synthetic/unowned `SvmState` values
    (e.g. `SvmState.mk` / `SvmState.empty`) where an `SvmState` or `SvmStep` parameter is expected. -/
private def checkArgsStateLinear (args : Array (Arg .pure)) (paramTys? : Option (Array Expr))
    (sEnv : Std.HashMap FVarId STree) (ctx : String) (requireState : Bool := false) :
    LowerM (Bool × STree) := do
  let env := (← get).env
  let mut totalToks : Nat := 0
  let mut firstST : STree := .none
  for i in [0:args.size] do
    let t := argSTree sEnv args[i]!
    let n ← checkSTreeLive t ctx
    if n > 0 && !firstST.hasToken then firstST := t
    totalToks := totalToks + n
    if n == 0 then
      if let some ptys := paramTys? then
        if let some pty := ptys[i]? then
          let pty' := unfoldTypeAlias env pty
          let expectsLive := isSvmStateType env pty' || pty'.isAppOf ``LeanSVM.SvmStep
          if expectsLive then
            recordStateErr (s!"unsupported synthetic or unowned `SvmState` passed to {ctx}: " ++
              "every `SvmState` argument must come linearly from the live entrypoint/helper state")
  if totalToks > 1 then
    recordStateErr (s!"unsupported multiple `SvmState` arguments passed to {ctx}: `SvmState` is " ++
      "erased to a single in-place sBPF machine state and cannot be duplicated across arguments")
  if requireState && totalToks == 0 then
    recordStateErr (s!"unsupported synthetic or missing `SvmState` passed to {ctx}: every " ++
      "hardware intrinsic must receive the live `SvmState` token")
  return (totalToks > 0 || requireState, firstST)

private def peelForallTy (e : Expr) : Expr :=
  match e with
  | .forallE _ _ b _ => peelForallTy b
  | other => other

/-- Check whether `e` is a `Prop` type (erased at runtime, 0 registers). -/
private partial def isPropType (env : Environment) (e : Expr) : Bool :=
  match e.consumeMData with
  | .forallE _ _ b _ => isPropType env b
  | other =>
    match other.getAppFn with
    | .const n _ =>
      match env.find? n with
      | some ci =>
        match peelForallTy ci.type with
        | .sort l => l.isZero
        | _ => false
      | none => false
    | _ => false

/-- Maximum flat virtual registers allowed for a single unboxed value across register boundaries. -/
private def maxLayoutRegs : Nat := 16

/-- Extract a concrete `Nat` literal from an LCNF type expression (`Nat.lit` or `OfNat.ofNat`). -/
private def exprNatLit? (e : Expr) : Option Nat :=
  match e.consumeMData with
  | .lit (.natVal n) => some n
  | e =>
    if e.isAppOfArity ``OfNat.ofNat 3 then
      match (e.getArg! 1).consumeMData with
      | .lit (.natVal n) => some n
      | _ => none
    else none

/-- Compute the exact multi-register `ValLayout` of any monomorphic LCNF type `ty` in `env`.
    Returns `none` for unrepresentable types (recursive inductives, closures, heap types like
    `String`/`Array`, indexed families, dependent runtime fields, or widths `> maxLayoutRegs`)
    so register boundaries NEVER silently truncate multi-register values to 1 register! -/
partial def computeLayout? (env : Environment) (ty : Expr)
    (visited : Std.HashSet Name := {}) (fuel : Nat := 16) : Option ValLayout :=
  if fuel == 0 then none
  else
    let ty := ty.consumeMData
    if ty.isSort then some .erased
    else if ty.isForall then none
    else if isPropType env ty then some .erased
    else
      match ty.getAppFn with
      | .const n _ =>
        if n == ``Unit || n == ``PUnit || n == ``LeanSVM.SvmState || n == `lcErased then
          some .erased
        else if n == `lcAny then
          -- Polymorphic/unspecialized boxed object in Mono LCNF: cannot assume 1 scalar register!
          none
        else if n == ``UInt64 || n == ``UInt32 || n == ``UInt16 || n == ``UInt8 ||
                n == ``USize || n == ``Bool || n == ``Nat || n == ``Char then
          some .scalar
        else if n == ``Int64 || n == ``Int32 || n == ``Int16 || n == ``Int8 then
          -- Signed integer types are not lowered with signed arithmetic/comparison semantics;
          -- reject them instead of silently treating them as unsigned 64-bit scalars.
          none
        else if n == ``BitVec then
          -- Only allow concrete machine-width unsigned `BitVec` (8/16/32/64); reject `w > 64` or unsupported widths!
          match ty.getAppArgs[0]? with
          | some wExpr =>
            match exprNatLit? wExpr with
            | some w => if w == 8 || w == 16 || w == 32 || w == 64 then some .scalar else none
            | none => none
          | none => none
        else if n == ``Fin then
          -- Only allow `Fin bound` when `bound` is a concrete literal fitting in a 64-bit register (`≤ 2^64`).
          match ty.getAppArgs[0]? with
          | some bExpr =>
            match exprNatLit? bExpr with
            | some b => if b <= 18446744073709551616 then some .scalar else none
            | none => none
          | none => none
        else if n == ``String || n == ``Array || n == ``ByteArray ||
                n == ``Float || n == ``Float32 then
          none
        else if visited.contains n then
          none
        else
          let typeArgs := ty.getAppArgs
          match env.find? n with
          | some (.defnInfo di) =>
            -- Transparent type synonym / `abbrev` (e.g. `LeanSVM.Ptr := UInt64`, `AccountView := Ptr`).
            let unfolded := di.value.beta typeArgs
            computeLayout? env unfolded (visited.insert n) (fuel - 1)
          | some (.inductInfo ii) =>
            if ii.isRec || ii.numIndices > 0 then none
            else
              let visited' := visited.insert n
              let ctorLayouts? : Option (Array (Array ValLayout)) := Id.run do
                let mut allCtors : Array (Array ValLayout) := #[]
                for ctorName in ii.ctors do
                  let some (.ctorInfo ci) := env.find? ctorName | return none
                  if ci.numParams > typeArgs.size then return none
                  -- Instantiate `ci.numParams` leading forall binders with `typeArgs`.
                  let mut curTy := ci.type
                  for i in [0:ci.numParams] do
                    match curTy.consumeMData with
                    | .forallE _ _ body _ => curTy := body.instantiate1 typeArgs[i]!
                    | _ => return none
                  let mut fieldLayouts : Array ValLayout := #[]
                  for _ in [0:ci.numFields] do
                    match curTy.consumeMData with
                    | .forallE _ dom body _ =>
                      if isPropType env dom then
                        fieldLayouts := fieldLayouts.push .erased
                      else if dom.hasLooseBVars then
                        return none
                      else
                        match computeLayout? env dom visited' (fuel - 1) with
                        | some fl => fieldLayouts := fieldLayouts.push fl
                        | none => return none
                      curTy := body
                    | _ => return none
                  allCtors := allCtors.push fieldLayouts
                return some allCtors
              match ctorLayouts? with
              | none => none
              | some allCtors =>
                if allCtors.isEmpty then
                  some .erased
                else if allCtors.size == 1 then
                  let fls := allCtors[0]!
                  let w := fls.foldl (fun acc f => acc + f.width) 0
                  if w > maxLayoutRegs then none else some (.struct fls)
                else
                  let maxPay := allCtors.foldl (fun m fls =>
                    max m (fls.foldl (fun acc f => acc + f.width) 0)) 0
                  if maxPay == 0 then
                    some .enumTag
                  else if 1 + maxPay > maxLayoutRegs then
                    none
                  else
                    some (.taggedSum allCtors maxPay)
          | _ => none
      | _ => none

/-- Require a valid multi-register `ValLayout` at a register boundary, or fail loudly at compile time. -/
private def requireLayout (env : Environment) (ty : Expr) (what : String) : LowerM ValLayout :=
  match computeLayout? env ty with
  | some l => pure l
  | none =>
    throw s!"unsupported non-scalar/unrepresentable type `{ty}` at {what} (cannot safely map to fixed sBPF registers)"

mutual
/-- Reconstruct a `Val` from a flat `regs` array starting at `pos` according to `layout`.
    Total & verified: always consumes exactly `layout.width` registers. -/
def unpackValFromRegs (layout : ValLayout) (regs : Array VReg) (pos : Nat) :
    Except String (Val × Nat) :=
  match layout with
  | .erased => .ok (.erased, pos)
  | .scalar | .enumTag =>
    if h : pos < regs.size then
      .ok (.reg regs[pos], pos + 1)
    else
      .error s!"register unpack underflow at pos {pos} (have {regs.size} regs)"
  | .struct fieldLayouts => do
    let (fields, nextPos) ← unpackListFromRegs fieldLayouts.toList regs pos
    return (.structVal fields.toArray, nextPos)
  | .taggedSum ctorLayouts maxPay =>
    if pos + 1 + maxPay <= regs.size then
      let tagReg := regs[pos]!
      let payloads := regs.extract (pos + 1) (pos + 1 + maxPay)
      .ok (.dynCtor tagReg payloads (some ctorLayouts), pos + 1 + maxPay)
    else
      .error s!"register unpack underflow for taggedSum at pos {pos} (need {1 + maxPay}, have {regs.size})"

def unpackListFromRegs : List ValLayout → Array VReg → Nat → Except String (List Val × Nat)
  | [], _, pos => .ok ([], pos)
  | l :: ls, regs, pos => do
    let (v, p1) ← unpackValFromRegs l regs pos
    let (vs, p2) ← unpackListFromRegs ls regs p1
    return (v :: vs, p2)
end

/-- Pad `rs` with zero-initialized registers up to `n`, failing if `rs.size > n`. -/
def padRegsTo (rs : Array VReg) (n : Nat) : LowerM (Array VReg) :=
  if rs.size > n then
    throw s!"layout mismatch: payload width {rs.size} exceeds taggedSum maxPayloadRegs {n}"
  else
    let rec go : Nat → Array VReg → LowerM (Array VReg)
      | 0, out => return out
      | k + 1, out => do
        let z ← emitConst 0
        go k (out.push z)
    go (n - rs.size) rs

mutual
/-- Flatten a `Val` into exactly `layout.width` virtual registers according to `layout`.
    Soundness invariant: NEVER silently drops any non-erased field or payload! -/
def packValToLayout (v : Val) (layout : ValLayout) : LowerM (Array VReg) := do
  match layout with
  | .erased =>
    if valIsAllErased v then return #[]
    else throw s!"layout mismatch: expected erased value, got {repr v}"
  | .scalar =>
    return #[← valToReg v]
  | .enumTag =>
    match v with
    | .reg r => return #[r]
    | .natLit n => return #[← emitCheckedNatLit n]
    | .ctorVal tag fields =>
      if valListIsAllErased fields.toList then return #[← emitConst tag.toUInt64]
      else throw s!"layout mismatch: expected payload-free enum tag, got {repr v}"
    | .dynCtor tag payloads _ =>
      if payloads.isEmpty then return #[tag]
      else throw s!"layout mismatch: expected payload-free enum tag, got {repr v}"
    | other => throw s!"layout mismatch: expected enum tag, got {repr other}"
  | .struct fieldLayouts =>
    let packFields (fields : Array Val) : LowerM (Array VReg) := do
      if !valListIsAllErased (fields.extract fieldLayouts.size fields.size).toList then
        throw s!"layout mismatch: struct value has extra non-erased field(s)"
      packFieldsToLayouts fields 0 fieldLayouts.toList
    match v with
    | .structVal fields => packFields fields
    | .ctorVal 0 fields => packFields fields
    | .erased =>
      if layout.width == 0 then return #[]
      else throw s!"layout mismatch: expected struct of width {layout.width}, got .erased"
    | .reg r =>
      -- Mono LCNF occasionally erases 1-live-field newtype wrappers directly to a scalar register.
      if layout.width == 1 then return #[r]
      else throw s!"layout mismatch: expected struct of width {layout.width}, got scalar reg v{r}"
    | .natLit n =>
      if layout.width == 1 then return #[← emitCheckedNatLit n]
      else throw s!"layout mismatch: expected struct of width {layout.width}, got natLit {n}"
    | other => throw s!"layout mismatch: expected struct {repr fieldLayouts}, got {repr other}"
  | .taggedSum ctorLayouts maxPay =>
    match v with
    | .ctorVal tag fields =>
      if h : tag < ctorLayouts.size then
        let cLayouts := ctorLayouts[tag]
        if !valListIsAllErased (fields.extract cLayouts.size fields.size).toList then
          throw s!"layout mismatch: constructor tag {tag} has extra non-erased field(s)"
        let payRegs ← packFieldsToLayouts fields 0 cLayouts.toList
        let padded ← padRegsTo payRegs maxPay
        let tagReg ← emitConst tag.toUInt64
        return #[tagReg] ++ padded
      else
        throw s!"layout mismatch: constructor tag {tag} out of range ({ctorLayouts.size} ctors)"
    | .dynCtor tagReg payloads _ =>
      let padded ← padRegsTo payloads maxPay
      return #[tagReg] ++ padded
    | .reg tagReg =>
      if maxPay == 0 then return #[tagReg]
      else throw s!"layout mismatch: cannot widen scalar reg v{tagReg} into taggedSum (maxPay={maxPay})"
    | other => throw s!"layout mismatch: expected taggedSum (maxPay={maxPay}), got {repr other}"
termination_by sizeOf layout
decreasing_by
  all_goals simp_wf
  · cases fieldLayouts; simp; omega
  · have hElem : sizeOf ctorLayouts[tag] < sizeOf ctorLayouts := Array.sizeOf_getElem ctorLayouts tag h
    have hList : sizeOf ctorLayouts[tag].toList < sizeOf ctorLayouts[tag] := by
      cases ctorLayouts[tag]; simp
    omega

/-- Flatten a list of field layouts from `fields` starting at index `idx`. -/
def packFieldsToLayouts (fields : Array Val) (idx : Nat) : List ValLayout → LowerM (Array VReg)
  | [] => return #[]
  | fl :: fls => do
    let r1 ← packValToLayout (fields.getD idx .erased) fl
    let r2 ← packFieldsToLayouts fields (idx + 1) fls
    return r1 ++ r2
termination_by ls => sizeOf ls
end

/-- Look up whether `v` was defined by a `.constImm` statement in the current function's blocks. -/
private def findConstImm? (st : LowerState) (v : VReg) : Option UInt64 := Id.run do
  for blk in st.blocks do
    for s in blk.stmts do
      match s with
      | .constImm d c => if d == v then return some c
      | _ => pure ()
  return none

/-- Guarantee an sBPF error exit code register is strictly non-zero (in Solana sBPF, `r0 == 0`
    means SUCCESS!). Static non-zero constants pass through with 0 extra instructions;
    static `0` maps to `Err.customBase`; dynamic values emit a `!= 0` fallback guard. -/
private def ensureNonZeroErrReg (r : VReg) : LowerM VReg := do
  match findConstImm? (← get) r with
  | some c =>
    if c != 0 then return r
    else emitConst Err.customBase
  | none =>
    let nzBlk ← newBlock #[]
    let zeroBlk ← newBlock #[]
    let outReg ← freshVReg
    let joinBlk ← newBlock #[outReg]
    setTerm (.brCmpImm .ne r 0 nzBlk #[] zeroBlk #[])
    switchBlock nzBlk
    setTerm (.jmp joinBlk #[r])
    switchBlock zeroBlk
    let fallback ← emitConst Err.customBase
    setTerm (.jmp joinBlk #[fallback])
    switchBlock joinBlk
    return outReg

/-- Materialize an error code `Val` into a strictly non-zero `VReg` so `SolanaM.fail` /
    `SvmStep.err` can NEVER exit `0` (Solana SUCCESS). -/
private def ensureNonZeroErrVal (v : Val) : LowerM VReg := do
  match v with
  | .natLit n =>
    if n % 18446744073709551616 == 0 then emitConst Err.customBase
    else emitCheckedNatLit n
  | .erased => emitConst Err.customBase
  | _ =>
    let r ← valToReg v
    ensureNonZeroErrReg r

/-- Map `Val` of a `SolanaM Unit` / `UInt64` entrypoint return to the `r0` exit code `VReg`. -/
private def lowerEntryReturn (v : Val) : LowerM Unit := do
  match v with
  | .reg r => setTerm (.ret r)
  | .natLit n =>
    let r ← emitCheckedNatLit n
    setTerm (.ret r)
  | .erased =>
    let r ← emitConst 0
    setTerm (.ret r)
  | .ctorVal 0 _ =>
    -- `SvmStep.ok () st` -> return 0 (success!)
    let r ← emitConst 0
    setTerm (.ret r)
  | .ctorVal 1 fields =>
    -- `SvmStep.err code st` -> return strictly non-zero `code`!
    let codeVal := fields.getD 0 .erased
    let r ← ensureNonZeroErrVal codeVal
    setTerm (.ret r)
  | .structVal fields =>
    -- e.g. `SolanaM.runEntry` returning `(code, st)`
    let r ← valToReg (fields.getD 0 .erased)
    setTerm (.ret r)
  | .dynCtor tag payloads _ =>
    -- Dynamic `SvmStep Unit`: if tag == 0 -> return 0, else return strictly non-zero `payloads[0]`
    let okBlk ← newBlock
    let errBlk ← newBlock
    setTerm (.brCmpImm .eq tag 0 okBlk #[] errBlk #[])
    switchBlock okBlk
    let zeroReg ← emitConst 0
    setTerm (.ret zeroReg)
    switchBlock errBlk
    if h : 0 < payloads.size then
      let r ← ensureNonZeroErrReg payloads[0]
      setTerm (.ret r)
    else
      throw "entrypoint dynamic SvmStep error missing error-code payload register"
  | other => throw s!"unsupported entrypoint return value: {repr other}"

/-- Lower an LCNF `Arg .pure` using the local variable map. -/
private def lowerArg (envMap : Std.HashMap FVarId Val) (a : Arg .pure) : Val :=
  match a with
  | .fvar fid => envMap.getD fid .erased
  | .erased | .type .. => .erased

/-- Lower a known binary scalar operation (`UInt64`, `UInt32`, `UInt16`, `UInt8`, `Nat`). -/
def lowerBinScalar (op : BinOp) (mask? : Option UInt64) (a b : Val) : LowerM Val := do
  let ra ← valToReg a
  let rb ← valToReg b
  let dst ← freshVReg
  emit (.binOp op dst ra rb)
  match mask? with
  | some mask =>
    let m ← emitConst mask
    let masked ← freshVReg
    emit (.binOp .and64 masked dst m)
    return .reg masked
  | none => return .reg dst

/-- Lower sub-64-bit unsigned shifts (`UInt8` with `shiftMask = 7, valMask = 0xFF`;
    `UInt16` with `shiftMask = 15, valMask = 0xFFFF`), matching Lean 4's exact bit-width
    shift semantics (`(a <<< (b % W)) % 2^W` and `(a % 2^W) >>> (b % W)`). -/
def lowerMaskedShift (isLeft : Bool) (shiftMask valMask : UInt64) (a b : Val) : LowerM Val := do
  let ra ← valToReg a
  let rb ← valToReg b
  let sm ← emitConst shiftMask
  let bMasked ← freshVReg
  emit (.binOp .and64 bMasked rb sm)
  if isLeft then
    let shifted ← freshVReg
    emit (.binOp .lsh64 shifted ra bMasked)
    let vm ← emitConst valMask
    let dst ← freshVReg
    emit (.binOp .and64 dst shifted vm)
    return .reg dst
  else
    let vm ← emitConst valMask
    let aMasked ← freshVReg
    emit (.binOp .and64 aMasked ra vm)
    let dst ← freshVReg
    emit (.binOp .rsh64 dst aMasked bMasked)
    return .reg dst

/-- Lower Lean's unbounded `Nat.add` with checked unsigned 64-bit overflow trapping:
    - Constant path: folds `x + y` at compile time when `< 2^64`, or emits immediate
      `Err.arithmeticOverflow` exit when `x + y ≥ 2^64`.
    - Dynamic path: computes `sum = ra + rb`; if `sum < ra` (iff `ra.toNat + rb.toNat ≥ 2^64`),
      exits with `Err.arithmeticOverflow` instead of silently wrapping modulo `2^64`!
    Guarantees every successful execution matches unbounded Lean `Nat.add` bit-for-bit. -/
def lowerNatAdd (a b : Val) : LowerM Val := do
  match a, b with
  | .natLit x, .natLit y =>
    if x + y < 18446744073709551616 then
      return .natLit (x + y)
    else
      let errReg ← emitConst Err.arithmeticOverflow
      setTerm (.ret errReg)
      let deadBlk ← newBlock #[]
      switchBlock deadBlk
      return .reg errReg
  | _, _ =>
    let ra ← valToReg a
    let rb ← valToReg b
    let sum ← freshVReg
    emit (.binOp .add64 sum ra rb)
    let ovfBlk ← newBlock #[]
    let okBlk ← newBlock #[]
    setTerm (.brCmp .ult sum ra ovfBlk #[] okBlk #[])
    switchBlock ovfBlk
    let errReg ← emitConst Err.arithmeticOverflow
    setTerm (.ret errReg)
    switchBlock okBlk
    return .reg sum

/-- Lower Lean's unbounded `Nat.mul` with checked unsigned 64-bit overflow trapping:
    - Constant path: folds `x * y` at compile time when `< 2^64`, or emits immediate
      `Err.arithmeticOverflow` exit when `x * y ≥ 2^64`.
    - Dynamic path: computes `prod = ra * rb`; if `ra == 0`, succeeds immediately (`0 * b = 0`);
      otherwise computes `quot = prod / ra` (safe because `ra ≠ 0`) and exits with
      `Err.arithmeticOverflow` iff `quot ≠ rb` (iff `ra.toNat * rb.toNat ≥ 2^64`)!
    Guarantees every successful execution matches unbounded Lean `Nat.mul` bit-for-bit. -/
def lowerNatMul (a b : Val) : LowerM Val := do
  match a, b with
  | .natLit x, .natLit y =>
    if x * y < 18446744073709551616 then
      return .natLit (x * y)
    else
      let errReg ← emitConst Err.arithmeticOverflow
      setTerm (.ret errReg)
      let deadBlk ← newBlock #[]
      switchBlock deadBlk
      return .reg errReg
  | _, _ =>
    let ra ← valToReg a
    let rb ← valToReg b
    let prod ← freshVReg
    emit (.binOp .mul64 prod ra rb)
    let nzBlk ← newBlock #[]
    let ovfBlk ← newBlock #[]
    let okBlk ← newBlock #[]
    setTerm (.brCmpImm .eq ra 0 okBlk #[] nzBlk #[])
    switchBlock nzBlk
    let quot ← freshVReg
    emit (.binOp .div64 quot prod ra)
    setTerm (.brCmp .eq quot rb okBlk #[] ovfBlk #[])
    switchBlock ovfBlk
    let errReg ← emitConst Err.arithmeticOverflow
    setTerm (.ret errReg)
    switchBlock okBlk
    return .reg prod

/-- Lower Lean's saturating `Nat.sub` (`if a < b then 0 else a - b`) so `(0 : Nat) - 1 = 0`
    matches Lean semantics instead of wrapping modulo `2^64`. -/
def lowerSaturatingSub (a b : Val) : LowerM Val := do
  match a, b with
  | .natLit x, .natLit y => return .natLit (x - y)
  | _, _ =>
    let ra ← valToReg a
    let rb ← valToReg b
    let jp ← freshVReg
    let underBlk ← newBlock
    let okBlk ← newBlock
    let joinBlk ← newBlock #[jp]
    setTerm (.brCmp .ult ra rb underBlk #[] okBlk #[])
    switchBlock underBlk
    let zeroReg ← emitConst 0
    setTerm (.jmp joinBlk #[zeroReg])
    switchBlock okBlk
    let diff ← freshVReg
    emit (.binOp .sub64 diff ra rb)
    setTerm (.jmp joinBlk #[diff])
    switchBlock joinBlk
    return .reg jp

/-- Lower total Lean `div`/`mod` (`x / 0 = 0`, `x % 0 = x`) so dynamic zero divisors never
    raise sBPF `DivisionByZero`. For `.div32`/`.mod32`, masks `b` (and `a` on the zero-mod path)
    to 32 bits so high bits cannot bypass the zero guard; `VRange` folds away the mask and guard
    whenever operands are statically known to be 32-bit / nonzero! -/
def lowerDivModScalar (op : BinOp) (a b : Val) : LowerM Val := do
  let isDiv := match op with | .div64 | .div32 => true | _ => false
  let mask32IfNeeded (r : VReg) : LowerM VReg := do
    if op.is32 then
      let m ← emitConst 0xFFFFFFFF
      let out ← freshVReg
      emit (.binOp .and64 out r m)
      return out
    else return r
  match b with
  | .natLit n =>
    let eff := if op.is32 then n % 4294967296 else n % 18446744073709551616
    if eff == 0 then
      if isDiv then return .reg (← emitConst 0)
      else return .reg (← mask32IfNeeded (← valToReg a))
    let ra ← valToReg a
    let rb ← emitConst eff.toUInt64
    let dst ← freshVReg
    emit (.binOp op dst ra rb)
    return .reg dst
  | _ =>
    let ra ← valToReg a
    let rb ← valToReg b
    let rbCheck ← mask32IfNeeded rb
    let jp ← freshVReg
    let nzBlk ← newBlock
    let zeroBlk ← newBlock
    let joinBlk ← newBlock #[jp]
    setTerm (.brCmpImm .ne rbCheck 0 nzBlk #[] zeroBlk #[])
    switchBlock nzBlk
    let dst ← freshVReg
    emit (.binOp op dst ra rbCheck)
    setTerm (.jmp joinBlk #[dst])
    switchBlock zeroBlk
    let z ← if isDiv then emitConst 0 else mask32IfNeeded ra
    setTerm (.jmp joinBlk #[z])
    switchBlock joinBlk
    return .reg jp

/-- Lower exact Lean `Nat.div` / `Nat.mod`: handles compile-time `b ≥ 2^64` directly
    (`a / b = 0`, `a % b = a` since `a < 2^64 ≤ b`) and delegates otherwise to `lowerDivModScalar`. -/
def lowerNatDivMod (op : BinOp) (a b : Val) : LowerM Val := do
  match b with
  | .natLit n =>
    if n >= 18446744073709551616 then
      let isDiv := match op with | .div64 | .div32 => true | _ => false
      if isDiv then return .reg (← emitConst 0)
      else return .reg (← valToReg a)
    else lowerDivModScalar op a (.natLit n)
  | _ => lowerDivModScalar op a b

/-- Lower a known scalar comparison (`UInt64/32/16/8`, `Nat`, `Bool`). -/
def lowerCmpScalar (op : CmpOp) (a b : Val) : LowerM Val := do
  let ra ← valToReg a
  let rb ← valToReg b
  let dst ← freshVReg
  emit (.cmp op dst ra rb)
  return .reg dst

/-- Strip Lean LCNF's `._redArg` arity-reduction suffix if present. -/
def stripRedArg (n : Name) : Name × Bool :=
  match n with
  | .str p "_redArg" => (p, true)
  | _ => (n, false)

/-- Expected count of non-`SvmState` runtime arguments for every LeanSVM hardware intrinsic. -/
def hardwareIntrinsicRuntimeArity? : Name → Option Nat
  | ``LeanSVM.rawLoadU8 | ``LeanSVM.rawLoadU16 | ``LeanSVM.rawLoadU32 | ``LeanSVM.rawLoadU64
  | ``LeanSVM.rawStackAlloc | ``LeanSVM.sysLog | ``LeanSVM.sysGetClock | ``LeanSVM.sysGetRent => some 1
  | ``LeanSVM.rawStoreU8 | ``LeanSVM.rawStoreU16 | ``LeanSVM.rawStoreU32 | ``LeanSVM.rawStoreU64
  | ``LeanSVM.sysSetReturnData => some 2
  | ``LeanSVM.sysLogComputeUnits => some 0
  | ``LeanSVM.sysMemcpy | ``LeanSVM.sysMemset | ``LeanSVM.sysSha256 | ``LeanSVM.sysKeccak256
  | ``LeanSVM.sysBlake3 | ``LeanSVM.sysGetReturnData => some 3
  | ``LeanSVM.sysMemcmp | ``LeanSVM.sysCreateProgramAddress | ``LeanSVM.sysSecp256k1Recover => some 4
  | ``LeanSVM.sysLog64 | ``LeanSVM.sysInvokeSignedC
  | ``LeanSVM.sysTryFindProgramAddress => some 5
  | _ => none

/-- Lower saturating unsigned narrowing (`UInt{32,16,8}.ofNatTruncate`):
    `if v > maxVal then maxVal else v` (clamping instead of modular wraparound!). -/
def lowerClampScalar (v : Val) (maxVal : UInt64) : LowerM Val := do
  match v with
  | .natLit n =>
    let clamped : UInt64 := if n >= maxVal.toNat then maxVal else n.toUInt64
    return .reg (← emitConst clamped)
  | _ =>
    let r ← valToReg v
    let maxR ← emitConst maxVal
    let clampBlk ← newBlock #[]
    let keepBlk ← newBlock #[]
    let res ← freshVReg
    let joinBlk ← newBlock #[res]
    setTerm (.brCmp .ugt r maxR clampBlk #[] keepBlk #[])
    switchBlock clampBlk
    setTerm (.jmp joinBlk #[maxR])
    switchBlock keepBlk
    setTerm (.jmp joinBlk #[r])
    switchBlock joinBlk
    return .reg res

/-- Explicit allowlist of Lean 4 builtin scalar `BEq` / `DecidableEq` instances whose `bne`
    semantics are guaranteed identical to raw 64-bit unsigned register inequality (`cmp .ne`).
    Any custom `BEq` instance MUST NOT be in this list so `bne` lowers through the actual
    `BEq.beq` implementation instead of ignoring custom equality! -/
def isBuiltinScalarBEq (nm : Name) : Bool :=
  let (base, _) := stripRedArg nm
  base == `UInt64.beq || base == `UInt32.beq || base == `UInt16.beq ||
  base == `UInt8.beq  || base == `USize.beq  || base == ``Nat.beq    ||
  base == ``Bool.beq  || base == `Char.beq   ||
  base == ``UInt64.decEq || base == ``UInt32.decEq || base == ``UInt16.decEq ||
  base == ``UInt8.decEq  || base == ``USize.decEq  || base == ``Nat.decEq    ||
  base == ``Bool.decEq   || base == `Char.decEq    ||
  base == ``instDecidableEqUInt64 || base == ``instDecidableEqUInt32 ||
  base == ``instDecidableEqUInt16 || base == ``instDecidableEqUInt8  ||
  base == ``instDecidableEqUSize  || base == ``instDecidableEqNat    ||
  base == ``instDecidableEqBool   || base == ``instDecidableEqChar   ||
  base == `instBEqUInt64 || base == `instBEqUInt32 || base == `instBEqUInt16 ||
  base == `instBEqUInt8  || base == `instBEqUSize  || base == `instBEqNat    ||
  base == `instBEqBool   || base == `instBEqChar

private def tryLowerPrimitiveBody (baseName : Name) (isRedArg : Bool) (vals nonErased : Array Val) : LowerM (Option Val) := do
  match baseName with
  -- === LeanSVM Hardware Memory Intrinsics ===
  | ``LeanSVM.rawLoadU8 =>
    let ptr ← valToReg (vals.getD 0 .erased)
    let r ← freshVReg; emit (.load .b1 r ptr 0)
    return some (.ctorVal 0 #[.reg r, .erased])
  | ``LeanSVM.rawLoadU16 =>
    let ptr ← valToReg (vals.getD 0 .erased)
    let r ← freshVReg; emit (.load .b2 r ptr 0)
    return some (.ctorVal 0 #[.reg r, .erased])
  | ``LeanSVM.rawLoadU32 =>
    let ptr ← valToReg (vals.getD 0 .erased)
    let r ← freshVReg; emit (.load .b4 r ptr 0)
    return some (.ctorVal 0 #[.reg r, .erased])
  | ``LeanSVM.rawLoadU64 =>
    let ptr ← valToReg (vals.getD 0 .erased)
    let r ← freshVReg; emit (.load .b8 r ptr 0)
    return some (.ctorVal 0 #[.reg r, .erased])
  | ``LeanSVM.rawStoreU8 =>
    let ptr ← valToReg (vals.getD 0 .erased)
    let v   ← valToReg (vals.getD 1 .erased)
    emit (.store .b1 ptr 0 v)
    return some (.ctorVal 0 #[.erased, .erased])
  | ``LeanSVM.rawStoreU16 =>
    let ptr ← valToReg (vals.getD 0 .erased)
    let v   ← valToReg (vals.getD 1 .erased)
    emit (.store .b2 ptr 0 v)
    return some (.ctorVal 0 #[.erased, .erased])
  | ``LeanSVM.rawStoreU32 =>
    let ptr ← valToReg (vals.getD 0 .erased)
    let v   ← valToReg (vals.getD 1 .erased)
    emit (.store .b4 ptr 0 v)
    return some (.ctorVal 0 #[.erased, .erased])
  | ``LeanSVM.rawStoreU64 =>
    let ptr ← valToReg (vals.getD 0 .erased)
    let v   ← valToReg (vals.getD 1 .erased)
    emit (.store .b8 ptr 0 v)
    return some (.ctorVal 0 #[.erased, .erased])

  -- === Stack Buffer Allocation (Zero Heap!) ===
  | ``LeanSVM.rawStackAlloc =>
    if (← get).loopNesting != 0 then
      throw "LeanSVM.stackAlloc cannot be called inside a tail-recursive loop (a static r10-relative slot would alias across iterations, diverging from Runtime.rawStackAlloc; hoist stackAlloc outside the loop or outline the helper)"
    let sizeVal := vals.getD 0 .erased
    let sizeNat ← match valToConstNat? sizeVal with
      | some n => pure n
      | none =>
        match sizeVal with
        | .reg vr =>
          let st ← get
          -- Build constant + alias map across lowered blocks (including constant block params!)
          let mut constMap : Std.HashMap VReg UInt64 := {}
          for blk in st.blocks do
            for s in blk.stmts do
              match s with
              | .constImm d c => constMap := constMap.insert d c
              | _ => pure ()
          for _ in [0:4] do
            for blk in st.blocks do
              for s in blk.stmts do
                match s with
                | .mov d src =>
                  if let some c := constMap.get? src then
                    constMap := constMap.insert d c
                | _ => pure ()
              if !blk.params.isEmpty then
                -- Check incoming edges to `blk`
                let mut edges : Array (Array VReg) := #[]
                for pb in st.blocks do
                  match pb.term with
                  | .jmp t a => if t == blk.id then edges := edges.push a
                  | .br _ t ta e ea | .brCmp _ _ _ t ta e ea | .brCmpImm _ _ _ t ta e ea =>
                    if t == blk.id then edges := edges.push ta
                    if e == blk.id then edges := edges.push ea
                  | _ => pure ()
                if !edges.isEmpty then
                  for k in [0:blk.params.size] do
                    let mut common? : Option UInt64 := none
                    let mut ok := true
                    for e in edges do
                      if k < e.size then
                        match constMap.get? e[k]! with
                        | some cv =>
                          match common? with
                          | none => common? := some cv
                          | some prev => if prev != cv then ok := false
                        | none => ok := false
                      else ok := false
                    if ok then
                      if let some cv := common? then
                        constMap := constMap.insert blk.params[k]! cv
          match constMap.get? vr with
          | some c => pure c.toNat
          | none =>
            let mut info := ""
            for blk in st.blocks do
              if blk.params.contains vr then
                info := info ++ s!" paramOf(bb{blk.id},params={blk.params})"
              for s in blk.stmts do
                if s.defReg? == some vr then
                  info := info ++ s!" stmt({reprStr s})"
            throw s!"LeanSVM.stackAlloc requires a compile-time constant byte size (got reg {vr}{info} in blocks={st.blocks.size})"
        | other => throw s!"LeanSVM.stackAlloc requires a compile-time constant byte size (got {repr other})"
    let ptrReg ← allocStack sizeNat
    return some (.ctorVal 0 #[.reg ptrReg, .erased])

  -- === Solana Syscall Intrinsics ===
  | ``LeanSVM.sysLog =>
    match vals.getD 0 .erased with
    | .strLit off len =>
      let rPtr ← freshVReg; emit (.constRodata rPtr off)
      let rLen ← emitConst len
      emit (.syscall none "sol_log_" #[rPtr, rLen])
      return some (.ctorVal 0 #[.erased, .erased])
    | _ => throw "LeanSVM.log requires a compile-time String literal (zero heap allocation)"
  | ``LeanSVM.sysLog64 =>
    let r0 ← valToReg (vals.getD 0 .erased)
    let r1 ← valToReg (vals.getD 1 .erased)
    let r2 ← valToReg (vals.getD 2 .erased)
    let r3 ← valToReg (vals.getD 3 .erased)
    let r4 ← valToReg (vals.getD 4 .erased)
    emit (.syscall none "sol_log_64_" #[r0, r1, r2, r3, r4])
    return some (.ctorVal 0 #[.erased, .erased])
  | ``LeanSVM.sysLogComputeUnits =>
    emit (.syscall none "sol_log_compute_units_" #[])
    return some (.ctorVal 0 #[.erased, .erased])
  | ``LeanSVM.sysMemcpy =>
    let r0 ← valToReg (vals.getD 0 .erased)
    let r1 ← valToReg (vals.getD 1 .erased)
    let r2 ← valToReg (vals.getD 2 .erased)
    emit (.syscall none "sol_memcpy_" #[r0, r1, r2])
    return some (.ctorVal 0 #[.erased, .erased])
  | ``LeanSVM.sysMemset =>
    let r0 ← valToReg (vals.getD 0 .erased)
    let r1 ← valToReg (vals.getD 1 .erased)
    let r2 ← valToReg (vals.getD 2 .erased)
    emit (.syscall none "sol_memset_" #[r0, r1, r2])
    return some (.ctorVal 0 #[.erased, .erased])
  | ``LeanSVM.sysMemcmp =>
    let r0 ← valToReg (vals.getD 0 .erased)
    let r1 ← valToReg (vals.getD 1 .erased)
    let r2 ← valToReg (vals.getD 2 .erased)
    let r3 ← valToReg (vals.getD 3 .erased)
    emit (.syscall none "sol_memcmp_" #[r0, r1, r2, r3])
    return some (.ctorVal 0 #[.erased, .erased])
  | ``LeanSVM.sysSha256 =>
    let r0 ← valToReg (vals.getD 0 .erased)
    let r1 ← valToReg (vals.getD 1 .erased)
    let r2 ← valToReg (vals.getD 2 .erased)
    let res ← freshVReg
    emit (.syscall (some res) "sol_sha256" #[r0, r1, r2])
    return some (.ctorVal 0 #[.reg res, .erased])
  | ``LeanSVM.sysKeccak256 =>
    let r0 ← valToReg (vals.getD 0 .erased)
    let r1 ← valToReg (vals.getD 1 .erased)
    let r2 ← valToReg (vals.getD 2 .erased)
    let res ← freshVReg
    emit (.syscall (some res) "sol_keccak256" #[r0, r1, r2])
    return some (.ctorVal 0 #[.reg res, .erased])
  | ``LeanSVM.sysBlake3 =>
    let r0 ← valToReg (vals.getD 0 .erased)
    let r1 ← valToReg (vals.getD 1 .erased)
    let r2 ← valToReg (vals.getD 2 .erased)
    let res ← freshVReg
    emit (.syscall (some res) "sol_blake3" #[r0, r1, r2])
    return some (.ctorVal 0 #[.reg res, .erased])
  | ``LeanSVM.sysSecp256k1Recover =>
    let r0 ← valToReg (vals.getD 0 .erased)
    let r1 ← valToReg (vals.getD 1 .erased)
    let r2 ← valToReg (vals.getD 2 .erased)
    let r3 ← valToReg (vals.getD 3 .erased)
    let res ← freshVReg
    emit (.syscall (some res) "sol_secp256k1_recover" #[r0, r1, r2, r3])
    return some (.ctorVal 0 #[.reg res, .erased])
  | ``LeanSVM.sysGetClock =>
    let r0 ← valToReg (vals.getD 0 .erased)
    let res ← freshVReg
    emit (.syscall (some res) "sol_get_clock_sysvar" #[r0])
    return some (.ctorVal 0 #[.reg res, .erased])
  | ``LeanSVM.sysGetRent =>
    let r0 ← valToReg (vals.getD 0 .erased)
    let res ← freshVReg
    emit (.syscall (some res) "sol_get_rent_sysvar" #[r0])
    return some (.ctorVal 0 #[.reg res, .erased])
  | ``LeanSVM.sysSetReturnData =>
    let r0 ← valToReg (vals.getD 0 .erased)
    let r1 ← valToReg (vals.getD 1 .erased)
    emit (.syscall none "sol_set_return_data" #[r0, r1])
    return some (.ctorVal 0 #[.erased, .erased])
  | ``LeanSVM.sysGetReturnData =>
    let r0 ← valToReg (vals.getD 0 .erased)
    let r1 ← valToReg (vals.getD 1 .erased)
    let r2 ← valToReg (vals.getD 2 .erased)
    let res ← freshVReg
    emit (.syscall (some res) "sol_get_return_data" #[r0, r1, r2])
    return some (.ctorVal 0 #[.reg res, .erased])
  | ``LeanSVM.sysCreateProgramAddress =>
    let r0 ← valToReg (vals.getD 0 .erased)
    let r1 ← valToReg (vals.getD 1 .erased)
    let r2 ← valToReg (vals.getD 2 .erased)
    let r3 ← valToReg (vals.getD 3 .erased)
    let res ← freshVReg
    emit (.syscall (some res) "sol_create_program_address" #[r0, r1, r2, r3])
    return some (.ctorVal 0 #[.reg res, .erased])
  | ``LeanSVM.sysTryFindProgramAddress =>
    let r0 ← valToReg (vals.getD 0 .erased)
    let r1 ← valToReg (vals.getD 1 .erased)
    let r2 ← valToReg (vals.getD 2 .erased)
    let r3 ← valToReg (vals.getD 3 .erased)
    let r4 ← valToReg (vals.getD 4 .erased)
    let res ← freshVReg
    emit (.syscall (some res) "sol_try_find_program_address" #[r0, r1, r2, r3, r4])
    return some (.ctorVal 0 #[.reg res, .erased])
  | ``LeanSVM.sysInvokeSignedC =>
    let r0 ← valToReg (vals.getD 0 .erased)
    let r1 ← valToReg (vals.getD 1 .erased)
    let r2 ← valToReg (vals.getD 2 .erased)
    let r3 ← valToReg (vals.getD 3 .erased)
    let r4 ← valToReg (vals.getD 4 .erased)
    let res ← freshVReg
    emit (.syscall (some res) "sol_invoke_signed_c" #[r0, r1, r2, r3, r4])
    return some (.ctorVal 0 #[.reg res, .erased])

  -- === UInt64 Arithmetic & Bitwise ===
  | ``UInt64.add => some <$> lowerBinScalar .add64 none (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt64.sub => some <$> lowerBinScalar .sub64 none (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt64.mul => some <$> lowerBinScalar .mul64 none (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt64.div => some <$> lowerDivModScalar .div64 (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt64.mod => some <$> lowerDivModScalar .mod64 (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt64.land => some <$> lowerBinScalar .and64 none (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt64.lor  => some <$> lowerBinScalar .or64  none (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt64.xor  => some <$> lowerBinScalar .xor64 none (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt64.shiftLeft  => some <$> lowerBinScalar .lsh64 none (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt64.shiftRight => some <$> lowerBinScalar .rsh64 none (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt64.decEq | `UInt64.beq => some <$> lowerCmpScalar .eq  (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt64.decLt | `UInt64.blt => some <$> lowerCmpScalar .ult (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt64.decLe | `UInt64.ble => some <$> lowerCmpScalar .ule (vals.getD 0 .erased) (vals.getD 1 .erased)

  -- === UInt32 Arithmetic & Bitwise ===
  | ``UInt32.add => some <$> lowerBinScalar .add32 none (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt32.sub => some <$> lowerBinScalar .sub32 none (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt32.mul => some <$> lowerBinScalar .mul32 none (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt32.div => some <$> lowerDivModScalar .div32 (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt32.mod => some <$> lowerDivModScalar .mod32 (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt32.land => some <$> lowerBinScalar .and32 none (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt32.lor  => some <$> lowerBinScalar .or32  none (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt32.xor  => some <$> lowerBinScalar .xor32 none (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt32.shiftLeft  => some <$> lowerBinScalar .lsh32 none (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt32.shiftRight => some <$> lowerBinScalar .rsh32 none (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt32.decEq | `UInt32.beq => some <$> lowerCmpScalar .eq  (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt32.decLt | `UInt32.blt => some <$> lowerCmpScalar .ult (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt32.decLe | `UInt32.ble => some <$> lowerCmpScalar .ule (vals.getD 0 .erased) (vals.getD 1 .erased)

  -- === UInt16 Arithmetic & Bitwise ===
  | ``UInt16.add => some <$> lowerBinScalar .add64 (some 0xFFFF) (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt16.sub => some <$> lowerBinScalar .sub64 (some 0xFFFF) (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt16.mul => some <$> lowerBinScalar .mul64 (some 0xFFFF) (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt16.div => some <$> lowerDivModScalar .div64 (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt16.mod => some <$> lowerDivModScalar .mod64 (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt16.land => some <$> lowerBinScalar .and64 none (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt16.lor  => some <$> lowerBinScalar .or64  none (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt16.xor  => some <$> lowerBinScalar .xor64 none (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt16.shiftLeft  => some <$> lowerMaskedShift true  15 0xFFFF (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt16.shiftRight => some <$> lowerMaskedShift false 15 0xFFFF (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt16.decEq | `UInt16.beq => some <$> lowerCmpScalar .eq  (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt16.decLt | `UInt16.blt => some <$> lowerCmpScalar .ult (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt16.decLe | `UInt16.ble => some <$> lowerCmpScalar .ule (vals.getD 0 .erased) (vals.getD 1 .erased)

  -- === UInt8 Arithmetic & Bitwise ===
  | ``UInt8.add => some <$> lowerBinScalar .add64 (some 0xFF) (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt8.sub => some <$> lowerBinScalar .sub64 (some 0xFF) (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt8.mul => some <$> lowerBinScalar .mul64 (some 0xFF) (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt8.div => some <$> lowerDivModScalar .div64 (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt8.mod => some <$> lowerDivModScalar .mod64 (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt8.land => some <$> lowerBinScalar .and64 none (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt8.lor  => some <$> lowerBinScalar .or64  none (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt8.xor  => some <$> lowerBinScalar .xor64 none (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt8.shiftLeft  => some <$> lowerMaskedShift true  7 0xFF (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt8.shiftRight => some <$> lowerMaskedShift false 7 0xFF (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt8.decEq | `UInt8.beq => some <$> lowerCmpScalar .eq  (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt8.decLt | `UInt8.blt => some <$> lowerCmpScalar .ult (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``UInt8.decLe | `UInt8.ble => some <$> lowerCmpScalar .ule (vals.getD 0 .erased) (vals.getD 1 .erased)

  -- === Exact Lean `Nat` ops (overflow-checked `add`/`mul`, saturating `sub`, total `div`/`mod`) ===
  | ``Nat.add => some <$> lowerNatAdd (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``Nat.sub => some <$> lowerSaturatingSub (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``Nat.mul => some <$> lowerNatMul (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``Nat.div => some <$> lowerNatDivMod .div64 (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``Nat.mod => some <$> lowerNatDivMod .mod64 (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``Nat.beq | ``Nat.decEq => some <$> lowerCmpScalar .eq  (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``Nat.ble | ``Nat.decLe => some <$> lowerCmpScalar .ule (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``Nat.blt | ``Nat.decLt => some <$> lowerCmpScalar .ult (vals.getD 0 .erased) (vals.getD 1 .erased)

  -- === Integer Width Conversions (Zero-cost widening; mask for modular `ofNat`; clamp for `ofNatTruncate`!) ===
  | ``UInt8.toUInt16 | ``UInt8.toUInt32 | ``UInt8.toUInt64 | ``UInt8.toNat
  | ``UInt16.toUInt32 | ``UInt16.toUInt64 | ``UInt16.toNat
  | ``UInt32.toUInt64 | ``UInt32.toNat
  | ``UInt64.toNat | ``UInt64.toUSize | ``USize.toUInt64 =>
    return some (vals.getD 0 .erased)
  | ``UInt64.ofNat =>
    match vals.getD 0 .erased with
    | .natLit n => return some (.reg (← emitConst n.toUInt64))
    | v => return some v
  | ``UInt64.ofNatTruncate | ``UInt64.ofNatClamp =>
    match vals.getD 0 .erased with
    | .natLit n =>
      let clamped : UInt64 := if n >= 18446744073709551615 then 0xFFFFFFFFFFFFFFFF else n.toUInt64
      return some (.reg (← emitConst clamped))
    | v => return some (.reg (← valToReg v))
  | ``UInt32.ofNat | ``UInt64.toUInt32 =>
    match vals.getD 0 .erased with
    | .natLit n => return some (.reg (← emitConst n.toUInt32.toUInt64))
    | v =>
      let r ← valToReg v
      let m ← emitConst 0xFFFFFFFF
      let dst ← freshVReg; emit (.binOp .and64 dst r m)
      return some (.reg dst)
  | ``UInt32.ofNatTruncate | ``UInt32.ofNatClamp =>
    some <$> lowerClampScalar (vals.getD 0 .erased) 0xFFFFFFFF
  | ``UInt16.ofNat | ``UInt64.toUInt16 | ``UInt32.toUInt16 =>
    match vals.getD 0 .erased with
    | .natLit n => return some (.reg (← emitConst n.toUInt16.toUInt64))
    | v =>
      let r ← valToReg v
      let m ← emitConst 0xFFFF
      let dst ← freshVReg; emit (.binOp .and64 dst r m)
      return some (.reg dst)
  | ``UInt16.ofNatTruncate | ``UInt16.ofNatClamp =>
    some <$> lowerClampScalar (vals.getD 0 .erased) 0xFFFF
  | ``UInt8.ofNat | ``UInt64.toUInt8 | ``UInt32.toUInt8 | ``UInt16.toUInt8 =>
    match vals.getD 0 .erased with
    | .natLit n => return some (.reg (← emitConst n.toUInt8.toUInt64))
    | v =>
      let r ← valToReg v
      let m ← emitConst 0xFF
      let dst ← freshVReg; emit (.binOp .and64 dst r m)
      return some (.reg dst)
  | ``UInt8.ofNatTruncate | ``UInt8.ofNatClamp =>
    some <$> lowerClampScalar (vals.getD 0 .erased) 0xFF

  -- === Boolean & Decidable Operations ===
  | ``Bool.true  => return some (.reg (← emitConst 1))
  | ``Bool.false => return some (.reg (← emitConst 0))
  | ``Bool.not =>
    let r ← valToReg (vals.getD 0 .erased)
    let dst ← freshVReg
    emit (.binImm .xor64 dst r 1)
    return some (.reg dst)
  | ``Bool.and => some <$> lowerBinScalar .and64 none (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``Bool.or  => some <$> lowerBinScalar .or64  none (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``Bool.xor => some <$> lowerBinScalar .xor64 none (vals.getD 0 .erased) (vals.getD 1 .erased)
  | ``Bool.decEq | ``Bool.beq | ``instDecidableEqBool =>
    some <$> lowerCmpScalar .eq (nonErased.getD 0 .erased) (nonErased.getD 1 .erased)
  | ``Decidable.decide | ``instDecidableNot =>
    -- In mono LCNF, `Decidable` is represented as `Bool` (0 or 1)!
    if baseName == ``instDecidableNot then
      let r ← valToReg (nonErased.getD 0 .erased)
      let dst ← freshVReg
      emit (.binImm .xor64 dst r 1)
      return some (.reg dst)
    else
      return some (nonErased.getD 0 .erased)

  -- === Polymorphic BEq / bne helpers (incl. `bne._redArg`) ===
  | ``instBEqOfDecidableEq =>
    -- Propagate builtin scalar `DecidableEq` instances as `.fnRef` so `bne` can safely recognize them.
    let decArg := if isRedArg then vals.getD 0 .erased else vals.getD 1 .erased
    match decArg with
    | .fnRef nm => if isBuiltinScalarBEq nm then return some (.fnRef nm) else return none
    | _ => return none
  | ``bne =>
    -- ONLY lower `bne` directly to raw register `cmp .ne` when the `BEq` instance argument
    -- is provably a builtin scalar `BEq` instance! Custom `BEq` instances return `none` so
    -- `lowerCode` inlines `bne` and invokes the actual custom `BEq.beq` implementation.
    let instVal := if isRedArg then vals.getD 0 .erased else vals.getD 1 .erased
    let isBuiltin := match instVal with
      | .fnRef nm => isBuiltinScalarBEq nm
      | .structVal #[.fnRef nm] => isBuiltinScalarBEq nm
      | _ => false
    if !isBuiltin then return none
    let n := nonErased.size
    if n >= 2 then
      let lhs := nonErased[n - 2]!
      let rhs := nonErased[n - 1]!
      match lhs, rhs with
      | .reg _, .reg _ | .reg _, .natLit _ | .natLit _, .reg _ | .natLit _, .natLit _ =>
        some <$> lowerCmpScalar .ne lhs rhs
      | _, _ => return none
    else return none

  -- === Non-zero `SolanaM.fail` normalization (prevents `fail 0` from exiting with Solana SUCCESS!) ===
  | ``LeanSVM.SolanaM.fail =>
    let codeVal := nonErased.getD 0 .erased
    let r ← ensureNonZeroErrVal codeVal
    return some (.ctorVal 1 #[.reg r, .erased])

  -- === Zero-cost Unit / PUnit / SvmState constructors ===
  | ``Unit.unit | ``PUnit.unit => return some .erased
  | ``LeanSVM.SvmState.mk => return some .erased

  | _ => return none

/-- Lower a `LetValue.const` call if it is a recognized Lean primitive or LeanSVM hardware intrinsic.
    Handles Lean LCNF `._redArg` arity-reduced variants safely (only lowering when all runtime
    arguments remain intact, and failing loudly instead of falling through to closure errors if
    LCNF dropped a runtime parameter from a hardware intrinsic).
    Returns `some val` if handled, or `none` if it should be inlined as a user/library declaration. -/
def tryLowerPrimitive (declName : Name) (vals : Array Val) : LowerM (Option Val) := do
  -- Filter out leading erased/type args where Lean polymorphic functions pass type args
  let nonErased := vals.filter (fun v => match v with | .erased => false | _ => true)
  let (baseName, isRedArg) := stripRedArg declName

  if isRedArg then
    if let some expectedArity := hardwareIntrinsicRuntimeArity? baseName then
      if nonErased.size < expectedArity then
        throw s!"hardware intrinsic '{baseName}' was arity-reduced to '{declName}' by Lean LCNF with dropped runtime parameter(s) (expected {expectedArity}, got {nonErased.size}); ensure its pure Lean model uses all runtime parameters"

  tryLowerPrimitiveBody baseName isRedArg vals nonErased

private def isScalarType (ty : Expr) : Bool :=
  match (peelForallTy ty).consumeMData.getAppFn with
  | .const n _ =>
    n == ``UInt64 || n == ``UInt32 || n == ``UInt16 || n == ``UInt8 || n == ``Bool || n == ``Nat
  | _ => false

private def isSvmStepUnitType (ty : Expr) : Bool :=
  let ret := peelForallTy ty
  match ret.getAppFn, ret.getAppArgs with
  | .const n _, #[arg] =>
    n == ``LeanSVM.SvmStep && (isErasedType arg)
  | _, _ => false

private def isSvmStepScalarOrUnitType (ty : Expr) : Bool :=
  let ret := peelForallTy ty
  match ret.getAppFn, ret.getAppArgs with
  | .const n _, #[arg] =>
    n == ``LeanSVM.SvmStep && (isErasedType arg || isScalarType arg)
  | _, _ => false

private def isSvmStepScalarType (ty : Expr) : Bool :=
  let ret := peelForallTy ty
  match ret.getAppFn, ret.getAppArgs with
  | .const n _, #[arg] =>
    n == ``LeanSVM.SvmStep && isScalarType arg
  | _, _ => false

private def isSvmStepType (ty : Expr) : Bool :=
  match (peelForallTy ty).getAppFn with
  | .const n _ => n == ``LeanSVM.SvmStep
  | _ => false

/-- Conservatively check whether `c` can transitively produce `SvmStep.err`.
    Fail-safe by default: returns `true` on `SvmStep.err`, `SolanaM.fail`, `SolanaM.require`,
    `sysInvokeSignedC`, unknown/external `SvmStep` functions, dynamic closure calls, or fuel
    exhaustion. Recurses into all called LCNF declarations so wrappers like
    `checkDexVaultAndMint` (which only call `checkTokenProg` / `requireKeyEq`) are ALWAYS
    classified as fallible! -/
private partial def codeMayFail (env : Environment) (c : Code .pure)
    (visited : Std.HashSet Name := {}) (fuel : Nat := 32) : Bool :=
  if fuel == 0 then true
  else match c with
  | .let d k =>
    let declMayFail : Bool :=
      match d.value with
      | .const n _ _ _ =>
        let (baseName, _) := stripRedArg n
        if baseName == ``LeanSVM.SvmStep.err || baseName == ``LeanSVM.SolanaM.fail ||
           baseName == ``LeanSVM.SolanaM.require || baseName == ``LeanSVM.sysInvokeSignedC ||
           baseName == ``Nat.add || baseName == ``Nat.mul then
          true
        else if baseName == ``LeanSVM.SvmStep.ok || isCtor env baseName then
          false
        else if (hardwareIntrinsicRuntimeArity? baseName).isSome then
          false
        else if visited.contains n then
          false
        else
          match lookupDecl? env n with
          | some subDecl =>
            match subDecl.value with
            | .code subBody => codeMayFail env subBody (visited.insert n) (fuel - 1)
            | .extern _ => isSvmStepType subDecl.type
          | none =>
            match env.find? n with
            | some ci => isSvmStepType ci.type
            | none => true
      | .fvar _ args => !args.isEmpty
      | _ => false
    declMayFail || codeMayFail env k visited fuel
  | .jp d k => codeMayFail env d.value visited fuel || codeMayFail env k visited fuel
  | .fun d k _ => codeMayFail env d.value visited fuel || codeMayFail env k visited fuel
  | .cases cs => cs.alts.any fun a =>
    match a with
    | .alt _ _ body _ | .default body | .ctorAlt _ body _ => codeMayFail env body visited fuel
  | _ => false

private def shouldInlineSmallHelper (callCounts : Std.HashMap Name Nat) (n : Name) : Bool :=
  -- Small hot SDK helpers (`nextCursor`, `pubkeyEq`, `pubkeyCopy`) inline when used <= 4 times
  -- for maximum CU speed on tight programs, and outline when used > 4 times for tiny `.so` size!
  let isSmallHot :=
    n == `LeanSVM.AccountView.nextCursor ||
    n == `LeanSVM.pubkeyEq ||
    n == `LeanSVM.pubkeyCopy
  isSmallHot && callCounts.getD n 0 <= 4

private partial def countCodeCalls (env : Environment) (c : Code .pure)
    (counts : Std.HashMap Name Nat) (visited : Std.HashSet Name) (depth : Nat) :
    Std.HashMap Name Nat × Std.HashSet Name :=
  if depth == 0 then (counts, visited)
  else match c with
  | .let d k =>
    let (counts1, vis1) :=
      match d.value with
      | .const n _ _ _ =>
        let counts' := counts.insert n (counts.getD n 0 + 1)
        if !visited.contains n then
          let vis' := visited.insert n
          match lookupDecl? env n with
          | some decl =>
            match decl.value with
            | .code body => countCodeCalls env body counts' vis' (depth - 1)
            | .extern _ => (counts', vis')
          | none => (counts', vis')
        else (counts', visited)
      | _ => (counts, visited)
    countCodeCalls env k counts1 vis1 depth
  | .jp d k =>
    let (c1, v1) := countCodeCalls env d.value counts visited depth
    countCodeCalls env k c1 v1 depth
  | .fun d k _ =>
    let (c1, v1) := countCodeCalls env d.value counts visited depth
    countCodeCalls env k c1 v1 depth
  | .cases cs =>
    cs.alts.foldl (init := (counts, visited)) fun (accC, accV) a =>
      match a with
      | .alt _ _ body _ | .default body | .ctorAlt _ body _ =>
        countCodeCalls env body accC accV depth
  | _ => (counts, visited)

private partial def codeSize (c : Code .pure) : Nat :=
  match c with
  | .let _ k => 1 + codeSize k
  | .jp d k => 1 + codeSize d.value + codeSize k
  | .fun d k _ => 1 + codeSize d.value + codeSize k
  | .cases cs =>
    cs.alts.foldl (init := 1) fun acc a =>
      acc + match a with
        | .alt _ _ body _ | .default body | .ctorAlt _ body _ => codeSize body
  | _ => 1

private partial def containsSyscall (c : Code .pure) : Bool :=
  match c with
  | .let d k =>
    let hit := match d.value with
      | .const n _ _ _ =>
        let (baseName, _) := stripRedArg n
        baseName == ``LeanSVM.sysGetClock || baseName == ``LeanSVM.sysSha256 ||
        baseName == ``LeanSVM.sysKeccak256 || baseName == ``LeanSVM.sysBlake3 ||
        baseName == ``LeanSVM.sysSecp256k1Recover || baseName == ``LeanSVM.sysInvokeSignedC ||
        baseName == ``LeanSVM.sysCreateProgramAddress || baseName == ``LeanSVM.sysTryFindProgramAddress ||
        baseName == ``LeanSVM.sysGetReturnData
      | _ => false
    hit || containsSyscall k
  | .jp d k => containsSyscall d.value || containsSyscall k
  | .fun d k _ => containsSyscall d.value || containsSyscall k
  | .cases cs => cs.alts.any fun a =>
    match a with
    | .alt _ _ body _ | .default body | .ctorAlt _ body _ => containsSyscall body
  | _ => false

/-- Primitives whose return value is a syscall status, a boolean, or an error code (NEVER a
    derived `stackAlloc` pointer). Loads, stores, `sysMemcpy`, and `sysSetReturnData` move
    memory contents and are modeled separately by `codeMayEscapeStackAlloc`. -/
private def isNonPointerPropagatingPrim (baseName : Name) : Bool :=
  baseName == ``LeanSVM.rawLoadU8 || baseName == ``LeanSVM.rawLoadU16 ||
  baseName == ``LeanSVM.rawLoadU32 || baseName == ``LeanSVM.rawLoadU64 ||
  baseName == ``LeanSVM.rawStoreU8 || baseName == ``LeanSVM.rawStoreU16 ||
  baseName == ``LeanSVM.rawStoreU32 || baseName == ``LeanSVM.rawStoreU64 ||
  baseName == ``LeanSVM.sysLog || baseName == ``LeanSVM.sysLog64 ||
  baseName == ``LeanSVM.sysLogComputeUnits ||
  baseName == ``LeanSVM.sysMemset || baseName == ``LeanSVM.sysMemcmp ||
  baseName == ``LeanSVM.sysSha256 || baseName == ``LeanSVM.sysKeccak256 ||
  baseName == ``LeanSVM.sysBlake3 || baseName == ``LeanSVM.sysSecp256k1Recover ||
  baseName == ``LeanSVM.sysGetClock ||
  baseName == ``LeanSVM.sysGetRent || baseName == ``LeanSVM.sysSetReturnData ||
  baseName == ``LeanSVM.sysGetReturnData || baseName == ``LeanSVM.sysCreateProgramAddress ||
  baseName == ``LeanSVM.sysTryFindProgramAddress ||
  baseName == ``LeanSVM.sysInvokeSignedC ||
  baseName == ``UInt64.decEq || baseName == `UInt64.beq ||
  baseName == ``UInt64.decLt || baseName == `UInt64.blt ||
  baseName == ``UInt64.decLe || baseName == `UInt64.ble ||
  baseName == ``UInt32.decEq || baseName == `UInt32.beq ||
  baseName == ``UInt32.decLt || baseName == `UInt32.blt ||
  baseName == ``UInt32.decLe || baseName == `UInt32.ble ||
  baseName == ``UInt16.decEq || baseName == `UInt16.beq ||
  baseName == ``UInt16.decLt || baseName == `UInt16.blt ||
  baseName == ``UInt16.decLe || baseName == `UInt16.ble ||
  baseName == ``UInt8.decEq || baseName == `UInt8.beq ||
  baseName == ``UInt8.decLt || baseName == `UInt8.blt ||
  baseName == ``UInt8.decLe || baseName == `UInt8.ble ||
  baseName == ``Nat.beq || baseName == ``Nat.decEq ||
  baseName == ``Nat.ble || baseName == ``Nat.decLe ||
  baseName == ``Nat.blt || baseName == ``Nat.decLt ||
  baseName == ``Bool.decEq || baseName == ``Bool.beq ||
  baseName == ``Bool.not || baseName == ``Bool.and ||
  baseName == ``Bool.or || baseName == ``Bool.xor ||
  baseName == ``LeanSVM.SolanaM.fail || baseName == ``LeanSVM.SvmStep.err

/-- Pure scalar primitive families lowered by `tryLowerPrimitive` (no memory effects). -/
private def isPureScalarPrimName (n : Name) : Bool :=
  match n.getRoot with
  | `UInt64 | `UInt32 | `UInt16 | `UInt8 | `USize | `Nat | `Bool | `Decidable => true
  | _ => false

/-- Accumulated state of `lcnfStackEsc`, an allocation-granular points-to walk. Allocation ids
    are the `FVarId`s of the `stackAlloc` bindings of the analyzed helper's frame. -/
private structure LcnfEsc where
  /-- Frame allocations each variable may point into (absent = not frame-derived). -/
  pts      : Std.HashMap FVarId (Std.HashSet FVarId) := {}
  /-- Frame allocations whose pointers may be stored inside each allocation. -/
  mem      : Std.HashMap FVarId (Std.HashSet FVarId) := {}
  /-- Frame allocations the analyzed code may return pointers into. -/
  retPts   : Std.HashSet FVarId := {}
  /-- A frame pointer may be stored/copied into memory outside the frame. -/
  esc      : Bool := false
  /-- `false` while walking a `@[noinline]` callee: its `stackAlloc`s live in ITS OWN sBPF frame
      (guarded by its own escape gate), not in the frame of the helper being analyzed. -/
  ownFrame : Bool := true
  /-- Allocations of `@[noinline]` callees' own frames (not this frame: never "returned"). -/
  foreign  : Std.HashSet FVarId := {}

namespace LcnfEsc

private def ptsOfArg (st : LcnfEsc) (a : Arg .pure) : Std.HashSet FVarId :=
  match a with
  | .fvar f => st.pts.getD f {}
  | _ => {}

private def union (a b : Std.HashSet FVarId) : Std.HashSet FVarId := b.fold (·.insert ·) a

private def mark (st : LcnfEsc) (x : FVarId) (s : Std.HashSet FVarId) : LcnfEsc :=
  if s.isEmpty then st else { st with pts := st.pts.insert x (union (st.pts.getD x {}) s) }

/-- Like `mark`, but a binding whose type cannot carry a pointer (`SvmStep Unit`, `Unit`, `Bool`,
    the `SvmState` ghost token, proofs) never carries a points-to set. -/
private def markTyped (st : LcnfEsc) (d : LetDecl .pure) (s : Std.HashSet FVarId) : LcnfEsc :=
  let ty := d.type.consumeMData
  let ptrFree :=
    isErasedType ty || ty.isConstOf ``Bool ||
    (ty.isAppOfArity ``LeanSVM.SvmStep 1 && isErasedType ty.appArg!)
  if ptrFree then st else st.mark d.fvarId s

/-- Pointers stored anywhere inside the allocations `s`. -/
private def content (st : LcnfEsc) (s : Std.HashSet FVarId) : Std.HashSet FVarId :=
  s.fold (fun acc a => union acc (st.mem.getD a {})) {}

/-- Store frame pointers `v` through a pointer into allocations `base` (empty = non-frame memory). -/
private def store (st : LcnfEsc) (base v : Std.HashSet FVarId) : LcnfEsc :=
  if v.isEmpty then st
  else if base.isEmpty then { st with esc := true }
  else { st with mem := base.fold (fun m a => m.insert a (union (m.getD a {}) v)) st.mem }

private def size (st : LcnfEsc) : Nat := st.mem.fold (fun acc _ s => acc + s.size) 0

end LcnfEsc

/-- Allocation-granular LCNF stack-escape pre-filter (front-end of the authoritative IR gate
    `stackEscapeAnalysis`). Each `stackAlloc` binding is an allocation; values carry the set of
    frame allocations they may point into (through arithmetic, constructors, projections,
    join-point parameters, non-erased cases fields, and helper calls), and memory records which
    allocations' pointers are stored in which allocation. Returning a frame pointer, or storing
    one (`rawStore*`), copying frame memory holding one (`sysMemcpy`), or publishing it
    (`sysSetReturnData`) into memory outside the frame (caller out-pointers, account data, return
    data, unknown pointers) is a DIRECT escape. Fail-safe: fuel exhaustion and recursion with
    frame pointers count as escapes. Context-free sub-calls are memoized. -/
private partial def lcnfStackEsc (env : Environment) (c : Code .pure) (st : LcnfEsc)
    (jps : Std.HashMap FVarId (Array FVarId)) (visited : Std.HashSet Name) (fuel : Nat) :
    StateM (Std.HashMap Name LcnfEsc) LcnfEsc := do
  if fuel == 0 then return { st with esc := true, retPts := st.retPts.insert ⟨`lcnfFuel⟩ }
  match c with
  | .return fid => return { st with retPts := LcnfEsc.union st.retPts (st.pts.getD fid {}) }
  | .unreach _ => return st
  | .jmp fid args =>
    match jps.get? fid with
    | some ps =>
      return (List.range (min ps.size args.size)).foldl (fun acc i =>
        acc.mark ps[i]! (acc.ptsOfArg args[i]!)) st
    | none =>
      return { st with retPts := args.foldl (fun acc a => LcnfEsc.union acc (st.ptsOfArg a)) st.retPts }
  | .jp d k =>
    let jps' := jps.insert d.fvarId (d.params.map (·.fvarId))
    let st1 ← lcnfStackEsc env k st jps' visited fuel
    lcnfStackEsc env d.value st1 jps visited fuel
  | .fun d k _ =>
    let st1 ← lcnfStackEsc env d.value st jps visited fuel
    lcnfStackEsc env k st1 jps visited fuel
  | .cases cs =>
    let discrPts := st.pts.getD cs.discr {}
    let mut acc := st
    for a in cs.alts do
      match a with
      | .alt _ params body _ =>
        -- Erased fields (the `SvmState` ghost token, `Unit`, proofs) carry no runtime value.
        let acc' := params.foldl (fun s p => if isErasedType p.type then s else s.mark p.fvarId discrPts) acc
        acc ← lcnfStackEsc env body acc' jps visited fuel
      | .default body | .ctorAlt _ body _ => acc ← lcnfStackEsc env body acc jps visited fuel
    return acc
  | .let d k =>
    let st' : LcnfEsc ← match d.value with
      | .const n _ args _ =>
        let (baseName, _) := stripRedArg n
        let rt := args.filter fun a => match a with | .fvar _ => true | _ => false
        let rPts (i : Nat) : Std.HashSet FVarId := st.ptsOfArg (rt.getD i .erased)
        let allPts := args.foldl (fun acc a => LcnfEsc.union acc (st.ptsOfArg a)) {}
        if baseName == ``LeanSVM.rawStackAlloc || baseName == ``LeanSVM.stackAlloc then
          -- A `@[noinline]` callee's scratch allocations are tracked too (storing this frame's
          -- pointers there is harmless while the callee runs), but marked `foreign`.
          let st := st.mark d.fvarId (({} : Std.HashSet FVarId).insert d.fvarId)
          pure (if st.ownFrame then st else { st with foreign := st.foreign.insert d.fvarId })
        else if baseName == ``LeanSVM.rawLoadU8 || baseName == ``LeanSVM.rawLoadU16 ||
            baseName == ``LeanSVM.rawLoadU32 || baseName == ``LeanSVM.rawLoadU64 then
          -- Loads are NOT tainted here: laundering a frame pointer through frame memory and back
          -- (store + load) is left to the word-precise IR gate, which then falls back to inlining
          -- (allocation granularity would conflate e.g. PDA-seed pointers and account views
          -- that share one CPI scratch allocation).
          pure st
        else if baseName == ``LeanSVM.rawStoreU8 || baseName == ``LeanSVM.rawStoreU16 ||
            baseName == ``LeanSVM.rawStoreU32 || baseName == ``LeanSVM.rawStoreU64 then
          pure (st.store (rPts 0) (rPts 1))
        else if baseName == ``LeanSVM.sysMemcpy then
          -- `sysMemcpy dst src len` copies the frame pointers stored in `src`'s allocations.
          pure (st.store (rPts 0) (st.content (rPts 1)))
        else if baseName == ``LeanSVM.sysSetReturnData then
          pure (st.store {} (st.content (rPts 0)))
        else if isNonPointerPropagatingPrim baseName then
          pure st
        else if (hardwareIntrinsicRuntimeArity? baseName).isSome then
          -- Unmodeled hardware intrinsic receiving a frame pointer: fail safe.
          pure (if allPts.isEmpty then st else { st with esc := true })
        else if isCtor env baseName || isPureScalarPrimName baseName then
          -- Constructors and scalar arithmetic (pointer arithmetic!) only derive values.
          pure (st.markTyped d allPts)
        else if visited.contains n then
          -- Recursion (a tail-recursive loop in IR): returned values bottom out in base cases,
          -- and the body's own escapes are found by the enclosing walk of the same body.
          pure st
        else
          match lookupDecl? env n with
          | some sub =>
            match sub.value with
            | .code body =>
              let ownFrame := st.ownFrame &&
                !(Lean.Compiler.hasNoInlineAttribute env n || Lean.Compiler.hasNoInlineAttribute env baseName)
              if allPts.isEmpty && !ownFrame then
                -- A `@[noinline]` callee without frame pointers cannot touch this frame at all.
                pure st
              else if allPts.isEmpty then
                -- Context-free: its effects only concern its own allocations; memoize.
                let r ← match (← get).get? n with
                  | some r => pure r
                  | none =>
                    -- Iterate the callee's own allocation contents to a fixed point.
                    let mut r ← lcnfStackEsc env body { ownFrame } {} (visited.insert n) (fuel - 1)
                    for _ in [0:4] do
                      let r' ← lcnfStackEsc env body { ownFrame, mem := r.mem } {} (visited.insert n) (fuel - 1)
                      let stable := r'.size == r.size
                      r := r'
                      if stable then break
                    modify fun memo => memo.insert n r
                    pure r
                let mem' := r.mem.fold (fun m a s => m.insert a (LcnfEsc.union (m.getD a {}) s)) st.mem
                let st' : LcnfEsc :=
                  { st with mem := mem', esc := st.esc || r.esc, foreign := LcnfEsc.union st.foreign r.foreign }
                pure (st'.markTyped d r.retPts)
              else
                let subPts := (List.range sub.params.size).foldl (fun acc i =>
                  let ps := st.ptsOfArg (args.getD i .erased)
                  if ps.isEmpty then acc else acc.insert sub.params[i]!.fvarId ps) {}
                let r ← lcnfStackEsc env body { pts := subPts, mem := st.mem, ownFrame, foreign := st.foreign } {}
                  (visited.insert n) (fuel - 1)
                pure ({ st with mem := r.mem, esc := st.esc || r.esc, foreign := r.foreign }.markTyped d r.retPts)
            -- Extern Lean primitives cannot write program memory (hardware intrinsics are
            -- handled above; other externs are rejected by `lowerCode`): only the result derives.
            | .extern _ => pure (st.markTyped d allPts)
          | none => pure (st.markTyped d allPts)
      | .proj _ _ structFid _ => pure (st.markTyped d (st.pts.getD structFid {}))
      | .fvar fid args =>
        pure (st.markTyped d (args.foldl (fun acc a => LcnfEsc.union acc (st.ptsOfArg a)) (st.pts.getD fid {})))
      | .lit _ | .erased => pure st
    lcnfStackEsc env k st' jps visited fuel

/-- Check whether a helper body DIRECTLY lets a `stackAlloc`-derived pointer into its own frame
    escape: by returning it, or by storing/copying it into memory outside the frame (caller
    out-pointers, account data, return data, unknown pointers) — for `SolanaM Unit` helpers
    exactly as for value-returning ones. Used by `shouldAutoOutline` so such helpers are inlined
    into the caller's frame without a wasted outlining attempt. The IR-level `stackEscapeAnalysis`
    gate remains authoritative (it also catches laundering through frame memory and phi merges,
    and auto-outline candidates it rejects are inlined). Frame memory contents are iterated to a
    fixed point. -/
private def codeMayEscapeStackAlloc (env : Environment) (c : Code .pure) : Bool := Id.run do
  let mut memo : Std.HashMap Name LcnfEsc := {}
  let mut mem : Std.HashMap FVarId (Std.HashSet FVarId) := {}
  for _ in [0:6] do
    let (r, memo') := (lcnfStackEsc env c { mem } {} {} 16).run memo
    memo := memo'
    if r.esc || r.retPts.toList.any (!r.foreign.contains ·) then return true
    if r.size == ({ mem } : LcnfEsc).size then return false
    mem := r.mem
  return true

/-! ### IR-level outlined-helper stack-escape gate (`#19`, hardened for lean-svm#48)

`stackEscapeAnalysis` is a flow-insensitive, monotone provenance analysis over a lowered helper
`Func`, iterated to a fixed point across statements, block-parameter (phi) edges, and memory.
Every `VReg` carries a set of `EscSrc` sources: allocations of the helper's OWN frame, value
parameters, exact one-hop parameter slots, or anything reachable through a parameter. Frame
memory is modeled physically (allocations are contiguous, so a pointer derived from one may reach
its neighbours): per exact `r10`-relative 8-byte word, plus one frame-wide set for accesses at
unknown offsets; parameter memory per parameter, plus unattributable memory.
`sol_memcpy_`/`sol_memset_` copy/store contents, `sol_set_return_data` /
`sol_get_return_data` go through unattributable memory, and calls to outlined helpers apply their
`EscSummary` (worst case while still in progress, e.g. mutual recursion). The helper is rejected
iff one of its own frame pointers may reach its result or any memory outside its frame. -/

/-- Signed view of a 64-bit constant (pointer offsets are small signed integers). -/
private def u64ToSigned (c : UInt64) : Int :=
  if c.toNat < 9223372036854775808 then c.toNat else (c.toNat : Int) - 18446744073709551616

/-- Outgoing `(target, edgeArgs)` pairs of a terminator. -/
private def termEdges : Term → List (BlockId × Array VReg)
  | .jmp t a => [(t, a)]
  | .br _ t ta e ea | .brCmp _ _ _ t ta e ea | .brCmpImm _ _ _ t ta e ea => [(t, ta), (e, ea)]
  | .ret _ | .unreach => []

/-- Statically known pointer offsets: `soff` = exact `r10`-relative frame offset, `poff` = exact
    `(k, off)` relative to value parameter `k`, `cst` = constants. Only single-definition `VReg`s
    are tracked; block parameters are known only when every incoming edge agrees. -/
private def escOffsets (f : Func) (valRegs : Array VReg) :
    Std.HashMap VReg Int × Std.HashMap VReg (Nat × Int) × Std.HashMap VReg UInt64 := Id.run do
  let mut defs : Std.HashMap VReg Nat := {}
  for p in f.params do defs := defs.insert p (defs.getD p 0 + 1)
  for blk in f.blocks do
    for p in blk.params do defs := defs.insert p (defs.getD p 0 + 1)
    for s in blk.stmts do
      if let some d := s.defReg? then defs := defs.insert d (defs.getD d 0 + 1)
  let single (v : VReg) : Bool := defs.getD v 0 ≤ 1
  let mut cst : Std.HashMap VReg UInt64 := {}
  let mut soff : Std.HashMap VReg Int := {}
  let mut poff : Std.HashMap VReg (Nat × Int) := {}
  for k in [0:valRegs.size] do
    if single valRegs[k]! then poff := poff.insert valRegs[k]! (k, 0)
  -- Incoming edge arguments per block.
  let mut edges : Std.HashMap BlockId (Array (Array VReg)) := {}
  for blk in f.blocks do
    for (tgt, args) in termEdges blk.term do
      edges := edges.insert tgt ((edges.getD tgt #[]).push args)
  for _ in [0:8] do
    for blk in f.blocks do
      if !blk.params.isEmpty then
        let es := edges.getD blk.id #[]
        for i in [0:blk.params.size] do
          let pv := blk.params[i]!
          if single pv && !es.isEmpty then
            let srcs := es.map fun a => a.getD i pv
            match srcs.map (soff.get? ·) |>.toList.reduceOption with
            | o :: os => if os.length + 1 == es.size && os.all (· == o) then soff := soff.insert pv o
            | [] => pure ()
            match srcs.map (poff.get? ·) |>.toList.reduceOption with
            | o :: os => if os.length + 1 == es.size && os.all (· == o) then poff := poff.insert pv o
            | [] => pure ()
      for s in blk.stmts do
        match s.defReg? with
        | some d =>
          if single d then
            match s with
            | .constImm _ c => cst := cst.insert d c
            | .stackAddr _ off => soff := soff.insert d off.toInt
            | .mov _ src =>
              if let some o := soff.get? src then soff := soff.insert d o
              if let some o := poff.get? src then poff := poff.insert d o
              if let some c := cst.get? src then cst := cst.insert d c
            | .binImm op _ l imm =>
              let delta? : Option Int :=
                if op == .add64 then some imm.toInt else if op == .sub64 then some (-imm.toInt) else none
              if let some dl := delta? then
                if let some o := soff.get? l then soff := soff.insert d (o + dl)
                if let some (k, o) := poff.get? l then poff := poff.insert d (k, o + dl)
            | .binOp op _ a b =>
              if op == .add64 then
                match soff.get? a, cst.get? b, cst.get? a, soff.get? b with
                | some o, some c, _, _ | _, _, some c, some o => soff := soff.insert d (o + u64ToSigned c)
                | _, _, _, _ => pure ()
                match poff.get? a, cst.get? b, cst.get? a, poff.get? b with
                | some (k, o), some c, _, _ | _, _, some c, some (k, o) =>
                  poff := poff.insert d (k, o + u64ToSigned c)
                | _, _, _, _ => pure ()
              else if op == .sub64 then
                if let (some o, some c) := (soff.get? a, cst.get? b) then
                  soff := soff.insert d (o - u64ToSigned c)
                if let (some (k, o), some c) := (poff.get? a, cst.get? b) then
                  poff := poff.insert d (k, o - u64ToSigned c)
            | _ => pure ()
        | none => pure ()
  return (soff, poff, cst)

private def memSizeBytes' : SBPF.MemSize → Nat
  | .b1 => 1 | .b2 => 2 | .b4 => 4 | .b8 => 8

/-- Base of a statically bounded pointer (`escPtrFacts`): a `stackAlloc` buffer (or compiler
    slot) of the analyzed frame, identified by the `VReg` its `stackAddr` defines, or flat value
    parameter `k`. -/
private inductive PtrBase where
  | alloc (v : VReg)
  | param (k : Nat)
  deriving BEq, Repr

/-- Abstract value of `escPtrFacts`: an unsigned scalar in `[lo, hi]`, or `base + o` for a byte
    offset `o ∈ [lo, hi]` (kept within `±2^32`, so pointer arithmetic never wraps). -/
private inductive IvFact where
  | scalar (lo hi : Nat)
  | ptr (b : PtrBase) (lo hi : Int)
  deriving BEq, Repr

namespace IvFact

private def u64Max : Nat := 0xFFFFFFFFFFFFFFFF
private def offCap : Nat := 0x100000000

/-- Least common shape of two facts (`none` = unknown). -/
private def join : IvFact → IvFact → Option IvFact
  | .scalar a b, .scalar c d => some (.scalar (min a c) (max b d))
  | .ptr p a b, .ptr q c d => if p == q then some (.ptr p (min a c) (max b d)) else none
  | _, _ => none

private def mkPtr (b : PtrBase) (lo hi : Int) : Option IvFact :=
  if -(offCap : Int) ≤ lo && hi ≤ (offCap : Int) then some (.ptr b lo hi) else none

private def mkScalar (lo hi : Nat) : Option IvFact :=
  if hi ≤ u64Max then some (.scalar lo hi) else none

/-- Unsigned range of a scalar fact (pointers and unknowns are arbitrary words). -/
private def range : Option IvFact → Nat × Nat
  | some (.scalar lo hi) => (lo, hi)
  | _ => (0, u64Max)

/-- Sound unsigned interval transfer of `op` (sBPF v3: `add32`/`sub32`/`mul32` sign-extend, every
    other 32-bit op zero-extends; division/modulo by zero trap). -/
private def scalarOp (op : BinOp) (a b : Nat × Nat) : Option IvFact :=
  let (alo, ahi) := a
  let (blo, bhi) := b
  match op with
  | .add64 => mkScalar (alo + blo) (ahi + bhi)
  | .sub64 => if bhi ≤ alo then mkScalar (alo - bhi) (ahi - blo) else none
  | .mul64 => mkScalar (alo * blo) (ahi * bhi)
  | .div64 => if blo > 0 then mkScalar (alo / bhi) (ahi / blo) else mkScalar 0 ahi
  | .mod64 => mkScalar 0 (min ahi (bhi - 1))
  | .and64 => mkScalar 0 (min ahi bhi)
  | .or64 | .xor64 => mkScalar 0 (2 ^ (Nat.log2 (max ahi bhi) + 1) - 1)
  | .lsh64 => if bhi < 64 then mkScalar (alo * 2 ^ blo) (ahi * 2 ^ bhi) else none
  | .rsh64 => if bhi < 64 then mkScalar (alo >>> bhi) (ahi >>> blo) else mkScalar 0 ahi
  | .arsh64 | .add32 | .sub32 | .mul32 => none
  | .and32 => mkScalar 0 (min (min ahi bhi) 0xFFFFFFFF)
  | .div32 | .mod32 | .or32 | .xor32 | .lsh32 | .rsh32 => mkScalar 0 0xFFFFFFFF

/-- Transfer of `binOp op` (pointer ± bounded scalar keeps its base). -/
private def binOp (op : BinOp) (fa fb : Option IvFact) : Option IvFact :=
  match op, fa, fb with
  | .add64, some (.ptr p lo hi), some (.scalar slo shi)
  | .add64, some (.scalar slo shi), some (.ptr p lo hi) =>
    if shi ≤ offCap then mkPtr p (lo + slo) (hi + shi) else none
  | .sub64, some (.ptr p lo hi), some (.scalar slo shi) =>
    if shi ≤ offCap then mkPtr p (lo - shi) (hi - slo) else none
  | .add64, some (.ptr ..), _ | .add64, _, some (.ptr ..) | .sub64, some (.ptr ..), _ => none
  | _, _, _ => scalarOp op (range fa) (range fb)

/-- Transfer of `binImm op` (the immediate is sign-extended for 64-bit ops, zero-extended for
    32-bit ones, exactly as `evalBinImm`). -/
private def binImm (op : BinOp) (fa : Option IvFact) (imm : Int32) : Option IvFact :=
  let i : Int := imm.toInt
  match op, fa with
  | .add64, some (.ptr p lo hi) => mkPtr p (lo + i) (hi + i)
  | .sub64, some (.ptr p lo hi) => mkPtr p (lo - i) (hi - i)
  | .add64, some (.scalar lo hi) =>
    if i ≥ 0 then mkScalar (lo + i.toNat) (hi + i.toNat)
    else if (-i).toNat ≤ lo then mkScalar (lo - (-i).toNat) (hi - (-i).toNat) else none
  | .sub64, some (.scalar lo hi) =>
    if i < 0 then mkScalar (lo + (-i).toNat) (hi + (-i).toNat)
    else if i.toNat ≤ lo then mkScalar (lo - i.toNat) (hi - i.toNat) else none
  | _, some (.ptr ..) => none
  | _, _ =>
    let b : Nat := if op.is32 then imm.toUInt32.toNat else (Int64.ofInt i).toUInt64.toNat
    scalarOp op (range fa) (b, b)

end IvFact

namespace IvFact

private def s64Max : Nat := 0x7FFFFFFFFFFFFFFF

private def negCmp : CmpOp → CmpOp
  | .eq => .ne | .ne => .eq | .ult => .uge | .ule => .ugt | .ugt => .ule | .uge => .ult
  | .slt => .sge | .sle => .sgt | .sgt => .sle | .sge => .slt

private def flipCmp : CmpOp → CmpOp
  | .ult => .ugt | .ule => .uge | .ugt => .ult | .uge => .ule
  | .slt => .sgt | .sle => .sge | .sgt => .slt | .sge => .sle | op => op

/-- Refine fact `cur` of `v` knowing `v op b` holds for some `b ∈ [blo, bhi]` (unsigned; signed
    only when both sides are non-negative). A pointer fact is only replaced by a small (`≤ 2^32`)
    scalar range; an infeasible or non-narrowing condition keeps `cur`. -/
private def refine (op : CmpOp) (cur : Option IvFact) (b : Nat × Nat) : Option IvFact :=
  let (lo, hi) := range cur
  let (blo, bhi) := b
  let uop : Option CmpOp := match op with
    | .slt | .sle | .sgt | .sge =>
      if hi ≤ s64Max && bhi ≤ s64Max then
        some (match op with | .slt => .ult | .sle => .ule | .sgt => .ugt | _ => .uge)
      else none
    | op => some op
  let r : Option (Nat × Nat) := uop.bind fun
    | .eq => some (max lo blo, min hi bhi)
    | .ne =>
      if blo != bhi then none
      else if lo == blo then some (lo + 1, hi) else if hi == blo then some (lo, hi - 1) else none
    | .ult => if bhi == 0 then none else some (lo, min hi (bhi - 1))
    | .ule => some (lo, min hi bhi)
    | .ugt => some (max lo (blo + 1), hi)
    | .uge => some (max lo blo, hi)
    | _ => none
  match r, cur with
  | some (l, h), some (.ptr ..) => if l ≤ h && h ≤ offCap then some (.scalar l h) else cur
  | some (l, h), _ => if l ≤ h && (l, h) != (lo, hi) then some (.scalar l h) else cur
  | none, _ => cur

end IvFact

/-- Interval facts for the frame-access check (`EscAbs.access`, Grok R52 `Cx65`): which `VReg`s
    are a `stackAlloc` buffer (`allocExt`: `stackAddr` result ↦ byte size) or value parameter `k`
    plus a bounded byte offset, and bounded unsigned scalars. A forward fixpoint over single-
    definition `VReg`s (block parameters join their incoming edges), refined along CFG edges by
    branch conditions (`brCmp`/`brCmpImm`, `br` on a `cmp`; a block's refinements are the hull
    over its incoming edges), so guarded indices (`i < 16`, `require (n ≤ 16)`) stay bounded.
    Results of outlined calls use their summary's `retPtr`. Block parameters that keep growing are
    widened to unknown, and a non-converging function gets no facts at all (fail closed). -/
private def escPtrFacts (f : Func) (valRegs : Array VReg) (allocExt : Std.HashMap VReg Nat)
    (summaries : Std.HashMap String EscSummary) (retLoadCall : Std.HashMap VReg VReg) :
    Std.HashMap VReg IvFact := Id.run do
  let mut defs : Std.HashMap VReg Nat := {}
  for p in f.params do defs := defs.insert p (defs.getD p 0 + 1)
  for blk in f.blocks do
    for p in blk.params do defs := defs.insert p (defs.getD p 0 + 1)
    for s in blk.stmts do
      if let some d := s.defReg? then defs := defs.insert d (defs.getD d 0 + 1)
  let single (v : VReg) : Bool := defs.getD v 0 ≤ 1
  -- Incoming `(pred, args)` per block; calls with a result register; single-definition `cmp`s.
  let mut inEdges : Std.HashMap BlockId (Array (BlockId × Array VReg)) := {}
  let mut callOf : Std.HashMap VReg (String × Array VReg) := {}
  let mut cmpOf : Std.HashMap VReg (CmpOp × VReg × VReg) := {}
  for blk in f.blocks do
    for (tgt, args) in termEdges blk.term do
      inEdges := inEdges.insert tgt ((inEdges.getD tgt #[]).push (blk.id, args))
    for s in blk.stmts do
      match s with
      | .call (some r) lbl args => callOf := callOf.insert r (lbl, args)
      | .cmp op d a b => if single d then cmpOf := cmpOf.insert d (op, a, b)
      | _ => pure ()
  -- `get? v = none`: no fact yet (bottom); `some none`: unknown; `some (some x)`: fact `x`.
  let mut facts : Std.HashMap VReg (Option IvFact) := {}
  let mut grows : Std.HashMap VReg Nat := {}
  let mut seeds : Std.HashSet VReg := {}
  for k in [0:valRegs.size] do
    let v := valRegs[k]!
    seeds := seeds.insert v
    facts := facts.insert v (if single v then some (.ptr (.param k) 0 0) else none)
  -- Refined facts holding on each CFG edge `(pred, target)` (only the narrowed `VReg`s).
  let mut edgeRef : Std.HashMap (BlockId × BlockId) (Std.HashMap VReg IvFact) := {}
  let entryId? := f.blocks[0]?.map (·.id)
  let maxPass := 16 + 2 * f.blocks.size
  let mut pass := 0
  let mut changed := true
  while changed && pass < maxPass do
    changed := false
    pass := pass + 1
    for blk in f.blocks do
      -- Refinements at block entry: the hull over every incoming edge computed so far (an edge
      -- not computed yet is bottom; facts only ever grow, so later edges can only widen).
      let ins := if entryId? == some blk.id then #[] else inEdges.getD blk.id #[]
      let refs := ins.filterMap fun (p, _) => edgeRef.get? (p, blk.id)
      -- Not reached yet (no incoming edge computed): bottom, skipped until it is.
      if !ins.isEmpty && refs.isEmpty then continue
      let env : Std.HashMap VReg IvFact :=
        if refs.isEmpty then {}
        else refs[0]!.fold (init := {}) fun acc v x0 =>
          let j? := refs.foldl (init := some (some x0)) fun acc' r =>
            match acc', r.get? v with
            | some (some a), some b => some (IvFact.join a b)
            | _, _ => none
          match j? with
          | some (some x) => acc.insert v x
          | _ => acc
      let get? (v : VReg) : Option (Option IvFact) :=
        match env.get? v with
        | some x => some (some x)
        | none => facts.get? v
      let retFact (r : VReg) (wantFallible : Bool) : Option (Option IvFact) := Id.run do
        let some (lbl, args) := callOf.get? r | return some none
        let some sm := summaries.get? lbl | return some none
        let some (k, lo, hi) := sm.retPtr | return some none
        let directCnt := if sm.usesPack then min sm.numVals 4 else sm.numVals
        if !sm.final || sm.fallible != wantFallible || k ≥ directCnt then return some none
        match facts.get? (args.getD k 0) with
        | none => return none
        | some (some (.ptr b l h)) => return some (IvFact.mkPtr b (l + lo) (h + hi))
        | some _ => return some none
      let mut upd : Array (VReg × Option IvFact) := #[]
      for i in [0:blk.params.size] do
        let pv := blk.params[i]!
        if !seeds.contains pv then
          if !single pv then upd := upd.push (pv, none)
          else
            let vals := ins.filterMap fun (p, args) =>
              let a := args.getD i pv
              match (edgeRef.get? (p, blk.id)).bind (·.get? a) with
              | some x => some (some x)
              | none => facts.get? a
            if h : 0 < vals.size then
              let j := vals.foldl (init := vals[0]) fun acc x =>
                match acc, x with
                | some a, some b => IvFact.join a b
                | _, _ => none
              upd := upd.push (pv, j)
      for s in blk.stmts do
        match s.defReg? with
        | none => pure ()
        | some d =>
          if seeds.contains d then pure ()
          else if !single d then upd := upd.push (d, none)
          else
            let r? : Option (Option IvFact) := match s with
              | .constImm _ c => some (some (.scalar c.toNat c.toNat))
              | .stackAddr _ _ => some (if allocExt.contains d then some (.ptr (.alloc d) 0 0) else none)
              | .mov _ src => get? src
              | .binOp op _ a b => do
                let fa ← get? a
                let fb ← get? b
                pure (IvFact.binOp op fa fb)
              | .binImm op _ l imm => (get? l).map (IvFact.binImm op · imm)
              | .cmp .. => some (some (.scalar 0 1))
              | .loadStack sz _ _ =>
                match retLoadCall.get? d with
                | some r => retFact r true
                | none =>
                  let w := memSizeBytes' sz
                  some (if w < 8 then some (.scalar 0 (2 ^ (8 * w) - 1)) else none)
              | .load sz .. =>
                let w := memSizeBytes' sz
                some (if w < 8 then some (.scalar 0 (2 ^ (8 * w) - 1)) else none)
              | .call (some r) .. => retFact r false
              | _ => some none
            if let some r := r? then upd := upd.push (d, r)
      for (d, r) in upd do
        match facts.get? d with
        | none =>
          facts := facts.insert d r
          changed := true
        | some old =>
          let j : Option IvFact := match old, r with
            | some a, some b => IvFact.join a b
            | _, _ => none
          if j != old then
            -- Widen only block parameters: in SSA every cycle passes through one, and the facts
            -- derived from them (refined along edges) then stabilize on their own.
            let g := if blk.params.contains d then grows.getD d 0 + 1 else 0
            grows := grows.insert d g
            facts := facts.insert d (if g > 3 then none else j)
            changed := true
      -- Outgoing edges: inherited refinements plus the branch condition. Only operands that
      -- already have a fact are refined: refining a bottom (not yet computed) one would invent a
      -- fact (e.g. `[1, 2^64)`) that the monotone joins could never retract.
      let cur? (v : VReg) : Option (Option IvFact) := match env.get? v with
        | some x => some (some x)
        | none => facts.get? v
      let condRef (op : CmpOp) (a b : VReg) (holds : Bool) : Std.HashMap VReg IvFact := Id.run do
        let op := if holds then op else IvFact.negCmp op
        let mut m := env
        let (some fa, some fb) := (cur? a, cur? b) | return m
        let ra := IvFact.refine op fa (IvFact.range fb)
        if single a && ra != fa then if let some x := ra then m := m.insert a x
        let rb := IvFact.refine (IvFact.flipCmp op) fb (IvFact.range fa)
        if single b && rb != fb then if let some x := rb then m := m.insert b x
        return m
      let immRef (op : CmpOp) (a : VReg) (c : Nat) (holds : Bool) : Std.HashMap VReg IvFact :=
        let op := if holds then op else IvFact.negCmp op
        match cur? a with
        | none => env
        | some fa =>
          match IvFact.refine op fa (c, c) with
          | some x => if single a && some x != fa then env.insert a x else env
          | none => env
      let outs : List (BlockId × Std.HashMap VReg IvFact) := match blk.term with
        | .jmp t _ => [(t, env)]
        | .br c t _ e _ =>
          if t == e then [(t, env)]
          else match cmpOf.get? c with
            | some (op, a, b) => [(t, condRef op a b true), (e, condRef op a b false)]
            | none => [(t, env), (e, env)]
        | .brCmp op a b t _ e _ =>
          if t == e then [(t, env)] else [(t, condRef op a b true), (e, condRef op a b false)]
        | .brCmpImm op a imm t _ e _ =>
          if t == e then [(t, env)]
          else
            let c : Nat := (Int64.ofInt imm.toInt).toUInt64.toNat
            match cmpOf.get? a, op, c with
            | some (op2, x, y), .eq, 0 => [(t, condRef op2 x y false), (e, condRef op2 x y true)]
            | some (op2, x, y), .ne, 0 => [(t, condRef op2 x y true), (e, condRef op2 x y false)]
            | _, _, _ => [(t, immRef op a c true), (e, immRef op a c false)]
        | _ => []
      for (t, m) in outs do
        let key := (blk.id, t)
        let same := match edgeRef.get? key with
          | some old => old.size == m.size && m.fold (fun ok v x => ok && old.get? v == some x) true
          | none => false
        if !same then
          edgeRef := edgeRef.insert key m
          changed := true
  if changed then return {}
  return facts.fold (init := {}) fun acc v r => match r with
    | some x => acc.insert v x
    | none => acc

/-- Frame-local 8-byte words overlapping `[off, off + n)`; `none` when too large to enumerate. -/
private def escWordRange (off : Int) (n : Nat) : Option (List Int) :=
  if n == 0 then some []
  else if n > 4096 then none
  else
    let lo := Int.fdiv off 8
    let hi := Int.fdiv (off + n - 1) 8
    some ((List.range (hi - lo + 1).toNat).map fun (i : Nat) => lo + (i : Int))

/-- Bits of `a` that are not in `b`. -/
private def natAndNot (a b : Nat) : Nat := a ^^^ (a &&& b)

/-- Memory buffers a syscall touches directly: `(argument, byte length range?, unconditionally
    written)`, given the byte-count fact of a length argument times a stride (`len`). Reads and
    conditional writes have `false`. Buffers behind pointers stored in these (hash slices, CPI
    metas/data, PDA seeds) are not listed: see `isDescriptorSyscall`. -/
private def syscallBufs (sym : String) (len : Nat → Nat → Option (Nat × Nat)) :
    List (Nat × Option (Nat × Nat) × Bool) :=
  let fixed (n : Nat) : Option (Nat × Nat) := some (n, n)
  if sym == "sol_log_" || sym == "sol_set_return_data" then [(0, len 1 1, false)]
  else if sym == "sol_memcpy_" || sym == "sol_memmove_" then [(0, len 2 1, true), (1, len 2 1, false)]
  else if sym == "sol_memset_" then [(0, len 2 1, true)]
  else if sym == "sol_memcmp_" then [(0, len 2 1, false), (1, len 2 1, false), (3, fixed 4, true)]
  else if sym == "sol_sha256" || sym == "sol_keccak256" || sym == "sol_blake3" then
    [(0, len 1 16, false), (2, fixed 32, true)]
  else if sym == "sol_secp256k1_recover" then [(0, fixed 32, false), (2, fixed 64, false), (3, fixed 64, false)]
  else if sym == "sol_get_clock_sysvar" then [(0, fixed 40, true)]
  else if sym == "sol_get_rent_sysvar" then [(0, fixed 24, true)]
  else if sym == "sol_get_return_data" then [(0, len 1 1, false), (2, fixed 32, false)]
  else if sym == "sol_create_program_address" then
    [(0, len 1 16, false), (2, fixed 32, false), (3, fixed 32, false)]
  else if sym == "sol_try_find_program_address" then
    [(0, len 1 16, false), (2, fixed 32, false), (3, fixed 32, false), (4, fixed 1, false)]
  else if sym == "sol_invoke_signed_c" then
    [(0, fixed 40, false), (1, len 2 56, false), (3, len 4 16, false)]
  else []

/-- Syscalls that also read memory through pointers stored in their buffers. -/
private def isDescriptorSyscall (sym : String) : Bool :=
  sym == "sol_sha256" || sym == "sol_keccak256" || sym == "sol_blake3" ||
  sym == "sol_create_program_address" || sym == "sol_try_find_program_address" ||
  sym == "sol_invoke_signed_c"

/-- Syscalls whose memory effects `syscallBufs` models (the rest take no buffers). -/
private def isModeledSyscall (sym : String) : Bool :=
  !(syscallBufs sym fun _ _ => none).isEmpty || sym == "sol_log_64_" || sym == "sol_log_compute_units_"

/-- Abstract state of `stackEscapeAnalysis`. -/
private structure EscAbs where
  srcs       : Array EscSrc := #[]
  srcIdx     : Std.HashMap EscSrc Nat := {}
  /-- Union of the bits of every `.frame` source. -/
  frameBits  : Nat := 0
  nVals      : Nat := 0
  vmask      : Std.HashMap VReg Nat := {}
  /-- Frame memory is modeled PHYSICALLY (stack allocations are contiguous, so pointer arithmetic
      from one allocation may reach its neighbours): exact `r10`-relative word (byte offset
      `fdiv 8`) → sources stored there by any statically-exact access (pointer or `storeStack`). -/
  words      : Std.HashMap Int Nat := {}
  /-- Sources stored anywhere in the frame at a statically unknown offset. -/
  localAny   : Nat := 0
  /-- Per value parameter `k`: sources stored into memory reached through it. -/
  viaParam   : Array Nat := #[]
  /-- Sources stored into unattributable memory (also models return data). -/
  unknownSt  : Nat := 0
  retMask    : Nat := 0
  /-- `(source bit index, exact param offset?)` → sources stored through such pointers. -/
  toMem      : Std.HashMap (Nat × Option Int) Nat := {}
  escape     : Option String := none
  changed    : Bool := false
  /-- Phase 1: an empty provenance still means "no information yet" (the lattice bottom), so the
      rules for provenance-less (unattributable) pointers are deferred until the masks converge. -/
  deferUnk   : Bool := true
  /-- Aligned size of the helper's own frame: exactly the bytes `[r10 - frameSize, r10)`. -/
  frameSize  : Int := 0
  /-- Per non-frame source index: byte range accessed through it, relative to that source's value
      (`none`: unknown offsets); exported as `EscSummary.accesses`. -/
  acc        : Std.HashMap Nat (Option (Int × Int)) := {}
  /-- Entry-point mode: only frame-access (stack layout) checks can fail. -/
  layoutOnly : Bool := false
  /-- The entry shares its stack cursor with calls in SolanaM but has a separate sBPF frame. -/
  hasCalls   : Bool := false
  /-- First auto-outlined callee invoked by the analyzed function (for entry-mode inline retry). -/
  autoCallee? : Option Name := none
  /-- The recorded `escape` is a frame-access (stack layout) failure. -/
  layoutEsc  : Bool := false
  /-- Entry-point mode: every distinct DEFINITE frame-access failure (reported together). -/
  layoutIssues : Array String := #[]
  /-- Auto-outlined callee whose access summary caused the (first) frame-access failure. -/
  culprit    : Option Name := none

namespace EscAbs

private def bitOf (st : EscAbs) (s : EscSrc) : EscAbs × Nat :=
  match st.srcIdx.get? s with
  | some i => (st, 1 <<< i)
  | none =>
    let i := st.srcs.size
    let fb := match s with | .frame _ => st.frameBits ||| (1 <<< i) | _ => st.frameBits
    ({ st with srcs := st.srcs.push s, srcIdx := st.srcIdx.insert s i, frameBits := fb }, 1 <<< i)

private def hasFrame (st : EscAbs) (m : Nat) : Bool := m &&& st.frameBits != 0
private def frameOnly (st : EscAbs) (m : Nat) : Bool := m != 0 && m &&& st.frameBits == m

/-- Bits of every source derived from value parameter `k` (itself, its slots, its reach). -/
private def paramFamily (st : EscAbs) (k : Nat) : Nat := Id.run do
  let mut r := 0
  for i in [0:st.srcs.size] do
    match st.srcs[i]! with
    | .param k' | .slot k' _ | .reach1 k' | .deep k' => if k' == k then r := r ||| (1 <<< i)
    | .frame _ => pure ()
  return r

private def mask (st : EscAbs) (v : VReg) : Nat := st.vmask.getD v 0

private def join (st : EscAbs) (v : VReg) (m : Nat) : EscAbs :=
  let old := st.mask v
  if old ||| m == old then st else { st with vmask := st.vmask.insert v (old ||| m), changed := true }

private def fail (st : EscAbs) (why : String) : EscAbs :=
  if st.escape.isSome || st.layoutOnly then st else { st with escape := some why, changed := true }

/-- A frame-access failure. Entry-point mode (`layoutOnly`) keeps `definite` ones AND unproved
    direct `stackAlloc`-buffer accesses when the entry makes outlined calls (`hasCalls && direct`). -/
private def failLayout (st : EscAbs) (why : String) (definite : Bool := false)
    (culprit : Option Name := none) (direct : Bool := false) : EscAbs :=
  if st.layoutOnly then
    if (!definite && !(st.hasCalls && direct)) ||
        st.layoutIssues.contains why || st.layoutIssues.size ≥ 16 then st
    else
      let cul := if definite then none else culprit <|> st.autoCallee?
      { st with layoutIssues := st.layoutIssues.push why, culprit := st.culprit <|> cul }
  else if st.escape.isSome then st
  else { st with escape := some why, layoutEsc := true, culprit, changed := true }

/-- Record an access at byte range `r` (`none`: unknown) relative to non-frame source `i`. -/
private def recordAcc (st : EscAbs) (i : Nat) (r : Option (Int × Int)) : EscAbs :=
  let new : Option (Int × Int) := match st.acc.get? i, r with
    | none, r => r
    | some (some (a, b)), some (c, d) => some (min a c, max b d)
    | some _, _ => none
  if st.acc.get? i == some new then st else { st with acc := st.acc.insert i new }

private def orInto {κ : Type} [BEq κ] [Hashable κ] (m : Std.HashMap κ Nat) (key : κ) (v : Nat) :
    Std.HashMap κ Nat × Bool :=
  let old := m.getD key 0
  if old ||| v == old then (m, false) else (m.insert key (old ||| v), true)

/-- Everything stored anywhere in the frame. -/
private def allFrame (st : EscAbs) : Nat := st.words.fold (fun acc _ m => acc ||| m) st.localAny

/-- Sources readable at the exact frame range `[off, off + n)`. -/
private def exactContent (st : EscAbs) (off : Int) (n : Nat) : Nat :=
  match escWordRange off n with
  | some ws => ws.foldl (fun acc w => acc ||| st.words.getD w 0) st.localAny
  | none => st.allFrame

/-- Values loadable in ONE hop (at an unknown offset) through a pointer with provenance `b`. -/
private def hop (st : EscAbs) (b : Nat) : EscAbs × Nat := Id.run do
  let mut st := st
  -- A frame pointer may reach ANY frame word (contiguous allocations).
  let mut r := if st.hasFrame b then st.allFrame else 0
  let mut attributed := st.hasFrame b
  for k in [0:st.nVals] do
    let fam := st.paramFamily k
    let (st1, pb) := st.bitOf (.param k)
    st := st1
    if b &&& pb != 0 then
      attributed := true
      let (st2, rb) := st.bitOf (.reach1 k)
      st := st2
      r := r ||| rb ||| st.viaParam[k]!
    if b &&& natAndNot fam pb != 0 then
      attributed := true
      let (st2, db) := st.bitOf (.deep k)
      st := st2
      r := r ||| db ||| st.viaParam[k]!
  if !attributed && !st.deferUnk then
    -- An unattributable pointer may alias any non-frame memory, including every parameter's.
    r := r ||| st.unknownSt
    for k in [0:st.nVals] do
      let (st1, rb) := st.bitOf (.reach1 k)
      let (st2, db) := st1.bitOf (.deep k)
      st := st2
      r := r ||| rb ||| db ||| st.viaParam[k]!
  return (st, r)

/-- Union of `hop^i b` for `i ≥ start` (`start = 1`: everything reachable through `b`;
    `start = 2`: only what lies behind the pointers stored in `b`'s memory). -/
private def hopsFrom (st : EscAbs) (b : Nat) (start : Nat) : EscAbs × Nat := Id.run do
  let mut st := st
  let mut cur := b
  for _ in [1:start] do
    let (st', h) := st.hop cur
    st := st'
    cur := h
  let mut acc := 0
  for _ in [0:64] do
    if cur == 0 then break
    let (st', h) := st.hop cur
    st := st'
    let fresh := natAndNot h acc
    acc := acc ||| fresh
    cur := fresh
  return (st, acc)

/-- Everything reachable (transitively, at any offsets) through a pointer with provenance `b`. -/
private def reachOf (st : EscAbs) (b : Nat) : EscAbs × Nat := st.hopsFrom b 1

/-- Sources loaded through a pointer with provenance `b`: `localOff?` is the exact frame offset,
    `paramOff?` the exact `(k, off)` when the pointer is exactly value param `k` plus a constant. -/
private def load (st : EscAbs) (b : Nat) (localOff? : Option Int) (paramOff? : Option (Nat × Int))
    (n? : Option Nat) : EscAbs × Nat :=
  if st.frameOnly b then
    match localOff?, n? with
    | some off, some n => (st, st.exactContent off n)
    | _, _ => (st, st.allFrame)
  else
    match paramOff?, n? with
    | some (k, off), some n =>
      let (st, pb) := st.bitOf (.param k)
      if k < st.nVals && b == pb && n ≤ 8 then
        let (st, sb) := st.bitOf (.slot k off)
        (st, sb ||| st.viaParam[k]!)
      else st.hop b
    | _, _ => st.hop b

/-- Store sources `m` through a pointer with provenance `b` (offsets as in `load`). Storing own
    frame sources anywhere but provably frame-local memory is an escape. A store is provably
    frame-local ONLY at an exact offset inside `[-frameSize, 0)` (Grok R45 F1): every outlined
    call frame sits at the caller's `r10 + 4096`, so `x - k` with a dynamic (or out-of-frame) `k`
    may write the CALLER's frame, where an own frame pointer outlives this frame and any other
    stored source is relayed through unattributable memory (`unknownSt`, the summary's
    `toUnknown`) for the caller to re-check. -/
private def store (st : EscAbs) (b : Nat) (localOff? : Option Int) (paramOff? : Option (Nat × Int))
    (n? : Option Nat) (m : Nat) (what : String) : EscAbs := Id.run do
  if m == 0 then return st
  let mut st := st
  let frameOnlyBase := st.frameOnly b
  if b == 0 && st.deferUnk then return st
  if !frameOnlyBase && st.hasFrame m then st := st.fail what
  let addAny (st : EscAbs) : EscAbs :=
    if st.localAny ||| m == st.localAny then st else { st with localAny := st.localAny ||| m, changed := true }
  let src := natAndNot m st.frameBits
  let relay (st : EscAbs) : EscAbs :=
    if st.unknownSt ||| src == st.unknownSt then st
    else { st with unknownSt := st.unknownSt ||| src, changed := true }
  -- Exact in-frame target words (`none`: unknown offset/length, or not inside the frame).
  let exactWords? : Option (List Int) := do
    let off ← localOff?
    let n ← n?
    if -st.frameSize ≤ off && off + (n : Int) ≤ 0 then escWordRange off n else none
  if frameOnlyBase then
    match exactWords? with
    | some ws =>
      for w in ws do
        let (ws', c) := orInto st.words w m
        st := { st with words := ws', changed := st.changed || c }
    | none =>
      if st.hasFrame m then st := st.fail what
      st := relay (addAny st)
    return st
  -- Mixed / non-frame base: may also hit any frame word (or, at an unknown offset, a caller's).
  if st.hasFrame b then st := relay (addAny st)
  -- Values stored into memory reached through value parameter `k` (at any depth) become
  -- visible to later loads through it.
  for k in [0:st.nVals] do
    if b &&& st.paramFamily k != 0 then
      let old := st.viaParam[k]!
      if old ||| m != old then st := { st with viaParam := st.viaParam.set! k (old ||| m), changed := true }
  -- Attribute the store to every (non-frame) source of the pointer; callers re-map it.
  for i in [0:st.srcs.size] do
    if b &&& (1 <<< i) != 0 then
      let off? : Option Int :=
        match st.srcs[i]!, paramOff?, n? with
        | .param k, some (k', o), some n => if k' == k && b == (1 <<< i) && n ≤ 8 then some o else none
        | _, _, _ => none
      match st.srcs[i]! with
      | .frame _ => pure ()
      | _ =>
        let old := st.toMem.getD (i, off?) 0
        if old ||| src != old then
          st := { st with toMem := st.toMem.insert (i, off?) (old ||| src), changed := true }
  if b == 0 && !st.deferUnk then
    if st.unknownSt ||| src != st.unknownSt then
      st := { st with unknownSt := st.unknownSt ||| src, changed := true }
  return st

/-- An access at statically unknown offsets through a pointer with provenance `b`: fails if it may
    point into the frame, otherwise every source of `b` is accessed at unknown offsets. -/
private def accessUnknown (st : EscAbs) (b : Nat) (why : String) (culprit : Option Name := none)
    (direct : Bool := false) : EscAbs := Id.run do
  if st.hasFrame b || direct then
    return st.failLayout why (culprit := culprit) (direct := direct)
  let mut st := st
  for i in [0:st.srcs.size] do
    if b &&& (1 <<< i) != 0 then st := st.recordAcc i none
  return st

/-- Frame-access check (Grok R52 `Cx65`): an access of `n?` bytes at `base + off`, where `base`
    has provenance `b` and interval fact `fact?`. `SolanaM` lays every `stackAlloc` out on ONE
    descending cursor (never reused), while sBPF gives every outlined call a fresh frame at the
    caller's `r10 + 4096`, and the compiler interleaves internal slots and shares slots between
    exclusive branches. Only the BYTES OF ONE BUFFER correspond in both layouts, so an access
    through a pointer that may point into this frame is accepted ONLY when it is provably inside
    the `stackAlloc` buffer the pointer is derived from (an exact buffer plus a bounded offset). An
    access through value parameter `k` plus a bounded offset is exported as that byte range (the
    caller checks it against the buffer it passes); any other pointer is accessed at unknown
    offsets. -/
private def access (st : EscAbs) (b : Nat) (fact? : Option IvFact) (allocExt : Std.HashMap VReg Nat)
    (off : Int) (n? : Option Nat) (why : String) (direct : Bool := false) : EscAbs :=
  match fact? with
  | some (.ptr (.alloc a) lo hi) =>
    match allocExt.get? a, n? with
    | some sz, some n =>
      if 0 ≤ lo + off && hi + off + n ≤ sz then st
      else st.failLayout s!"{why} ({n} bytes at offsets [{lo + off}, {hi + off + n}) of a {sz}-byte buffer)" true
    | some sz, none => st.failLayout s!"{why} (an unbounded byte count from a {sz}-byte buffer)" true
    | none, _ => st.failLayout why (direct := direct)
  | some (.ptr (.param k) lo hi) =>
    if k < st.nVals then
      let (st, pb) := st.bitOf (.param k)
      st.recordAcc (Nat.log2 pb) (n?.map fun n => (lo + off, hi + off + n))
    else st.accessUnknown b why (direct := direct)
  | _ => st.accessUnknown b s!"{why} (the pointer is not one stackAlloc buffer plus a compiler-boundable offset)"
      (direct := direct)

end EscAbs

/-- Byte ranges `[lo, hi)` of the set bits of `m`, where bit `i` is byte `base + i`. -/
private def bitRanges (m : Nat) (base : Int) : Array (Int × Int) := Id.run do
  let mut out : Array (Int × Int) := #[]
  let mut m := m
  let mut i : Nat := 0
  while m != 0 do
    if m % 2 == 1 then
      let start := i
      while m % 2 == 1 do
        m := m / 2
        i := i + 1
      out := out.push (base + start, base + i)
    else
      m := m / 2
      i := i + 1
  return out

/-- Result of `uninitZeroWords`. -/
private structure InitInfo where
  zeroWords  : Array Int := #[]
  deepReads  : Bool := true
  reads      : Array (Nat × Int × Int) := #[]
  mustWrites : Array (Nat × Int × Int) := #[]

/-- Frame words an outlined helper zero-fills in its prologue, plus its read / must-write summary
    (lean-svm#48, Grok R52 follow-up). `SolanaM` serves every `stackAlloc` from fresh stack memory
    (zero, never written: the cursor only descends and every access stays inside its buffer),
    while an sBPF call frame is reused by every call at the same depth, so a byte read before this
    invocation wrote it would differ. A forward must-written analysis (byte-precise, `r10`-relative,
    plus `[0, 4096)` behind every value parameter) over the CFG finds every frame byte that may be
    read before being written: by direct loads, syscall buffers, callee reads through passed
    buffers (`EscSummary.reads`, after their `mustWrites`), and, at descriptor syscalls and calls
    to helpers with `deepReads`, every buffer whose pointer is stored in frame memory (or passed to
    that helper). Zeroing exactly those words at entry reproduces `SolanaM`'s fresh zeros; every
    other byte is written before it is read. -/
private def uninitZeroWords (f : Func) (valRegs : Array VReg) (st : EscAbs) (facts : Std.HashMap VReg IvFact)
    (allocExt : Std.HashMap VReg Nat) (summaries : Std.HashMap String EscSummary) : InitInfo := Id.run do
  let fs : Int := st.frameSize
  let fsN := fs.toNat
  let nV := valRegs.size
  let pw : Nat := 4096
  let mut allocOff : Std.HashMap VReg Int := {}
  for blk in f.blocks do
    for s in blk.stmts do
      if let .stackAddr d off := s then
        if allocExt.contains d then allocOff := allocOff.insert d off.toInt
  -- Byte `o ∈ [-fs, 0)` of the frame is bit `o + fs`; byte `o ∈ [0, pw)` behind a parameter is bit `o`.
  let bits (lo hi : Int) : Nat :=
    let l := max lo (-fs)
    let h := min hi 0
    if l < h then ((1 <<< (h - l).toNat) - 1) <<< (l + fs).toNat else 0
  let pbits (lo hi : Int) : Nat :=
    let l := max lo 0
    let h := min hi (pw : Int)
    if l < h then ((1 <<< (h - l).toNat) - 1) <<< l.toNat else 0
  let allocBits (d : VReg) : Nat := match allocOff.get? d, allocExt.get? d with
    | some o, some n => bits o (o + n)
    | _, _ => 0
  -- Where `v + off` (a span of `n` bytes) may lie: `.inl` frame range, `.inr (k, range)` behind param `k`.
  let where? (v : VReg) (off : Int) (n : Nat) (exact : Bool) : Option ((Int × Int) ⊕ (Nat × Int × Int)) :=
    match facts.get? v with
    | some (.ptr (.alloc a) lo hi) =>
      match allocOff.get? a with
      | some o => if exact && lo != hi then none else some (.inl (o + lo + off, o + hi + off + n))
      | none => none
    | some (.ptr (.param k) lo hi) =>
      if k < nV && !(exact && lo != hi) then some (.inr (k, lo + off, hi + off + n)) else none
    | _ => none
  let framesIn (m : Nat) : Nat := Id.run do
    let mut r := 0
    for i in [0:st.srcs.size] do
      if m &&& (1 <<< i) != 0 then
        if let .frame d := st.srcs[i]! then r := r ||| allocBits d
    return r
  let lenOf (args : Array VReg) (j mul : Nat) : Option (Nat × Nat) :=
    match facts.get? (args.getD j 0) with
    | some (.scalar lo hi) => some (lo * mul, hi * mul)
    | _ => none
  let mut deep := false
  for blk in f.blocks do
    for s in blk.stmts do
      match s with
      | .syscall _ sym _ => if isDescriptorSyscall sym || !isModeledSyscall sym then deep := true
      | .call _ lbl _ =>
        match summaries.get? lbl with
        | some sm => if sm.deepReads || !sm.final then deep := true
        | none => deep := true
      | _ => pure ()
  if f.blocks.isEmpty then return { deepReads := deep }
  let top := (1 <<< fsN) - 1
  let ptop := (1 <<< pw) - 1
  let preds : Std.HashMap BlockId (Array BlockId) := f.blocks.foldl (init := {}) fun m b =>
    (termEdges b.term).foldl (fun m (t, _) => m.insert t ((m.getD t #[]).push b.id)) m
  let entryId := f.blocks[0]!.id
  let valSet : Std.HashSet VReg := valRegs.foldl (·.insert ·) {}
  let topSt : Nat × Array Nat := (top, Array.replicate nV ptop)
  let meet (a b : Nat × Array Nat) : Nat × Array Nat :=
    (a.1 &&& b.1, (a.2.zip b.2).map fun (x, y) => x &&& y)
  let mut zeroMask : Nat := 0
  let mut reads : Array Nat := Array.replicate nV 0
  let mut extraReads : Array (Nat × Int × Int) := #[]
  let mut unstable := false
  let mut outS : Std.HashMap BlockId (Nat × Array Nat) := {}
  for _ in [0:8] do
    outS := {}
    let mut need : Nat := 0
    let mut stable := false
    let mut pass := 0
    while !stable && pass < 4 * f.blocks.size + 8 do
      stable := true
      pass := pass + 1
      need := 0
      reads := Array.replicate nV 0
      extraReads := #[]
      for blk in f.blocks do
        let init : Nat × Array Nat :=
          if blk.id == entryId then (zeroMask, Array.replicate nV 0)
          else
            let m := (preds.getD blk.id #[]).foldl (fun acc p => meet acc (outS.getD p topSt)) topSt
            (m.1 ||| zeroMask, m.2)
        let mut cur := init.1
        let mut pcur := init.2
        let mut lastStackStore : Std.HashMap Int VReg := {}
        -- `rd`: a read of `[l, h)` frame bytes (need) or behind parameter `k` (summary).
        for s in blk.stmts do
          let mut rdF : Nat := 0
          let mut rdP : Array (Nat × Int × Int) := #[]
          let mut wrF : Nat := 0
          let mut wrP : Array (Nat × Nat) := #[]
          match s with
          | .store sz base off _ | .storeImm sz base off _ =>
            match where? base off.toInt (memSizeBytes' sz) true with
            | some (.inl (l, h)) => wrF := bits l h
            | some (.inr (k, l, h)) => wrP := wrP.push (k, pbits l h)
            | none => pure ()
          | .storeStack sz off v =>
            if sz == .b8 then lastStackStore := lastStackStore.insert off.toInt v
            wrF := bits off.toInt (off.toInt + memSizeBytes' sz)
          | .storeStackImm sz off _ => wrF := bits off.toInt (off.toInt + memSizeBytes' sz)
          | .load sz d base off =>
            if !valSet.contains d then
              match where? base off.toInt (memSizeBytes' sz) false with
              | some (.inl (l, h)) => rdF := bits l h
              | some (.inr (k, l, h)) => rdP := rdP.push (k, l, h)
              | none => pure ()
          | .syscall _ sym args =>
            for (i, r?, isWrite) in syscallBufs sym (lenOf args) do
              match r?, isWrite with
              | some (_, hi), false =>
                match where? (args.getD i 0) 0 hi false with
                | some (.inl (l, h)) => rdF := rdF ||| bits l h
                | some (.inr (k, l, h)) => rdP := rdP.push (k, l, h)
                | none => pure ()
              | some (lo, _), true =>
                match where? (args.getD i 0) 0 lo true with
                | some (.inl (l, h)) => wrF := wrF ||| bits l h
                | some (.inr (k, l, h)) => wrP := wrP.push (k, pbits l h)
                | none => pure ()
              | none, _ => pure ()
            if isDescriptorSyscall sym || !isModeledSyscall sym then rdF := rdF ||| framesIn st.allFrame
          | .call _ lbl args =>
            match summaries.get? lbl with
            | some sm =>
              let directCnt := if sm.usesPack then min sm.numVals 4 else sm.numVals
              let packBase? : Option Int := if sm.usesPack then
                  (facts.get? (args.getD 4 0)).bind fun
                    | .ptr (.alloc a) lo hi => if lo == hi then (allocOff.get? a).map (· + lo) else none
                    | _ => none
                else none
              let argV (k : Nat) : Option VReg :=
                if k < directCnt then some (args.getD k 0)
                else packBase?.bind fun pb => lastStackStore.get? (pb + ((k - 4) * 8 : Int))
              if sm.final then
                for (k, rlo, rhi) in sm.reads do
                  if let some v := argV k then
                    match where? v rlo 0 false with
                    | some (.inl (l, h)) => rdF := rdF ||| bits l (h + rhi - rlo)
                    | some (.inr (j, l, h)) => rdP := rdP.push (j, l, h + rhi - rlo)
                    | none => pure ()
                for (k, wlo, whi) in sm.mustWrites do
                  if let some v := argV k then
                    match where? v wlo 0 true with
                    | some (.inl (l, _)) => wrF := wrF ||| bits l (l + whi - wlo)
                    | some (.inr (j, l, _)) => wrP := wrP.push (j, pbits l (l + whi - wlo))
                    | none => pure ()
              if sm.deepReads || !sm.final then
                rdF := rdF ||| framesIn (st.allFrame ||| args.foldl (fun acc v => acc ||| st.mask v) 0)
            | none => rdF := rdF ||| framesIn (st.allFrame ||| args.foldl (fun acc v => acc ||| st.mask v) 0)
          | _ => pure ()
          need := need ||| (rdF &&& (top ^^^ cur))
          for (k, l, h) in rdP do
            if k < nV then
              reads := reads.modify k (· ||| (pbits l h &&& (ptop ^^^ pcur[k]!)))
              -- Outside the tracked window: reported as is.
              if l < 0 || h > (pw : Int) then extraReads := extraReads.push (k, l, h)
          cur := cur ||| wrF
          for (k, m) in wrP do
            if k < nV then pcur := pcur.modify k (· ||| m)
        if outS.get? blk.id != some (cur, pcur) then
          outS := outS.insert blk.id (cur, pcur)
          stable := false
    if !stable then
      -- No fixpoint: zeroMask the whole frame (always exact, merely slower); no summaries.
      zeroMask := top
      unstable := true
      break
    if need &&& (top ^^^ zeroMask) == 0 then break
    zeroMask := zeroMask ||| need
  let mut words : Array Int := #[]
  let mut w : Int := -fs
  while w < 0 do
    if bits w (w + 8) &&& zeroMask != 0 then words := words.push w
    w := w + 8
  -- Summaries: reads (maybe uninitialized by this helper) and writes on every return path.
  let mut rd : Array (Nat × Int × Int) := #[]
  let mut mw : Array (Nat × Int × Int) := #[]
  if unstable then
    for k in [0:nV] do rd := rd.push (k, 0, (pw : Int))
    return { zeroWords := words, deepReads := true, reads := rd, mustWrites := #[] }
  let mut retP : Option (Array Nat) := none
  for blk in f.blocks do
    if let .ret _ := blk.term then
      let ps := (outS.getD blk.id topSt).2
      retP := some (match retP with | some acc => (acc.zip ps).map fun (x, y) => x &&& y | none => ps)
  rd := extraReads
  for k in [0:nV] do
    for (l, h) in bitRanges reads[k]! 0 do rd := rd.push (k, l, h)
    if let some ps := retP then
      for (l, h) in bitRanges ps[k]! 0 do mw := mw.push (k, l, h)
  return { zeroWords := words, deepReads := deep, reads := rd, mustWrites := mw }

/-- VRegs directly derived from `stackAlloc` buffers in `f` via register ops, block params,
    and helper return values (without memory loads or `localAny`/`viaParam` aliasing). -/
private def computeDirectFrame (f : Func) (allocExt : Std.HashMap VReg Nat)
    (summaries : Std.HashMap String EscSummary) (soff : Std.HashMap VReg Int)
    (retLoadCall : Std.HashMap VReg VReg) : Std.HashSet VReg := Id.run do
  let blkParams : Std.HashMap BlockId (Array VReg) :=
    f.blocks.foldl (fun m b => m.insert b.id b.params) {}
  let mut df : Std.HashSet VReg := {}
  let mut callRetDf : Std.HashSet VReg := {}
  let mut changed := true
  let mut pass := 0
  while changed && pass < 1000 do
    changed := false
    pass := pass + 1
    for blk in f.blocks do
      let mut lastDfStore : Std.HashMap Int VReg := {}
      for s in blk.stmts do
        let addDf (v : VReg) (df : Std.HashSet VReg) (ch : Bool) : Std.HashSet VReg × Bool :=
          if df.contains v then (df, ch) else (df.insert v, true)
        match s with
        | .stackAddr d _ =>
          if allocExt.contains d then
            let (df', ch') := addDf d df changed; df := df'; changed := ch'
        | .mov d src | .neg64 d src | .binImm _ d src _ =>
          if df.contains src then
            let (df', ch') := addDf d df changed; df := df'; changed := ch'
        | .binOp _ d a b =>
          if df.contains a || df.contains b then
            let (df', ch') := addDf d df changed; df := df'; changed := ch'
        | .loadStack _ d _ =>
          if let some r := retLoadCall.get? d then
            if callRetDf.contains r then
              let (df', ch') := addDf d df changed; df := df'; changed := ch'
        | .storeStack .b8 off v => lastDfStore := lastDfStore.insert off.toInt v
        | .call (some d) lbl args =>
          let hasDfArg : Bool := match summaries.get? lbl with
            | none => args.any (df.contains ·)
            | some sm =>
              if !sm.final then args.any (df.contains ·)
              else
                let directCnt := if sm.usesPack then min sm.numVals 4 else sm.numVals
                let packBase? := if sm.usesPack then soff.get? (args.getD 4 0) else none
                let argDf (k : Nat) : Bool :=
                  if k < directCnt then df.contains (args.getD k 0)
                  else match packBase? with
                    | some pb => (lastDfStore.get? (pb + ((k - 4) * 8 : Int))).any (df.contains ·)
                    | none => false
                (List.range sm.srcs.size).any fun i =>
                  if sm.toRet &&& (1 <<< i) != 0 then
                    match sm.srcs[i]? with
                    | some (.param k) => argDf k
                    | _ => false
                  else false
          if hasDfArg then
            let isFallible := (summaries.get? lbl).map (·.fallible) |>.getD false
            if isFallible then
              if !callRetDf.contains d then callRetDf := callRetDf.insert d; changed := true
            else
              let (df', ch') := addDf d df changed; df := df'; changed := ch'
        | _ => pure ()
      for (tgt, args) in termEdges blk.term do
        if let some ps := blkParams.get? tgt then
          for i in [0:min ps.size args.size] do
            if df.contains args[i]! && !df.contains ps[i]! then
              df := df.insert ps[i]!; changed := true
  return df

/-- Run the stack-escape analysis on lowered helper `f` with flat value parameters `valRegs`
    (pack-loaded ones included), optional pack pointer `packReg?`, optional fallible result
    slot `outPtr?`, and the byte size of every `stackAddr`-defined buffer (`allocExt`), together
    with the frame-access check (`EscAbs.access`). `layoutOnly` (the entrypoint) only runs the
    frame-access check. Returns `((reason, isFrameAccess)?, summary)`. -/
private def stackEscapeAnalysis (f : Func) (valRegs : Array VReg) (packReg? : Option VReg)
    (outPtr? : Option (VReg × Int16)) (summaries : Std.HashMap String EscSummary)
    (shape : EscSummary) (allocExt : Std.HashMap VReg Nat) (layoutOnly : Bool := false) :
    Option (String × Bool × Option Name) × EscSummary × Array Int := Id.run do
  let (soff, poff, cst) := escOffsets f valRegs
  let nVals := valRegs.size
  let frameSize : Int := (((f.stackAllocBytes + 7) / 8) * 8 : Nat)
  let hasCalls := f.blocks.any fun blk => blk.stmts.any fun s => s matches .call ..
  let autoCallee? : Option Name := Id.run do
    for blk in f.blocks do
      for s in blk.stmts do
        if let .call _ lbl _ := s then
          if let some sm := summaries.get? lbl then
            if sm.autoOutlined && !sm.decl.isAnonymous then
              return some sm.decl
    return none
  let mut st : EscAbs :=
    { hasCalls, autoCallee?, nVals, viaParam := Array.replicate nVals 0, frameSize, layoutOnly }
  let whyAcc := "accesses memory through a stackAlloc-derived pointer at an offset not provably " ++
    "inside its stackAlloc buffer"
  for k in [0:nVals] do
    let (st', b) := st.bitOf (.param k)
    st := st'.join valRegs[k]! b
  let isPackSeed (base : VReg) (d : VReg) : Bool := packReg? == some base && valRegs.contains d
  let blkParams : Std.HashMap BlockId (Array VReg) :=
    f.blocks.foldl (fun m b => m.insert b.id b.params) {}
  let constLen (v : VReg) : Option Nat := (cst.get? v).map (·.toNat)
  let pOffOf (v : VReg) (off : Int) : Option (Nat × Int) := (poff.get? v).map fun (k, o) => (k, o + off)
  -- Flow-precise fallible results: every fallible helper call shares ONE result slot, and its
  -- value is read by the `loadStack` opening the call's unique success successor block (see the
  -- fallible call lowering in `lowerCode`). Bind each such load to ITS call's result only.
  let preds : Std.HashMap BlockId (Array BlockId) := f.blocks.foldl (init := {}) fun m b =>
    (termEdges b.term).foldl (fun m (t, _) => m.insert t ((m.getD t #[]).push b.id)) m
  let blkById : Std.HashMap BlockId Block := f.blocks.foldl (fun m b => m.insert b.id b) {}
  let retLoadCall : Std.HashMap VReg VReg := f.blocks.foldl (init := {}) fun m b =>
    match (b.stmts[0]? : Option Stmt), (preds.getD b.id #[] : Array BlockId) with
    | some (Stmt.loadStack _ d _), #[p] =>
      match blkById.get? p with
      | some pb =>
        match (pb.stmts.back? : Option Stmt), pb.term with
        | some (Stmt.call (some r) lbl _), Term.brCmpImm .eq r' 0 okB _ _ _ =>
          let fallible := ((summaries.get? lbl).map (·.fallible)).getD false
          if r == r' && okB == b.id && fallible then m.insert d r else m
        | _, _ => m
      | none => m
    | _, _ => m
  let facts := escPtrFacts f valRegs allocExt summaries retLoadCall
  let directFrame := computeDirectFrame f allocExt summaries soff retLoadCall
  -- Result sources of each fallible call, keyed by the call's (unique) result register.
  let mut callRet : Std.HashMap VReg Nat := {}
  let mut iter := 0
  st := { st with changed := true }
  while (st.changed || st.deferUnk) && iter < 10000 do
    if !st.changed then
      -- Phase 1 converged: from now on an empty provenance really means "unattributable".
      st := { st with deferUnk := false }
    st := { st with changed := false }
    iter := iter + 1
    for blk in f.blocks do
      -- Value last stored (in this block) at each `r10`-relative word: arg-pack slots of calls.
      let mut lastStackStore : Std.HashMap Int VReg := {}
      for s in blk.stmts do
        match s with
        | .mov d src => st := st.join d (st.mask src)
        | .binOp _ d a b => st := st.join d (st.mask a ||| st.mask b)
        | .binImm _ d l _ => st := st.join d (st.mask l)
        | .neg64 d src => st := st.join d (st.mask src)
        | .stackAddr d _ =>
          let (st', b) := st.bitOf (.frame d)
          st := st'.join d b
        | .load sz d base off =>
          if !isPackSeed base d then
            st := st.access (st.mask base) (facts.get? base) allocExt off.toInt
              (some (memSizeBytes' sz)) whyAcc (direct := directFrame.contains base)
            let (st', m) := st.load (st.mask base) ((soff.get? base).map (· + off.toInt))
              (pOffOf base off.toInt) (some (memSizeBytes' sz))
            st := st'.join d m
        | .loadStack sz d off =>
          match retLoadCall.get? d with
          | some r => st := st.join d (callRet.getD r 0)
          | none =>
            -- Compiler-internal slots (fallible results, arg packs): exact words only.
            let m := match escWordRange off.toInt (memSizeBytes' sz) with
              | some ws => ws.foldl (fun acc w => acc ||| st.words.getD w 0) 0
              | none => 0
            st := st.join d m
        | .storeStack sz off v =>
          if st.hasFrame (st.mask v) || directFrame.contains v then
            st := st.access (st.mask v) (facts.get? v) allocExt 0 (some 1) whyAcc
              (direct := directFrame.contains v)
          if sz == .b8 then lastStackStore := lastStackStore.insert off.toInt v
          match escWordRange off.toInt (memSizeBytes' sz) with
          | some ws =>
            for w in ws do
              let (ws', c) := EscAbs.orInto st.words w (st.mask v)
              st := { st with words := ws', changed := st.changed || c }
          | none => pure ()
        | .store sz base off v =>
          let isOut := match outPtr? with
            | some (outReg, outOff) => base == outReg && off == outOff
            | none => false
          if isOut then
            let m := st.mask v
            if st.hasFrame m then
              st := st.fail "returns a stackAlloc-derived pointer through its fallible result slot"
            if st.retMask ||| m != st.retMask then st := { st with retMask := st.retMask ||| m, changed := true }
          else
            if st.hasFrame (st.mask v) || directFrame.contains v then
              st := st.access (st.mask v) (facts.get? v) allocExt 0 (some 1) whyAcc
                (direct := directFrame.contains v)
            st := st.store (st.mask base) ((soff.get? base).map (· + off.toInt)) (pOffOf base off.toInt)
              (some (memSizeBytes' sz)) (st.mask v)
              "stores a stackAlloc-derived pointer into memory outside its own frame"
            st := st.access (st.mask base) (facts.get? base) allocExt off.toInt
              (some (memSizeBytes' sz)) whyAcc (direct := directFrame.contains base)
        | .storeImm sz base off _ =>
          st := st.access (st.mask base) (facts.get? base) allocExt off.toInt
            (some (memSizeBytes' sz)) whyAcc (direct := directFrame.contains base)
        | .syscall _ sym args =>
          let a (i : Nat) : VReg := args.getD i 0
          -- Frame-access check of every directly passed buffer (`(arg, byte length?)`).
          let lenOf (j mul : Nat) : Option (Nat × Nat) :=
            match facts.get? (a j) with
            | some (.scalar lo hi) => some (lo * mul, hi * mul)
            | _ => none
          let bufs : List (Nat × Option Nat) :=
            if isModeledSyscall sym then (syscallBufs sym lenOf).map fun (i, r?, _) => (i, r?.map (·.2))
            else (List.range args.size).map fun i => (i, none)
          for (i, n?) in bufs do
            st := st.access (st.mask (a i)) (facts.get? (a i)) allocExt 0 n?
              (s!"passes a stackAlloc-derived pointer to `{sym}` (argument {i}) with a byte range not " ++
                "provably inside its stackAlloc buffer")
              (direct := directFrame.contains (a i))
          if sym == "sol_memcpy_" || sym == "sol_memmove_" then
            let len? := constLen (a 2)
            let (st', content) := st.load (st.mask (a 1)) (soff.get? (a 1)) (pOffOf (a 1) 0)
              (len?.bind fun n => if n ≤ 8 then some n else none)
            -- Copies longer than one word read the whole source region.
            let (st', content) :=
              if (len?.map fun n => decide (n ≤ 8)).getD false then (st', content)
              else match soff.get? (a 1), len? with
                | some off, some n =>
                  if st'.frameOnly (st'.mask (a 1)) then (st', st'.exactContent off n)
                  else st'.hop (st'.mask (a 1))
                | _, _ => st'.hop (st'.mask (a 1))
            st := st'.store (st'.mask (a 0)) (soff.get? (a 0)) (pOffOf (a 0) 0) len? content
              "copies a stackAlloc-derived pointer (sol_memcpy_) into memory outside its own frame"
          else if sym == "sol_memset_" then
            st := st.store (st.mask (a 0)) (soff.get? (a 0)) (pOffOf (a 0) 0) (constLen (a 2)) (st.mask (a 1))
              "stores a stackAlloc-derived value (sol_memset_) into memory outside its own frame"
          else if sym == "sol_set_return_data" then
            let (st', content) :=
              match soff.get? (a 0), constLen (a 1) with
              | some off, some n =>
                if st.frameOnly (st.mask (a 0)) then (st, st.exactContent off n)
                else st.hop (st.mask (a 0))
              | _, _ => st.hop (st.mask (a 0))
            st := st'.store 0 none none none content
              "copies a stackAlloc-derived pointer into return data (sol_set_return_data)"
          else if sym == "sol_get_return_data" then
            st := st.store (st.mask (a 0)) (soff.get? (a 0)) (pOffOf (a 0) 0) (constLen (a 1)) st.unknownSt
              "copies a stackAlloc-derived pointer from return data into memory outside its own frame"
          else if sym == "sol_log_" || sym == "sol_log_64_" || sym == "sol_log_compute_units_" ||
              sym == "sol_memcmp_" || sym == "sol_sha256" || sym == "sol_keccak256" ||
              sym == "sol_blake3" || sym == "sol_secp256k1_recover" ||
              sym == "sol_get_clock_sysvar" || sym == "sol_get_rent_sysvar" ||
              sym == "sol_create_program_address" || sym == "sol_try_find_program_address" ||
              sym == "sol_invoke_signed_c" then
            -- Read memory and/or write non-pointer data (digests, sysvars, addresses, status).
            pure ()
          else
            for v in args do
              st := st.store 0 none none none (st.mask v)
                s!"passes a stackAlloc-derived pointer to unmodeled syscall `{sym}`"
        | .call d? lbl args =>
          match summaries.get? lbl with
          | none =>
            -- Unknown callee: every argument may escape and flow to the result.
            let mut all := 0
            for v in args do
              let (st', r) := st.reachOf (st.mask v)
              st := st'
              all := all ||| st.mask v ||| r
            st := st.store 0 none none none all
              s!"passes a stackAlloc-derived pointer to unknown helper `{lbl}`"
            st := st.accessUnknown all s!"passes a stackAlloc-derived pointer to unknown helper `{lbl}`"
              (direct := args.any (directFrame.contains ·))
            if let some d := d? then st := st.join d all
          | some sm =>
            let directCnt := if sm.usesPack then min sm.numVals 4 else sm.numVals
            let packBase? : Option Int := if sm.usesPack then soff.get? (args.getD 4 0) else none
            -- Caller-side provenance of each flat value argument (pack slots are exact words).
            let mut valMask : Array Nat := #[]
            for k in [0:sm.numVals] do
              if k < directCnt then
                valMask := valMask.push (st.mask (args.getD k 0))
              else
                valMask := valMask.push <| match packBase? with
                  | some pb =>
                    match escWordRange (pb + ((k - 4) * 8 : Int)) 8 with
                    | some ws => ws.foldl (fun acc w => acc ||| st.words.getD w 0) 0
                    | none => 0
                  | none => st.frameBits ||| st.unknownSt
            let argFact0 (k : Nat) : Option IvFact :=
              if k < directCnt then facts.get? (args.getD k 0)
              else match packBase? with
                | some pb => (lastStackStore.get? (pb + ((k - 4) * 8 : Int))).bind facts.get?
                | none => none
            let isDirectArg (k : Nat) : Bool :=
              if k < directCnt then directFrame.contains (args.getD k 0)
              else match packBase? with
                | some pb => (lastStackStore.get? (pb + ((k - 4) * 8 : Int))).any (directFrame.contains ·)
                | none => false
            -- Byte range the callee accesses behind value parameter `k` (final summaries only).
            let accOf (k : Nat) : Option (Int × Int) := Id.run do
              if !sm.final then return none
              let mut r : Option (Int × Int) := none
              for (x, r?) in sm.accesses do
                if sm.srcs[x]? == some (.param k) then r := r?
              return r
            let mut reach : Array Nat := #[]
            let mut hop1 : Array Nat := #[]
            let mut deeper : Array Nat := #[]
            for k in [0:sm.numVals] do
              -- A pointer into ONE of our buffers, read only inside a known range: just those words.
              let exactHop? : Option Nat :=
                match argFact0 k, accOf k with
                | some (.ptr (.alloc a) lo hi), some (rlo, rhi) =>
                  (soff.get? a).bind fun o =>
                    (escWordRange (o + lo + rlo) (hi + rhi - lo - rlo).toNat).map fun ws =>
                      ws.foldl (fun acc w => acc ||| st.words.getD w 0) st.localAny
                | _, _ => none
              match exactHop? with
              | some h =>
                let (st1, r) := st.reachOf h
                st := st1
                reach := reach.push (h ||| r)
                hop1 := hop1.push h
                deeper := deeper.push r
              | none =>
                let (st1, r) := st.reachOf valMask[k]!
                let (st2, h) := st1.hop valMask[k]!
                let (st3, dp) := st2.hopsFrom valMask[k]! 2
                st := st3
                reach := reach.push r
                hop1 := hop1.push h
                deeper := deeper.push dp
            -- Caller meaning of every callee source.
            let mut srcMap : Array Nat := #[]
            for src in sm.srcs do
              match src with
              | .param k => srcMap := srcMap.push (valMask.getD k 0)
              | .reach1 k => srcMap := srcMap.push (hop1.getD k 0)
              | .deep k => srcMap := srcMap.push (deeper.getD k 0)
              | .frame _ => srcMap := srcMap.push 0
              | .slot k o =>
                let a := args.getD k 0
                let vm := valMask.getD k 0
                if k < directCnt && st.frameOnly vm && (soff.get? a).isSome then
                  srcMap := srcMap.push (st.exactContent ((soff.get? a).get! + o) 8)
                else if k < directCnt then
                  match poff.get? a with
                  | some (j, b) =>
                    let (st', pb) := st.bitOf (.param j)
                    st := st'
                    if vm == pb && j < nVals then
                      let (st', sb) := st.bitOf (.slot j (b + o))
                      st := st'
                      srcMap := srcMap.push (sb ||| st.viaParam[j]!)
                    else srcMap := srcMap.push (hop1.getD k 0)
                  | none => srcMap := srcMap.push (hop1.getD k 0)
                else srcMap := srcMap.push (hop1.getD k 0)
            let mapSrc (m : Nat) : Nat := Id.run do
              let mut r := 0
              for i in [0:srcMap.size] do
                if m &&& (1 <<< i) != 0 then r := r ||| srcMap[i]!
              return r
            let worst := (List.range sm.numVals).foldl (fun acc k => acc ||| valMask[k]! ||| reach[k]!) 0
            let retM := if sm.final then mapSrc sm.toRet else worst
            let unkM := if sm.final then mapSrc sm.toUnknown else worst
            st := st.store 0 none none none unkM
              s!"passes a stackAlloc-derived pointer to outlined helper `{lbl}` that may store it into unknown memory"
            -- Frame-access check of the callee's accesses through the caller's arguments.
            let whyCall := s!"passes a stackAlloc-derived pointer to outlined helper `{sm.name}` " ++
              "that may access memory outside its stackAlloc buffer"
            let argFact := argFact0
            -- Its summary is the culprit: an auto-outlined callee may be inlined instead.
            let cul : Option Name := if sm.decl.isAnonymous then none else some sm.decl
            if sm.final then
              for (x, r?) in sm.accesses do
                match sm.srcs[x]?, r? with
                | some (.param k), some (rlo, rhi) =>
                  match argFact k with
                  | some (.ptr (.alloc a) lo hi) =>
                    match allocExt.get? a with
                    | some sz =>
                      if !(0 ≤ lo + rlo && hi + rhi ≤ sz) then
                        st := st.failLayout
                          s!"{whyCall} (argument {k}: offsets [{lo + rlo}, {hi + rhi}) of a {sz}-byte buffer)"
                          true cul
                    | none => st := st.failLayout whyCall (culprit := cul) (direct := isDirectArg k)
                  | some (.ptr (.param j) lo hi) =>
                    if j < nVals then
                      let (st', pb) := st.bitOf (.param j)
                      st := st'.recordAcc (Nat.log2 pb) (some (lo + rlo, hi + rhi))
                    else st := st.accessUnknown (valMask.getD k 0) whyCall cul (direct := isDirectArg k)
                  | _ =>
                    let why := s!"{whyCall} (argument {k} is not one stackAlloc buffer plus a bounded offset)"
                    st := st.accessUnknown (valMask.getD k 0) why cul (direct := isDirectArg k)
                | some (.param k), none =>
                  let why := s!"{whyCall} (it accesses argument {k} at offsets it cannot bound)"
                  match argFact k with
                  | some (.ptr (.alloc _) _ _) =>
                    -- Provably one of OUR buffers, accessed at unbounded offsets: definite.
                    st := st.failLayout why true cul
                  | _ => st := st.accessUnknown (valMask.getD k 0) why cul (direct := isDirectArg k)
                | src?, _ =>
                  let what := match src? with
                    | some (.slot k o) => s!"the pointer it loads from argument {k} at offset {o}"
                    | some (.reach1 k) => s!"a pointer it loads from argument {k} at an unknown offset"
                    | some (.deep k) => s!"a pointer reachable from argument {k}"
                    | _ => "a pointer it derives from its arguments"
                  let why := s!"{whyCall} (through {what})"
                  st := st.accessUnknown (srcMap.getD x 0) why cul
            else
              st := st.accessUnknown worst whyCall cul (direct := args.any (directFrame.contains ·))
            if sm.final then
              for (x, off?, m) in sm.toMem do
                for i in [0:sm.srcs.size] do
                  if m &&& (1 <<< i) != 0 then
                    if let .param k := sm.srcs[i]! then
                      if k < directCnt then
                        let ak := args.getD k 0
                        if st.hasFrame (st.mask ak) || directFrame.contains ak then
                          st := st.access (st.mask ak) (facts.get? ak) allocExt 0 (some 1) whyAcc
                            (direct := directFrame.contains ak)
                let mm := mapSrc m
                let baseM := srcMap.getD x 0
                -- Exact offsets are only recorded for stores through a value parameter itself.
                let j := match sm.srcs[x]? with | some (.param j) => j | _ => sm.numVals
                let whyMem := s!"passes a stackAlloc-derived pointer to outlined helper `{lbl}` " ++
                  "that stores it outside the caller frame"
                if j ≥ sm.numVals then
                  st := st.store baseM none none none mm whyMem
                else
                  let argJ? : Option VReg := if j < directCnt then some (args.getD j 0) else none
                  let lOff? : Option Int := do
                    let a ← argJ?
                    let b ← soff.get? a
                    let o ← off?
                    pure (b + o)
                  let pOff? : Option (Nat × Int) := do
                    let a ← argJ?
                    let (k, b) ← poff.get? a
                    let o ← off?
                    pure (k, b + o)
                  st := st.store baseM lOff? pOff? (if off?.isSome then some 8 else none) mm whyMem
            if sm.fallible then
              if let some r := d? then
                let old := callRet.getD r 0
                if old ||| retM != old then
                  callRet := callRet.insert r (old ||| retM)
                  st := { st with changed := true }
              if sm.usesPack then
                match packBase? with
                | some pb =>
                  match escWordRange (pb + sm.retPackOff) 8 with
                  | some ws =>
                    for w in ws do
                      let (ws', c) := EscAbs.orInto st.words w retM
                      st := { st with words := ws', changed := st.changed || c }
                  | none => pure ()
                | none =>
                  st := st.store 0 none none none retM
                    s!"receives a stackAlloc-derived pointer from outlined helper `{lbl}` through an unknown slot"
              else
                let outArg := args.back?.getD 0
                st := st.store (st.mask outArg) (soff.get? outArg) none (some 8) retM
                  s!"receives a stackAlloc-derived pointer from outlined helper `{lbl}` into memory outside its frame"
            else if let some d := d? then
              st := st.join d retM
        | _ => pure ()
      -- Block-parameter (phi) edges.
      for (tgt, args) in termEdges blk.term do
        if let some ps := blkParams.get? tgt then
          for i in [0:min ps.size args.size] do
            st := st.join ps[i]! (st.mask args[i]!)
      match blk.term with
      | .ret rv =>
        let m := st.mask rv
        if st.hasFrame m then
          st := st.fail "returns a stackAlloc-derived pointer"
        if st.retMask ||| m != st.retMask then st := { st with retMask := st.retMask ||| m, changed := true }
      | _ => pure ()
  if st.changed || st.deferUnk then
    st := st.failLayout "stack-escape analysis did not converge (stackAlloc-derived pointer provenance unknown)"
      (definite := true)
  -- Result = value parameter `k` plus a bounded offset on every return path?
  let mut retFacts : Array (Option IvFact) := #[]
  for blk in f.blocks do
    match outPtr? with
    | some (outReg, outOff) =>
      for s in blk.stmts do
        if let .store _ base off v := s then
          if base == outReg && off == outOff then retFacts := retFacts.push (facts.get? v)
    | none => if let .ret rv := blk.term then retFacts := retFacts.push (facts.get? rv)
  let retJoin : Option IvFact := match retFacts[0]? with
    | none => none
    | some r0 => retFacts.foldl (init := r0) fun acc x =>
      match acc, x with
      | some a, some b => IvFact.join a b
      | _, _ => none
  let retPtr : Option (Nat × Int × Int) := match retJoin with
    | some (.ptr (.param k) lo hi) => some (k, lo, hi)
    | _ => none
  let init : InitInfo :=
    if layoutOnly || st.escape.isSome then {}
    else uninitZeroWords f valRegs st facts allocExt summaries
  let clear (m : Nat) : Nat := natAndNot m st.frameBits
  let summary : EscSummary := { shape with
    deepReads := init.deepReads
    reads := init.reads
    mustWrites := init.mustWrites
    retPtr
    final := true
    srcs := st.srcs
    toRet := clear st.retMask
    toUnknown := clear st.unknownSt
    toMem := st.toMem.fold (fun acc (x, off?) m => acc.push (x, off?, clear m)) #[]
    accesses := st.acc.fold (fun acc x r => acc.push (x, r)) #[] }
  let escape? := if layoutOnly && !st.layoutIssues.isEmpty then
      some ("; ".intercalate st.layoutIssues.toList, true, st.culprit)
    else st.escape.map (·, st.layoutEsc, st.culprit)
  return (escape?, summary, init.zeroWords)

/-- Marker of a frame-access failure that `lowerEntrypoint` retries with the named auto-outlined
    callee inlined (never shown to users: a failed retry throws the message before it). -/
private def inlineRetryTag : String := "[lean-svm inline-retry: "

/-- Smart compiler-driven outlining decision:
    Automatically outlines shared helpers (`calls >= 2 && (size >= 18 || containsSyscall)`)
    and large handlers (`size >= 48`) into 1-CU sBPF `call` frames WITHOUT `@[noinline]`,
    NEVER auto-outlining any helper (`SolanaM Unit` or value-returning) whose `stackAlloc`-derived
    pointers may escape its frame (`mayEscape`, i.e. `codeMayEscapeStackAlloc`). -/
private def shouldAutoOutline (env : Environment) (callCounts : Std.HashMap Name Nat) (d : Decl .pure)
    (mayEscape : Code .pure → Bool) : Bool :=
  let n := d.name
  let ns := n.toString
  if shouldInlineSmallHelper callCounts n then false
  else if ns.startsWith "UInt" || ns.startsWith "Bool." || ns.startsWith "Nat." ||
          ns.startsWith "Decidable." || ns.startsWith "LeanSVM.raw" || ns.startsWith "LeanSVM.sys" ||
          ns.startsWith "LeanSVM.load" || ns.startsWith "LeanSVM.store" ||
          ns.startsWith "LeanSVM.checked" || ns.startsWith "LeanSVM.SolanaM." ||
          ns.startsWith "LeanSVM.stackAlloc" || ns.startsWith "LeanSVM.Input.parse" ||
          (ns.startsWith "LeanSVM.AccountView." && n != `LeanSVM.AccountView.nextCursor) then
    false
  else if Lean.Compiler.hasNoInlineAttribute env n ||
          Lean.Compiler.hasNoInlineAttribute env (stripRedArg n).1 ||
          ns.endsWith "isqrt64" then
    true
  else
    match d.value with
    | .code body =>
      let sz := codeSize body
      let cnt := callCounts.getD n 0
      let bySize := (cnt >= 5 && sz >= 12) || (cnt >= 2 && (sz >= 16 || containsSyscall body)) || sz >= 44
      bySize && !mayEscape body
    | .extern _ => false

/-- Compute multi-register `ValLayout` for every parameter of `d` and the total flat `VReg` count.
    Returns `none` if any parameter has an unrepresentable type. -/
private def computeParamLayouts? (env : Environment) (d : Decl .pure) : Option (Array ValLayout × Nat) := Id.run do
  let mut layouts : Array ValLayout := #[]
  let mut totalRegs : Nat := 0
  for p in d.params do
    match computeLayout? env p.type with
    | some l =>
      layouts := layouts.push l
      totalRegs := totalRegs + l.width
    | none => return none
  return some (layouts, totalRegs)

private def isInfallibleSvmHelper (env : Environment) (d : Decl .pure) : Bool :=
  match computeParamLayouts? env d with
  | none => false
  | some (_, cnt) =>
    if cnt > 12 then false
    else
      match d.value with
      | .code body => isSvmStepScalarType d.type && !codeMayFail env body
      | _ => false

private def isFallibleSvmHelper (env : Environment) (d : Decl .pure) : Bool :=
  match computeParamLayouts? env d with
  | none => false
  | some (_, cnt) =>
    if cnt > 12 then false
    else
      match d.value with
      | .code body => isSvmStepScalarType d.type && codeMayFail env body
      | _ => false

private def isScalarHelper (env : Environment) (d : Decl .pure) : Bool :=
  match computeParamLayouts? env d with
  | none => false
  | some (_, cnt) =>
    if cnt >= 1 && cnt <= 12 && isScalarType d.type then
      match d.value with
      | .code body => !codeMayFail env body
      | _ => false
    else false

private def isSvmUnitHelper (env : Environment) (d : Decl .pure) : Bool :=
  match computeParamLayouts? env d with
  | none => false
  | some (_, cnt) => cnt <= 12 && isSvmStepUnitType d.type

private def liftUnpack {α : Type} (res : Except String α) : LowerM α :=
  match res with
  | .ok a => pure a
  | .error e => throw e

/-- Every declaration referenced by a `const` let-value anywhere in `c`. -/
private partial def codeConstRefs (c : Code .pure) (acc : Array Name := #[]) : Array Name :=
  match c with
  | .let d k =>
    let acc := match d.value with | .const n _ _ _ => acc.push n | _ => acc
    codeConstRefs k acc
  | .jp d k | .fun d k _ => codeConstRefs k (codeConstRefs d.value acc)
  | .cases cs => cs.alts.foldl (init := acc) fun acc a =>
    match a with
    | .alt _ _ body _ | .default body | .ctorAlt _ body _ => codeConstRefs body acc
  | _ => acc

/-- Whether declaration `n` can reach itself through `const` references in LCNF (comparing
    modulo `._redArg`). Fail-safe: `true` once the bounded search budget is exhausted. -/
private def declReachesSelf (env : Environment) (n : Name) : Bool := Id.run do
  let target := (stripRedArg n).1
  let mut work : Array Name := #[n]
  let mut seen : Std.HashSet Name := ({} : Std.HashSet Name).insert n
  let mut budget : Nat := 4096
  while !work.isEmpty do
    if budget == 0 then return true
    budget := budget - 1
    let cur := work.back!
    work := work.pop
    if let some d := lookupDecl? env cur then
      if let .code body := d.value then
        for c in codeConstRefs body do
          if (stripRedArg c).1 == target then return true
          if !seen.contains c then
            seen := seen.insert c
            work := work.push c
  return false

/-- Hardware intrinsics whose `Runtime.lean` model may return `SvmStep.err` in situations where
    compiled sBPF traps instead (Agave `SyscallError` → VM abort, e.g. `sysSha256` on bad
    pointers, overlapping `sysMemcpy`, `sysGetClock` into the input region). Fail-safe: every
    intrinsic EXCEPT those whose model provably never returns `.err`. -/
def isTrapCapableIntrinsic (baseName : Name) : Bool :=
  (hardwareIntrinsicRuntimeArity? baseName).isSome &&
  !(baseName == ``LeanSVM.rawLoadU8 || baseName == ``LeanSVM.rawLoadU16 ||
    baseName == ``LeanSVM.rawLoadU32 || baseName == ``LeanSVM.rawLoadU64 ||
    baseName == ``LeanSVM.rawStoreU8 || baseName == ``LeanSVM.rawStoreU16 ||
    baseName == ``LeanSVM.rawStoreU32 || baseName == ``LeanSVM.rawStoreU64 ||
    baseName == ``LeanSVM.rawStackAlloc || baseName == ``LeanSVM.sysLog ||
    baseName == ``LeanSVM.sysLog64 || baseName == ``LeanSVM.sysLogComputeUnits ||
    baseName == ``LeanSVM.sysMemset || baseName == ``LeanSVM.sysTryFindProgramAddress ||
    baseName == ``LeanSVM.sysInvokeSignedC)

/-- Conservatively check whether `c` (transitively through called declarations) invokes a
    trap-capable hardware intrinsic: worklist reachability over `const` references with a global
    visited set. Fail-safe `true` once the search budget is exhausted. -/
private def codeMayTrapErr (env : Environment) (c : Code .pure) (budget : Nat := 20000) : Bool := Id.run do
  let mut work : Array Name := codeConstRefs c
  let mut seen : Std.HashSet Name := {}
  let mut budget := budget
  while !work.isEmpty do
    let n := work.back!
    work := work.pop
    if seen.contains n then continue
    seen := seen.insert n
    if budget == 0 then return true
    budget := budget - 1
    let (baseName, _) := stripRedArg n
    if isTrapCapableIntrinsic baseName then return true
    if (hardwareIntrinsicRuntimeArity? baseName).isSome then continue
    if let some d := lookupDecl? env n then
      if let .code body := d.value then
        work := codeConstRefs body work
  return false

/-- Can a runtime value of LCNF type `ty` contain an `SvmStep` (e.g. the `.ok` payload of a
    `SolanaM Box` / `SolanaM (SvmStep α)` wrapper, Grok R45 F2)? Erased types and the
    scalar/pointer/state shapes never do; any other inductive is decided by its constructor field
    types; type aliases are unfolded. Anything unrecognized (`lcAny`, functions, type variables,
    an exhausted `fuel`) fails safe: `true`. -/
private partial def typeMayHoldSvmStep (env : Environment) (ty : Expr) (fuel : Nat := 32)
    (seen : Std.HashSet Name := {}) : Bool :=
  let ty := ty.consumeMData
  if fuel == 0 then true
  else if (ty.find? fun e => e.isConstOf ``LeanSVM.SvmStep).isSome then true
  else if isErasedType ty || ty.isSort then false
  else match ty.getAppFn with
    | .bvar _ => false -- a type parameter: its instantiation was already scanned above
    | .const n us =>
      if n == ``Nat || n == ``Int || n == ``Bool || n == ``UInt8 || n == ``UInt16 ||
          n == ``UInt32 || n == ``UInt64 || n == ``USize || n == ``Fin || n == ``BitVec ||
          n == ``Char || n == ``String || n == ``Float || seen.contains n then false
      else match env.find? n with
        | some (.inductInfo iv) =>
          let seen := seen.insert n
          iv.ctors.any fun c =>
            match env.find? c with
            | some (.ctorInfo cv) =>
              let rec fields : Expr → Bool
                | .forallE _ d b _ => typeMayHoldSvmStep env d (fuel - 1) seen || fields b
                | _ => false
              fields cv.type
            | _ => true
        | some (.defnInfo dv) =>
          typeMayHoldSvmStep env ((dv.value.instantiateLevelParams dv.levelParams us).beta
            ty.getAppArgs) (fuel - 1) seen
        | _ => true
    | _ => true

/-- Mark `fid` as possibly carrying a hardware-syscall `.err` originating from `origin`. -/
private def markTrapErrVar (fid : FVarId) (origin : Name) : LowerM Unit :=
  modify fun st =>
    if st.trapErrVars.contains fid then st else { st with trapErrVars := st.trapErrVars.insert fid origin }

/-- Item-3 bookkeeping for `let decl := value` (lean-svm#48): mark `decl` when its value may
    carry a hardware-syscall `SvmStep.err` (a trap-capable intrinsic, a call into a declaration
    that may invoke one, or ANY value built from a marked variable: a copy, a projection, a
    constructor wrapping it, or the result of a helper/function receiving it, e.g. an identity
    `SvmStep` wrapper (Grok R45 F2)), and mark callee parameters receiving marked arguments (so a
    helper that branches on its `SvmStep` argument is checked too). -/
private def noteTrapErrLet (decl : LetDecl .pure) : LowerM Unit := do
  let st ← get
  let markedArg? (args : Array (Arg .pure)) : Option Name :=
    args.findSome? fun a => match a with | .fvar f => st.trapErrVars.get? f | _ => none
  match decl.value with
  | .const n _ args _ =>
    let (baseName, _) := stripRedArg n
    if isTrapCapableIntrinsic baseName then markTrapErrVar decl.fvarId baseName
    else if (hardwareIntrinsicRuntimeArity? baseName).isNone then
      if let some d := lookupDecl? st.env n then
        let r ← match st.trapDeclCache.get? n with
          | some r => pure r
          | none =>
            let r := match d.value with
              | .code body => codeMayTrapErr st.env body
              | .extern _ => false
            modify fun st => { st with trapDeclCache := st.trapDeclCache.insert n r }
            pure r
        if r then markTrapErrVar decl.fvarId n
        for i in [0:min args.size d.params.size] do
          if let .fvar a := args[i]! then
            if let some o := st.trapErrVars.get? a then markTrapErrVar d.params[i]!.fvarId o
    if let some o := markedArg? args then markTrapErrVar decl.fvarId o
  | .fvar f args =>
    if let some o := st.trapErrVars.get? f <|> markedArg? args then markTrapErrVar decl.fvarId o
  | .proj _ _ struct _ =>
    if let some o := st.trapErrVars.get? struct then markTrapErrVar decl.fvarId o
  | _ => pure ()

/-- `body` (the `SvmStep.err` alternative of a `cases` on `discr`, binding fields `params`) is
    the standard monadic error propagation: re-return the discriminant, rebuild
    `SvmStep.err code st` from the alternative's own `code` field, or be unreachable. When the
    return goes straight to the entrypoint exit (`atEntryExit`), the `SolanaM.runEntry` shapes
    `return code` / `return (code, st)` are accepted too: the (non-zero) error code becomes the
    failing exit code, just as the compiled program fails by aborting. -/
private def isStdErrPropagation (discr : FVarId) (params : Array (Param .pure)) (body : Code .pure)
    (atEntryExit : Bool) : Bool :=
  let isCode (a : Arg .pure) : Bool :=
    match a, params[0]? with
    | .fvar c, some p => c == p.fvarId
    | _, _ => false
  let firstRuntimeArgIsCode (args : Array (Arg .pure)) : Bool :=
    match (args.filter fun a => match a with | .fvar _ => true | _ => false)[0]? with
    | some a => isCode a
    | none => false
  match body with
  | .return fid => fid == discr || (atEntryExit && isCode (.fvar fid))
  | .unreach _ => true
  | .let d (.return fid) =>
    fid == d.fvarId &&
    match d.value with
    | .const n _ args _ =>
      ((stripRedArg n).1 == ``LeanSVM.SvmStep.err && firstRuntimeArgIsCode args) ||
      (atEntryExit && n == ``Prod.mk && firstRuntimeArgIsCode args)
    | .fvar f args => args.isEmpty && f == discr
    | _ => false
  | _ => false

/-- Fail closed (lean-svm#48 item 3) when a `cases` on an `SvmStep` that may carry a hardware-
    syscall error handles `.err` with anything but standard propagation: compiled sBPF aborts the
    VM on that syscall error, so the recovery branch would otherwise be silently deleted. -/
private def checkTrapErrAlts (env : Environment) (cs : Cases .pure) (origin : Name)
    (atEntryExit : Bool) : LowerM Unit := do
  let errIdx := getCtorIdx env ``LeanSVM.SvmStep.err
  let isErrAlt (a : Alt .pure) : Bool :=
    match a with
    | .alt c _ _ _ => getCtorIdx env c == errIdx
    | .ctorAlt info _ _ => info.cidx == errIdx
    | .default _ => false
  let hasExplicitErr := cs.alts.any isErrAlt
  for a in cs.alts do
    let ok := match a with
      | .alt c params body _ =>
        getCtorIdx env c != errIdx || isStdErrPropagation cs.discr params body atEntryExit
      | .ctorAlt info body _ => info.cidx != errIdx || isStdErrPropagation cs.discr #[] body atEntryExit
      | .default body => hasExplicitErr || isStdErrPropagation cs.discr #[] body atEntryExit
    unless ok do
      throw (s!"unsupported recovery from a hardware syscall error: a `match` on the `SvmStep` result of " ++
        s!"`{origin}` handles `.err` without propagating it, but `{origin}` (directly or through a " ++
        "trapping syscall it calls, e.g. sysSha256/sysGetClock/sysMemcpy) makes compiled sBPF ABORT the " ++
        "transaction (`SyscallError`) instead of returning `.err`, so the recovery branch would be silently " ++
        "deleted; propagate the error (`let x ← ...` / `return .err e`) instead")

/-- `shouldAutoOutline` with the escape verdict computed lazily (only for size-qualifying
    candidates) and memoized per declaration. -/
private def shouldAutoOutlineM (d : Decl .pure) : LowerM Bool := do
  let st ← get
  let cached := st.stackEscCache.get? d.name
  let decision := shouldAutoOutline st.env st.callCounts d fun body =>
    match cached with
    | some b => b
    | none => codeMayEscapeStackAlloc st.env body
  if cached.isNone && decision != shouldAutoOutline st.env st.callCounts d (fun _ => false) then
    -- The escape verdict was decisive (and thus computed): it was `true`.
    modify fun st => { st with stackEscCache := st.stackEscCache.insert d.name true }
  else if cached.isNone && decision then
    modify fun st => { st with stackEscCache := st.stackEscCache.insert d.name false }
  return decision

/-- `cs` (a `cases` on an `SvmStep`) handles `.err` with anything but standard propagation. -/
private def hasNonStdErrAlt (env : Environment) (cs : Cases .pure) : Bool :=
  let errIdx := getCtorIdx env ``LeanSVM.SvmStep.err
  let hasExplicitErr := cs.alts.any fun a =>
    match a with
    | .alt c _ _ _ => getCtorIdx env c == errIdx
    | .ctorAlt info _ _ => info.cidx == errIdx
    | .default _ => false
  cs.alts.any fun a =>
    match a with
    | .alt c params body _ => getCtorIdx env c == errIdx && !isStdErrPropagation cs.discr params body false
    | .ctorAlt info body _ => info.cidx == errIdx && !isStdErrPropagation cs.discr #[] body false
    | .default body => !hasExplicitErr && !isStdErrPropagation cs.discr #[] body false

/-- State of `trapTaintRecovers`: fvars that may carry the tainted `SvmStep`, join-point
    parameters in scope, visited `(callee, tainted parameter indices)` pairs, callee budget. -/
private structure TrapTaintSt where
  taint    : Std.HashSet FVarId := {}
  jpParams : Std.HashMap FVarId (Array FVarId) := {}
  visited  : Std.HashSet (Name × List Nat) := {}
  budget   : Nat := 2000

/-- Static `trapErrVars` closure for a body lowered ELSEWHERE (e.g. an outlined helper compiled at
    an earlier call site): does `c` branch with a non-standard `.err` alternative on an `SvmStep`
    derived from a tainted fvar? Taint flows through copies, projections, constructor/function
    applications, join-point arguments, fields of non-`SvmStep` `cases`, `.ok` payloads whose type
    may hold an `SvmStep` (`typeMayHoldSvmStep`), and into the parameters of called declarations
    (recursively; budget exhaustion fails closed). Join points are walked after their
    continuation, so every `jmp` has been seen first (Grok R45 F2). -/
private partial def trapTaintRecovers (env : Environment) (c : Code .pure) : StateM TrapTaintSt Bool := do
  match c with
  | .let d k =>
    let st ← get
    let isT (a : Arg .pure) : Bool := match a with | .fvar f => st.taint.contains f | _ => false
    let tainted := match d.value with
      | .const _ _ args _ => args.any isT
      | .fvar f args => st.taint.contains f || args.any isT
      | .proj _ _ struct _ => st.taint.contains struct
      | _ => false
    if tainted then
      modify fun st => { st with taint := st.taint.insert d.fvarId }
      if let .const n _ args _ := d.value then
        if let some cd := lookupDecl? env n then
          if let .code body := cd.value then
            let idxs := (List.range (min args.size cd.params.size)).filter fun i => isT args[i]!
            let st ← get
            if !idxs.isEmpty && !st.visited.contains (n, idxs) then
              if st.budget == 0 then return true
              set { st with
                visited := st.visited.insert (n, idxs), budget := st.budget - 1
                taint := idxs.foldl (fun t i => t.insert (cd.params[i]! : Param .pure).fvarId) st.taint }
              if ← trapTaintRecovers env body then return true
    trapTaintRecovers env k
  | .jp d k =>
    modify fun st => { st with jpParams := st.jpParams.insert d.fvarId (d.params.map (·.fvarId)) }
    if ← trapTaintRecovers env k then return true
    trapTaintRecovers env d.value
  | .fun d k =>
    if ← trapTaintRecovers env k then return true
    trapTaintRecovers env d.value
  | .jmp f args =>
    let st ← get
    if let some ps := st.jpParams.get? f then
      for i in [0:min ps.size args.size] do
        if let .fvar a := args[i]! then
          if st.taint.contains a then modify fun st => { st with taint := st.taint.insert ps[i]! }
    return false
  | .cases cs =>
    if (← get).taint.contains cs.discr then
      if cs.typeName == ``LeanSVM.SvmStep then
        if hasNonStdErrAlt env cs then return true
        for a in cs.alts do
          if let .alt c ps _ _ := a then
            if getCtorIdx env c == getCtorIdx env ``LeanSVM.SvmStep.ok then
              if let some p := ps[0]? then
                if typeMayHoldSvmStep env p.type then
                  modify fun st => { st with taint := st.taint.insert p.fvarId }
      else
        for a in cs.alts do
          if let .alt _ ps _ _ := a then
            modify fun st => { st with taint := ps.foldl (fun t p => t.insert p.fvarId) st.taint }
    for a in cs.alts do
      match a with
      | .alt _ _ body _ | .default body | .ctorAlt _ body _ =>
        if ← trapTaintRecovers env body then return true
    return false
  | _ => return false

/-- Item 3 at call sites: a helper receiving a possibly-trapping `SvmStep` argument must not
    recover from its `.err`, directly or through anything derived from it (checked on the callee
    body, also when it was outlined earlier). -/
private def checkTrapErrArgs (decl : LetDecl .pure) : LowerM Unit := do
  let st ← get
  let .const n _ args _ := decl.value | return
  let some d := lookupDecl? st.env n | return
  let .code body := d.value | return
  let mut seeds : Std.HashSet FVarId := {}
  let mut idxs : List Nat := []
  let mut origin? : Option Name := none
  for i in [0:min args.size d.params.size] do
    if let .fvar a := args[i]! then
      if let some o := st.trapErrVars.get? a then
        seeds := seeds.insert d.params[i]!.fvarId
        idxs := idxs ++ [i]
        origin? := origin? <|> some o
  let some origin := origin? | return
  let init : TrapTaintSt := { taint := seeds, visited := ({} : Std.HashSet _).insert (n, idxs) }
  let (bad, _) := (trapTaintRecovers st.env body).run init
  if bad then
    throw (s!"unsupported recovery from a hardware syscall error: `{n}` recovers from `.err` of " ++
      s!"its `SvmStep` argument (or a value derived from it), which may be the result of `{origin}`; " ++
      "compiled sBPF ABORTS the transaction on that syscall error instead of returning `.err`")

/-- Lower LCNF `Code .pure` into `SbfIR` blocks.
    `onReturn` handles `.return fvar` (either exiting the entrypoint or jumping to an inlined caller's continuation). -/
partial def lowerCode
    (code : Code .pure)
    (envMap : Std.HashMap FVarId Val)
    (sEnv : Std.HashMap FVarId STree)
    (jpMap : Std.HashMap FVarId JpInfo)
    (onReturn : Val → STree → LowerM Unit)
    (fuel : Nat := 128)
    (isDirectEntryRet : Bool := false) : LowerM Unit := do
  if fuel == 0 then
    throw "inlining/lowering fuel exhausted (possible unbounded non-tail recursion)"
  let env := (← get).env

  match code with
  | .return fid =>
    let v := envMap.getD fid .erased
    let st := sEnv.getD fid .none
    let _ ← checkSTreeLive st "return"
    onReturn v st

  | .unreach _ =>
    setTerm .unreach

  | .let decl k =>
    noteTrapErrLet decl
    checkTrapErrArgs decl
    let (val, sVal) : Val × STree ← match decl.value with
      | .erased => pure (.erased, .none)
      | .lit litVal =>
        let v ← match litVal with
          | .nat n     => pure (.natLit n)
          | .uint8 v   => pure (.reg (← emitConst v.toUInt64))
          | .uint16 v  => pure (.reg (← emitConst v.toUInt64))
          | .uint32 v  => pure (.reg (← emitConst v.toUInt64))
          | .uint64 v  => pure (.reg (← emitConst v))
          | .usize v   => pure (.reg (← emitConst v))
          | .str s     =>
            let (off, len) ← internString s
            pure (.strLit off len)
        pure (v, .none)
      | .proj _ idx structFid _ =>
        let pST := (sEnv.getD structFid .none).field idx
        let v ← match envMap.getD structFid .erased with
          | .structVal fields =>
            if h : idx < fields.size then pure fields[idx]
            else if isErasedType decl.type then pure .erased
            else throw s!"cannot project out-of-range field {idx} from structVal (size={fields.size})"
          | .ctorVal _ fields =>
            if h : idx < fields.size then pure fields[idx]
            else if isErasedType decl.type then pure .erased
            else throw s!"cannot project out-of-range field {idx} from ctorVal (size={fields.size})"
          | .dynCtor _ payloads ctorLayouts? =>
            if isErasedType decl.type then pure .erased
            else if let some cls := ctorLayouts? then
              if h1 : cls.size == 1 then
                let fls := cls[0]!
                if h2 : idx < fls.size then
                  let (vals, _) ← liftUnpack (unpackListFromRegs fls.toList payloads 0)
                  pure (vals.toArray[idx]!)
                else
                  throw s!"cannot project out-of-range field {idx} from dynCtor layout (size={fls.size})"
              else if h : idx < payloads.size then
                -- Fallback for raw `.proj` on multi-ctor `dynCtor` (only sound for scalar field!)
                match computeLayout? env decl.type with
                | some .scalar | some .enumTag => pure (.reg payloads[idx])
                | some .erased => pure .erased
                | _ => throw s!"cannot project non-scalar field {idx} (type `{decl.type}`) directly from dynCtor"
              else
                throw s!"cannot project field {idx} from dynCtor (only {payloads.size} payload regs)"
            else if h : idx < payloads.size then
              match computeLayout? env decl.type with
              | some .scalar | some .enumTag => pure (.reg payloads[idx])
              | some .erased => pure .erased
              | _ => throw s!"cannot project non-scalar field {idx} (type `{decl.type}`) directly from untyped dynCtor"
            else
              throw s!"cannot project field {idx} from dynCtor (only {payloads.size} payload regs)"
          | .erased =>
            if isErasedType decl.type then pure .erased
            else throw s!"cannot project non-erased field {idx} (type `{decl.type}`) from erased value"
          | .reg r =>
            if isErasedType decl.type then pure .erased
            else if idx == 0 then
              match computeLayout? env decl.type with
              | some l =>
                if l.width <= 1 then pure (.reg r)
                else throw s!"cannot project multi-register field 0 (type `{decl.type}`, width={l.width}) from scalar reg v{r}"
              | none => throw s!"cannot project unrepresentable field 0 (type `{decl.type}`) from scalar reg v{r}"
            else throw s!"cannot project field {idx} from scalar register v{r}"
          | other => throw s!"cannot project field {idx} from {repr other}"
        pure (v, pST)
      | .fvar fid args =>
        if args.isEmpty then
          pure (envMap.getD fid .erased, sEnv.getD fid .none)
        else
          match envMap.getD fid .erased with
          | .fnRef fnName | .structVal #[.fnRef fnName] =>
            -- Static zero-allocation dispatch for known function references (e.g. custom `BEq` in `bne`)!
            lowerCode (.let { decl with value := .const fnName [] args } k) envMap sEnv jpMap onReturn (fuel - 1) isDirectEntryRet
            return ()
          | _ =>
            throw s!"dynamic closure call to fvar {fid.name} is not supported in zero-allocation sBPF"
      | .const declName _ args _ =>
        let argVals := args.map (lowerArg envMap)
        -- 0. Recognize 0-arg references to builtin scalar `BEq`/`DecidableEq` primitives as `.fnRef`
        if args.isEmpty && isBuiltinScalarBEq declName then
          pure (.fnRef declName, .none)
        else
        -- 1. Check recognized primitives & hardware intrinsics first
        match ← tryLowerPrimitive declName argVals with
        | some v =>
          let (baseName, _) := stripRedArg declName
          if (hardwareIntrinsicRuntimeArity? baseName).isSome then
            let _ ← checkArgsStateLinear args none sEnv s!"hardware intrinsic `{baseName}`" (requireState := true)
            let tNew ← freshStateTok
            modify fun st => { st with curStateTok := some tNew }
            pure (v, .svmStep .none tNew)
          else if baseName == ``LeanSVM.SolanaM.fail then
            let _ ← checkArgsStateLinear args none sEnv "`SolanaM.fail`" (requireState := true)
            let st := match (← get).curStateTok with | some t => STree.svmStep .none t | none => .none
            pure (v, st)
          else if baseName == ``LeanSVM.SvmState.mk then
            pure (v, .none)
          else
            let _ ← checkArgsStateLinear args none sEnv s!"primitive `{baseName}`"
            pure (v, .none)
        | none =>
          -- 2. Check if it is an inductive constructor (zero-heap SROA / unboxed ctorVal!)
          if isCtor env declName then
            let tag := getCtorIdx env declName
            -- Count how many constructors this inductive has
            let numCtors :=
              match env.find? declName with
              | some (.ctorInfo ci) =>
                match env.find? ci.induct with
                | some (.inductInfo ii) => ii.ctors.length
                | _ => 2
              | _ => 2
            -- Strip erased type-parameter prefix args of constructor (`ci.numParams`)
            let (numParams, fieldTys?) :=
              match env.find? declName with
              | some (.ctorInfo ci) =>
                let tyArgs := (args.extract 0 ci.numParams).map fun
                  | .type e => e
                  | _ => .bvar 0
                (ci.numParams, some (ctorFieldTypes ci.type ci.numParams tyArgs))
              | _ => (0, none)
            let fieldArgs := args.extract numParams args.size
            let _ ← checkArgsStateLinear fieldArgs fieldTys? sEnv s!"constructor `{declName}`"
            let ctorST : STree :=
              if declName == ``LeanSVM.SvmStep.ok || declName == ``LeanSVM.SvmStep.err then
                match (argSTree sEnv (fieldArgs.getD 1 .erased)).tokens[0]? with
                | some t =>
                  let valST := if declName == ``LeanSVM.SvmStep.ok then argSTree sEnv (fieldArgs.getD 0 .erased) else .none
                  .svmStep valST t
                | none => .none
              else
                let fsts := fieldArgs.map (argSTree sEnv)
                if fsts.any (·.hasToken) then .node fsts else .none
            let fields := argVals.extract numParams argVals.size
            if numCtors == 1 then
              pure (.structVal fields, ctorST)
            else
              pure (.ctorVal tag fields, ctorST)
          else
            -- 3. Check for tail-recursive self-call inside a recursive loop!
            let recLoop? := (← get).activeRecLoops.find? (fun e => e.1 == declName)
            match recLoop?, k with
            | some (_, loopBlk, _, paramLayouts), .return retFid =>
              if retFid == decl.fvarId then
                let recParamTys? := (lookupDecl? env declName).map (·.params.map (·.type))
                let _ ← checkArgsStateLinear args recParamTys? sEnv s!"tail call `{declName}`"
                -- TAIL CALL! Jump straight back to `loopBlk` with multi-register flattened args (0 call, 0 stack!)
                let mut jmpArgs : Array VReg := #[]
                for idx in [0:paramLayouts.size] do
                  let v := argVals.getD idx .erased
                  jmpArgs := jmpArgs ++ (← packValToLayout v paramLayouts[idx]!)
                setTerm (.jmp loopBlk jmpArgs)
                return ()
              else
                throw s!"non-tail recursive call to {declName} is not supported in zero-stack sBPF"
            | some _, _ =>
              throw s!"non-tail recursive call to {declName} (continuation is not return)"
            | none, _ =>
              -- 4. Outline pure scalar or `SolanaM Unit` `@[noinline]` helpers as real sBPF internal functions (`call`)
              match lookupDecl? env declName with
              | some calleeDecl =>
                match calleeDecl.value with
                | .code calleeBody =>
                  -- 0-arg reference to a parameterized helper (e.g. `let _x := customBeq` inside a `BEq` instance):
                  -- bind as a static `.fnRef` instead of silently padding missing args with `.erased`!
                  if args.isEmpty && calleeDecl.params.size > 0 then
                    pure (.fnRef declName, .none)
                  else
                  let autoOut ← shouldAutoOutlineM calleeDecl
                  let isSvmUnit := isSvmUnitHelper env calleeDecl
                  let isInfallibleSvm := isInfallibleSvmHelper env calleeDecl
                  let isFallibleSvm := isFallibleSvmHelper env calleeDecl
                  let isScalar := isScalarHelper env calleeDecl
                  -- `@[noinline]` helpers MUST be outlined (escape-gate failures are errors);
                  -- auto-outline candidates failing the gate are inlined instead.
                  let forcedOutline := Lean.Compiler.hasNoInlineAttribute env declName ||
                    Lean.Compiler.hasNoInlineAttribute env (stripRedArg declName).1
                  let wantOutline := autoOut && (isScalar || isSvmUnit || isInfallibleSvm || isFallibleSvm) &&
                    !(← get).outlineRejected.contains declName
                  let fnLabel? : Option String ← if !wantOutline then pure none else do
                    let some (paramLayouts, numValArgs) := computeParamLayouts? env calleeDecl
                      | throw s!"outlined helper '{declName}' has unrepresentable parameter type"
                    let totalPassSlots := numValArgs + (if isFallibleSvm then 1 else 0)
                    let usesPack := totalPassSlots > 5
                    let retPackOff : Int16 := Int16.ofInt ((numValArgs - 4) * 8)
                    match (← get).outlinedNames.get? declName with
                      | some lbl => pure (some lbl)
                      | none =>
                        let snapshot ← get
                        let curSt ← get
                        let idx := curSt.nextHelperId
                        let lbl := s!"fn_{idx}_"
                        let shape : EscSummary :=
                          { name := declName.toString, decl := declName, autoOutlined := !forcedOutline,
                            numVals := numValArgs, usesPack, fallible := isFallibleSvm,
                            retPackOff := if usesPack && isFallibleSvm then retPackOff.toInt else 0 }
                        -- Register the label (so recursive calls emit `call`) together with a
                        -- NON-final worst-case summary for calls made while the body is lowered.
                        set { curSt with
                          nextHelperId := idx + 1
                          outlinedNames := curSt.outlinedNames.insert declName lbl
                          outlinedSummaries := curSt.outlinedSummaries.insert lbl shape
                        }
                        let savedBlocks := (← get).blocks
                        let savedCurBlk := (← get).curBlock
                        let savedNextVReg := (← get).nextVReg
                        let savedStack := (← get).stackAllocBytes
                        let savedRetSlot := (← get).callRetSlotOff?
                        let savedArgsPack := (← get).callArgsPack?
                        let savedAllocExt := (← get).allocExt
                        let savedCurStateTok := (← get).curStateTok
                        let savedCtx ← getInlineCtx
                        modify fun st => { st with
                          blocks := #[], curBlock := 0, nextVReg := 0,
                          stackAllocBytes := 0, callRetSlotOff? := none, allocExt := {},
                          callArgsPack? := none, activeRecLoops := [], inlineStack := [], loopNesting := 0,
                          curStateTok := none
                        }
                        let hEntryBlk ← newBlock #[]
                        switchBlock hEntryBlk
                        let mut hParams : Array VReg := #[]
                        let mut hValRegs : Array VReg := #[]
                        let mut packPtrReg? : Option VReg := none
                        if usesPack then
                          -- First 4 flat register slots arrive in `r1..r4`; `r5` is stack arg-pack pointer!
                          let directCnt := min numValArgs 4
                          for _ in [0:directCnt] do
                            let pr ← freshVReg
                            hParams := hParams.push pr
                            hValRegs := hValRegs.push pr
                          let packReg ← freshVReg
                          hParams := hParams.push packReg
                          packPtrReg? := some packReg
                          for slotIdx in [0:(numValArgs - directCnt)] do
                            let vr ← freshVReg
                            emit (.load .b8 vr packReg (Int16.ofInt (slotIdx * 8)))
                            hValRegs := hValRegs.push vr
                        else
                          for _ in [0:numValArgs] do
                            let pr ← freshVReg
                            hParams := hParams.push pr
                            hValRegs := hValRegs.push pr
                        -- Unpack flat `hValRegs` back into multi-register `Val`s for every parameter!
                        let mut hEnv : Std.HashMap FVarId Val := {}
                        let mut hSEnv : Std.HashMap FVarId STree := {}
                        let mut hPos : Nat := 0
                        let mut hStateParamCnt : Nat := 0
                        for idx in [0:calleeDecl.params.size] do
                          let p := calleeDecl.params[idx]!
                          let (pv, nextPos) ← liftUnpack (unpackValFromRegs paramLayouts[idx]! hValRegs hPos)
                          hEnv := hEnv.insert p.fvarId pv
                          hPos := nextPos
                          if typeMayHoldSvmState env p.type then
                            hStateParamCnt := hStateParamCnt + 1
                            if hStateParamCnt == 1 then
                              let tH ← freshStateTok
                              modify fun st => { st with curStateTok := some tH }
                              hSEnv := hSEnv.insert p.fvarId (STree.forType env p.type tH)
                            else
                              recordStateErr (s!"unsupported multiple `SvmState` parameters in outlined helper " ++
                                s!"`{declName}`: `SvmState` represents a single in-place sBPF machine state")
                        -- For fallible `SolanaM α` helpers, determine `(outPtrReg, outOff)`!
                        let outPtrInfo? : Option (VReg × Int16) ← if isFallibleSvm then
                            match packPtrReg? with
                            | some pr => pure (some (pr, retPackOff))
                            | none =>
                              let op ← freshVReg
                              hParams := hParams.push op
                              pure (some (op, 0))
                          else pure none
                        let helperRet : Val → STree → LowerM Unit :=
                          if isSvmUnit then fun rv _ => lowerEntryReturn rv
                          else if isInfallibleSvm then fun rv _ => do
                            let r ← extractLoopVal rv
                            setTerm (.ret r)
                          else if let some (outPtrReg, outOff) := outPtrInfo? then fun rv _ => do
                            match rv with
                            | .ctorVal 0 fields =>
                              let vr ← valToReg (fields.getD 0 .erased)
                              emit (.store .b8 outPtrReg outOff vr)
                              let z ← emitConst 0
                              setTerm (.ret z)
                            | .ctorVal 1 fields =>
                              let er ← ensureNonZeroErrVal (fields.getD 0 .erased)
                              setTerm (.ret er)
                            | .dynCtor tag payloads _ =>
                              if h : 0 < payloads.size then
                                let okB ← newBlock
                                let errB ← newBlock
                                setTerm (.brCmpImm .eq tag 0 okB #[] errB #[])
                                switchBlock okB
                                emit (.store .b8 outPtrReg outOff payloads[0])
                                let z ← emitConst 0
                                setTerm (.ret z)
                                switchBlock errB
                                let er ← ensureNonZeroErrReg payloads[0]
                                setTerm (.ret er)
                              else
                                throw s!"fallible outlined helper '{declName}' dynamic SvmStep missing payload register"
                            | other =>
                              let vr ← valToReg other
                              emit (.store .b8 outPtrReg outOff vr)
                              let z ← emitConst 0
                              setTerm (.ret z)
                          else fun rv _ => do let r ← valToReg rv; setTerm (.ret r)
                        if containsConst calleeBody declName then
                          let mut loopParams : Array VReg := #[]
                          for _ in [0:numValArgs] do
                            loopParams := loopParams.push (← freshVReg)
                          let mut loopEnv : Std.HashMap FVarId Val := {}
                          let mut lPos : Nat := 0
                          for idx in [0:calleeDecl.params.size] do
                            let (pv, nextPos) ← liftUnpack (unpackValFromRegs paramLayouts[idx]! loopParams lPos)
                            loopEnv := loopEnv.insert calleeDecl.params[idx]!.fvarId pv
                            lPos := nextPos
                          let lBlk ← newBlock loopParams
                          setTerm (.jmp lBlk hValRegs)
                          switchBlock lBlk
                          modify fun st => { st with
                            activeRecLoops := [(declName, lBlk, loopParams, paramLayouts)], loopNesting := 1 }
                          lowerCode calleeBody loopEnv hSEnv {} helperRet (fuel - 1) isSvmUnit
                        else
                          lowerCode calleeBody hEnv hSEnv {} helperRet (fuel - 1) isSvmUnit
                        let hSt ← get
                        let helperFunc : Func := {
                          name := declName.toString
                          labelPrefix := lbl
                          isEntry := false
                          params := hParams
                          blocks := hSt.blocks
                          stackAllocBytes := hSt.stackAllocBytes
                          nextVReg := hSt.nextVReg
                        }
                        -- Soundness gate (#19, hardened for lean-svm#48): reject any outlined helper
                        -- (`SolanaM Unit` or not) through which a `stackAlloc`-derived pointer into its
                        -- own sBPF call frame (dead after return, reused by the next call) may escape:
                        -- returned, stored/copied into caller out-pointers or any non-frame memory
                        -- (incl. phi-merged pointers, memory laundering, and in-progress callees).
                        -- Frame-access gate (Grok R52 `Cx65`): every access through a pointer
                        -- that may point into a stack frame must provably stay inside its
                        -- `stackAlloc` buffer (`EscAbs.access`).
                        let (escape?, summary, zeroWords) :=
                          stackEscapeAnalysis helperFunc hValRegs packPtrReg? outPtrInfo? hSt.outlinedSummaries shape
                            hSt.allocExt
                        -- Fresh-stack zeros (`uninitZeroWords`): a frame byte read before this call
                        -- writes it is zero in `SolanaM`, but stale in a reused sBPF frame.
                        let zeroStmts : Array Stmt := zeroWords.map fun w => .storeStackImm .b8 (Int16.ofInt w) 0
                        let helperFunc : Func := if zeroWords.isEmpty then helperFunc else
                          { helperFunc with blocks := helperFunc.blocks.modify 0 fun b =>
                              { b with stmts := zeroStmts ++ b.stmts } }
                        match escape? with
                        | some (why, isLayout, culprit?) =>
                          if forcedOutline then
                            -- An auto-outlined callee's summary is too coarse here (e.g. a loop bounded
                            -- by this helper's guard): ask `lowerEntrypoint` to retry with it inlined.
                            let retry : String := match culprit? with
                              | some c =>
                                if Lean.Compiler.hasNoInlineAttribute env c ||
                                    Lean.Compiler.hasNoInlineAttribute env (stripRedArg c).1 then ""
                                else s!"\n{inlineRetryTag}{c}]"
                              | none => ""
                            if isLayout then
                              throw (s!"outlined helper '{declName}' {why}; SolanaM lays every stackAlloc " ++
                                "out on one descending stack cursor while sBPF gives each outlined call its own " ++
                                "(reused) frame, so such an access may hit a different stack slot (keep stack " ++
                                "accesses at compiler-boundable offsets inside their stackAlloc buffer, or " ++
                                "remove @[noinline])" ++ retry)
                            throw (s!"outlined helper '{declName}' {why}; its sBPF call frame is dead after " ++
                              "return and reused by the next call, so the pointer would alias/dangle (remove " ++
                              "@[noinline] or pass a caller-allocated buffer)")
                          -- Auto-outline candidate: undo the attempt and inline it into the caller frame.
                          let rejected := (← get).outlineRejected.insert declName
                          set { snapshot with outlineRejected := rejected }
                          pure none
                        | none =>
                          modify fun st => { st with
                            blocks := savedBlocks
                            curBlock := savedCurBlk
                            nextVReg := savedNextVReg
                            stackAllocBytes := savedStack
                            callRetSlotOff? := savedRetSlot
                            callArgsPack? := savedArgsPack
                            allocExt := savedAllocExt
                            curStateTok := savedCurStateTok
                            outlinedHelpers := st.outlinedHelpers.push helperFunc
                            outlinedSummaries := st.outlinedSummaries.insert lbl summary
                          }
                          setInlineCtx savedCtx
                          pure (some lbl)
                  if let some fnLabel := fnLabel? then
                    let (hasState, _) ← checkArgsStateLinear args (some (calleeDecl.params.map (·.type))) sEnv
                      s!"call to `{declName}`"
                    let retTy := peelForallTy calleeDecl.type
                    let callST : STree ←
                      if hasState then
                        if typeMayHoldSvmState env retTy then
                          let tNext ← freshStateTok
                          modify fun st => { st with curStateTok := some tNext }
                          pure (STree.forType env retTy tNext)
                        else
                          modify fun st => { st with curStateTok := none }
                          pure .none
                      else pure .none
                    let postCallTok := (← get).curStateTok
                    let sEnv' := sEnv.insert decl.fvarId callST
                    let some (paramLayouts, numValArgs) := computeParamLayouts? env calleeDecl
                      | throw s!"outlined helper '{declName}' has unrepresentable parameter type"
                    let totalPassSlots := numValArgs + (if isFallibleSvm then 1 else 0)
                    let usesPack := totalPassSlots > 5
                    let packBytes := (totalPassSlots - 4) * 8
                    let retPackOff : Int16 := Int16.ofInt ((numValArgs - 4) * 8)
                    let mut callArgs : Array VReg := #[]
                    for idx in [0:calleeDecl.params.size] do
                      callArgs := callArgs ++ (← packValToLayout (argVals.getD idx .erased) paramLayouts[idx]!)
                    let (passArgs, outSlotOff?) : Array VReg × Option Int16 ←
                      if usesPack then
                        let (packPtrReg, packBaseOff) ← getOrAllocArgsPack packBytes
                        for idx in [4:callArgs.size] do
                          let sOff := Int16.ofInt (packBaseOff.toInt + ((idx - 4) * 8 : Int))
                          emit (.storeStack .b8 sOff callArgs[idx]!)
                        let regArgs := #[callArgs[0]!, callArgs[1]!, callArgs[2]!, callArgs[3]!, packPtrReg]
                        let rOff? := if isFallibleSvm then some (Int16.ofInt (packBaseOff.toInt + retPackOff.toInt)) else none
                        pure (regArgs, rOff?)
                      else if isFallibleSvm then
                        let (outPtrReg, outOff) ← getOrAllocCallRetSlot
                        pure (callArgs.push outPtrReg, some outOff)
                      else
                        pure (callArgs, none)
                    if isSvmUnit && !codeMayFail env calleeBody then
                      -- Transitively-verified infallible `SolanaM Unit` helper: 1-instruction `call`, ZERO error check!
                      emit (.call none fnLabel passArgs)
                      pure (.ctorVal 0 #[.erased, .erased], callST)
                    else if isFallibleSvm then
                      -- Fallible `SolanaM α` helper: check `r0 == 0`, load result from stack out-slot!
                      let outSlotOff := outSlotOff?.getD 0
                      let resReg ← freshVReg
                      emit (.call (some resReg) fnLabel passArgs)
                      let okBlk ← newBlock #[]
                      let errBlk ← newBlock #[]
                      setTerm (.brCmpImm .eq resReg 0 okBlk #[] errBlk #[])
                      switchBlock errBlk
                      let envErr := envMap.insert decl.fvarId (.ctorVal 1 #[.reg resReg, .erased])
                      lowerCode k envErr sEnv' jpMap onReturn fuel isDirectEntryRet
                      modify fun st => { st with curStateTok := postCallTok }
                      switchBlock okBlk
                      let valReg ← freshVReg
                      emit (.loadStack .b8 valReg outSlotOff)
                      let envOk := envMap.insert decl.fvarId (.ctorVal 0 #[.reg valReg, .erased])
                      lowerCode k envOk sEnv' jpMap onReturn fuel isDirectEntryRet
                      return ()
                    else
                    let resReg ← freshVReg
                    emit (.call (some resReg) fnLabel passArgs)
                    if isSvmUnit then
                      let isTailRet := match k with | .return retFid => retFid == decl.fvarId | _ => false
                      if isTailRet && isDirectEntryRet then
                        setTerm (.ret resReg)
                        return ()
                      else
                        let okBlk ← newBlock #[]
                        let errBlk ← newBlock #[]
                        setTerm (.brCmpImm .eq resReg 0 okBlk #[] errBlk #[])
                        switchBlock errBlk
                        let envErr := envMap.insert decl.fvarId (.ctorVal 1 #[.reg resReg, .erased])
                        lowerCode k envErr sEnv' jpMap onReturn fuel isDirectEntryRet
                        modify fun st => { st with curStateTok := postCallTok }
                        switchBlock okBlk
                        let envOk := envMap.insert decl.fvarId (.ctorVal 0 #[.erased, .erased])
                        lowerCode k envOk sEnv' jpMap onReturn fuel isDirectEntryRet
                        return ()
                    else if isInfallibleSvm then
                      pure (.ctorVal 0 #[.reg resReg, .erased], callST)
                    else
                      pure (.reg resReg, callST)
                  else
                  -- Fail closed on recursion re-entering a statically recursive declaration that is
                  -- already being inlined: legitimate self TAIL calls inside its own loop were already
                  -- turned into a loop jump above, so this is non-tail / mutual recursion (which would
                  -- need a real call stack, or would otherwise inline forever).
                  let outerCtx ← getInlineCtx
                  if outerCtx.stack.contains declName && declReachesSelf env declName then
                    throw (s!"recursive call to '{declName}' while it is already being inlined (inline stack: " ++
                      s!"{outerCtx.stack}); only self tail calls of a recursive helper are supported in " ++
                      "zero-stack sBPF (non-tail or mutual recursion through a non-tail call is rejected; " ++
                      "restructure as a tail-recursive loop)")
                  let (hasState, _) ← checkArgsStateLinear args (some (calleeDecl.params.map (·.type))) sEnv
                    s!"call to `{declName}`"
                  -- Check if `calleeDecl` is self-recursive (e.g. `LeanSVM.Input.skipAccounts`)
                  let isSelfRec := containsConst calleeBody declName
                  if isSelfRec then
                    -- Lower recursive helper as a tight in-place loop with full multi-register layouts!
                    let mut pRegs : Array VReg := #[]
                    let mut pLayouts : Array ValLayout := #[]
                    let mut initArgs : Array VReg := #[]
                    let mut calleeEnv : Std.HashMap FVarId Val := {}
                    let mut calleeSEnv : Std.HashMap FVarId STree := {}
                    let savedCurTok := (← get).curStateTok
                    let loopTok? ← if hasState then some <$> freshStateTok else pure none
                    if hasState then
                      modify fun st => { st with curStateTok := loopTok? }
                    else
                      modify fun st => { st with curStateTok := none }
                    for idx in [0:calleeDecl.params.size] do
                      let p := calleeDecl.params[idx]!
                      let av := argVals.getD idx .erased
                      let layout ←
                        if isErasedType p.type || p.type.isSort then pure ValLayout.erased
                        else requireLayout env p.type s!"recursive loop '{declName}' parameter '{p.binderName}'"
                      pLayouts := pLayouts.push layout
                      let packed ← packValToLayout av layout
                      initArgs := initArgs ++ packed
                      let mut paramVRegs : Array VReg := #[]
                      for _ in [0:layout.width] do
                        let pr ← freshVReg
                        pRegs := pRegs.push pr
                        paramVRegs := paramVRegs.push pr
                      let (pv, _) ← liftUnpack (unpackValFromRegs layout paramVRegs 0)
                      calleeEnv := calleeEnv.insert p.fvarId pv
                      let ast := argSTree sEnv (args.getD idx .erased)
                      if ast.hasToken then
                        if let some tL := loopTok? then
                          calleeSEnv := calleeSEnv.insert p.fvarId (ast.retag tL)
                    let loopBlk ← newBlock pRegs
                    setTerm (.jmp loopBlk initArgs)
                    switchBlock loopBlk
                    -- Push active loop & lower body; if continuation `k` is trivial `return decl.fvarId`,
                    -- forward directly to `onReturn`! Otherwise join using exact `retLayout`!
                    -- In tail position the enclosing loops stay jumpable (this loop's result IS theirs);
                    -- in NON-tail position only this loop is (lean-svm#48 tail-call hijack).
                    let isDirectTailRet := match k with | .return retFid => retFid == decl.fvarId | _ => false
                    let loopEntry := (declName, loopBlk, pRegs, pLayouts)
                    setInlineCtx {
                      loops := if isDirectTailRet then loopEntry :: outerCtx.loops else [loopEntry]
                      stack := declName :: outerCtx.stack
                      nesting := outerCtx.nesting + 1 }
                    if isDirectTailRet then
                      lowerCode calleeBody calleeEnv calleeSEnv {} onReturn (fuel - 1) isDirectEntryRet
                      setInlineCtx outerCtx
                      return ()
                    else
                      -- Loop produces a value consumed by continuation `k` (e.g. `let after ← skipAccounts ...; ...`)
                      let retTy := peelForallTy calleeDecl.type
                      let retLayout ← requireLayout env retTy s!"recursive loop '{declName}' return value"
                      let mut afterRegs : Array VReg := #[]
                      for _ in [0:retLayout.width] do
                        afterRegs := afterRegs.push (← freshVReg)
                      let afterBlk ← newBlock afterRegs
                      lowerCode calleeBody calleeEnv calleeSEnv {} (fun rv _ => do
                        let packed ← packValToLayout rv retLayout
                        setTerm (.jmp afterBlk packed)) (fuel - 1) false
                      setInlineCtx outerCtx
                      switchBlock afterBlk
                      let retST : STree ←
                        if hasState then
                          if typeMayHoldSvmState env retTy then
                            let tAfter ← freshStateTok
                            modify fun st => { st with curStateTok := some tAfter }
                            pure (STree.forType env retTy tAfter)
                          else
                            modify fun st => { st with curStateTok := none }
                            pure .none
                        else
                          modify fun st => { st with curStateTok := savedCurTok }
                          pure .none
                      let (retVal, _) ← liftUnpack (unpackValFromRegs retLayout afterRegs 0)
                      let envMap' := envMap.insert decl.fvarId retVal
                      let sEnv' := sEnv.insert decl.fvarId retST
                      lowerCode k envMap' sEnv' jpMap onReturn (fuel - 1) isDirectEntryRet
                      return ()
                  else
                    -- Non-recursive helper: inline with join-point continuation (prevents O(2^N) code blowup!)
                    let savedCurTok := (← get).curStateTok
                    let calleeTok? ← if hasState then some <$> freshStateTok else pure none
                    if hasState then
                      modify fun st => { st with curStateTok := calleeTok? }
                    else
                      modify fun st => { st with curStateTok := none }
                    let mut calleeEnv : Std.HashMap FVarId Val := {}
                    let mut calleeSEnv : Std.HashMap FVarId STree := {}
                    for idx in [0:calleeDecl.params.size] do
                      let p := calleeDecl.params[idx]!
                      calleeEnv := calleeEnv.insert p.fvarId (argVals.getD idx .erased)
                      let ast := argSTree sEnv (args.getD idx .erased)
                      if ast.hasToken then
                        if let some tC := calleeTok? then
                          calleeSEnv := calleeSEnv.insert p.fvarId (ast.retag tC)
                    let isTailRet := match k with | .return retFid => retFid == decl.fvarId | _ => false
                    if isTailRet then
                      -- Tail position: the callee's result IS ours, so enclosing loops stay jumpable.
                      setInlineCtx { outerCtx with stack := declName :: outerCtx.stack }
                      lowerCode calleeBody calleeEnv calleeSEnv {} onReturn (fuel - 1) isDirectEntryRet
                      setInlineCtx outerCtx
                      return ()
                    else
                      -- NON-tail position (lean-svm#48): a call inside the callee is never a tail call
                      -- of an enclosing loop function (its continuation `k` must still run), so no
                      -- enclosing loop block may be jumped to while lowering the callee body.
                      let nonTailCtx : InlineCtx := { outerCtx with loops := [], stack := declName :: outerCtx.stack }
                      let retTy := peelForallTy calleeDecl.type
                      let joinLayout? : Option ValLayout :=
                        if isSvmStepScalarOrUnitType calleeDecl.type then
                          computeLayout? env retTy
                        else if codeSize calleeBody > 4 then
                          match computeLayout? env retTy with
                          | some l =>
                            -- Join scalars, enums, taggedSums (`Option`/`Except`/`SvmStep`), and small structs
                            if l.width <= 8 then
                              match l with
                              | .struct _ => if isScalarType retTy then some l else none
                              | _ => some l
                            else none
                          | none => none
                        else none
                      match joinLayout? with
                      | some retLayout =>
                        -- Join all return paths of `calleeBody` into a single `afterBlk(afterRegs)`
                        -- so continuation `k` is lowered EXACTLY ONCE (O(N) instead of O(2^N))!
                        let mut afterRegs : Array VReg := #[]
                        for _ in [0:retLayout.width] do
                          afterRegs := afterRegs.push (← freshVReg)
                        let afterBlk ← newBlock afterRegs
                        setInlineCtx nonTailCtx
                        lowerCode calleeBody calleeEnv calleeSEnv {} (fun rv _ => do
                          let packed ← packValToLayout rv retLayout
                          setTerm (.jmp afterBlk packed)) (fuel - 1) false
                        setInlineCtx outerCtx
                        switchBlock afterBlk
                        let retST : STree ←
                          if hasState then
                            if typeMayHoldSvmState env retTy then
                              let tAfter ← freshStateTok
                              modify fun st => { st with curStateTok := some tAfter }
                              pure (STree.forType env retTy tAfter)
                            else
                              modify fun st => { st with curStateTok := none }
                              pure .none
                          else
                            modify fun st => { st with curStateTok := savedCurTok }
                            pure .none
                        let (retVal, _) ← liftUnpack (unpackValFromRegs retLayout afterRegs 0)
                        let envMap' := envMap.insert decl.fvarId retVal
                        let sEnv' := sEnv.insert decl.fvarId retST
                        lowerCode k envMap' sEnv' jpMap onReturn fuel isDirectEntryRet
                        return ()
                      | none =>
                        -- Compound struct-returning helper (e.g. `Input.parse*`): CPS inline so SROA eliminates struct!
                        -- The continuation `k` belongs to the CALLER: lower it in the caller's context.
                        setInlineCtx nonTailCtx
                        lowerCode calleeBody calleeEnv calleeSEnv {} (fun rv rst => do
                          let calleeCtx ← getInlineCtx
                          let savedPostTok := (← get).curStateTok
                          if !hasState then
                            modify fun st => { st with curStateTok := savedCurTok }
                          else if !rst.hasToken then
                            modify fun st => { st with curStateTok := none }
                          setInlineCtx outerCtx
                          let envMap' := envMap.insert decl.fvarId rv
                          let sEnv' := sEnv.insert decl.fvarId rst
                          lowerCode k envMap' sEnv' jpMap onReturn fuel isDirectEntryRet
                          modify fun st => { st with curStateTok := savedPostTok }
                          setInlineCtx calleeCtx) (fuel - 1) false
                        setInlineCtx outerCtx
                        return ()
                | .extern _ =>
                  throw s!"unsupported external Lean declaration in sBPF program: {declName}"
              | none =>
                throw s!"declaration not found in LCNF environment: {declName}"
    let envMap' := envMap.insert decl.fvarId val
    let sEnv' := sEnv.insert decl.fvarId sVal
    lowerCode k envMap' sEnv' jpMap onReturn fuel isDirectEntryRet

  | .fun _ _ _ =>
    throw "local closures (`Code.fun`) are not supported in zero-allocation sBPF; mark helpers `@[inline]` or top-level"

  | .jp jpDecl k =>
    -- Lower join point `jpDecl` as a first-class SSA basic block with multi-register block parameters!
    let mut pRegs : Array VReg := #[]
    let mut pLayouts : Array ValLayout := #[]
    let mut jpEnv := envMap
    let mut jpSEnv := sEnv
    let mut stateParamIdx? : Option Nat := none
    let mut stateParamCnt : Nat := 0
    for idx in [0:jpDecl.params.size] do
      let p := jpDecl.params[idx]!
      let layout ←
        if isErasedType p.type || p.type.isSort then pure ValLayout.erased
        else requireLayout env p.type s!"join point '{jpDecl.binderName}' parameter '{p.binderName}'"
      pLayouts := pLayouts.push layout
      let mut paramVRegs : Array VReg := #[]
      for _ in [0:layout.width] do
        let pr ← freshVReg
        pRegs := pRegs.push pr
        paramVRegs := paramVRegs.push pr
      let (pv, _) ← liftUnpack (unpackValFromRegs layout paramVRegs 0)
      jpEnv := jpEnv.insert p.fvarId pv
      if typeMayHoldSvmState env p.type then
        stateParamCnt := stateParamCnt + 1
        if stateParamCnt == 1 then stateParamIdx? := some idx
        else
          recordStateErr (s!"unsupported multiple `SvmState` parameters on join point " ++
            s!"`{jpDecl.binderName}`")
    let jpBlk ← newBlock pRegs
    let jpMap' := jpMap.insert jpDecl.fvarId
      { blockId := jpBlk, paramRegs := pRegs, paramLayouts := pLayouts,
        paramFVars := jpDecl.params.map (·.fvarId),
        paramTypes := jpDecl.params.map (·.type),
        stateParamIdx := stateParamIdx? }
    modify fun st => { st with jpInStates := st.jpInStates.insert jpDecl.fvarId #[] }
    -- Lower `k` first so all incoming `jmp jpBlk args` edges exist before lowering `jpDecl.value`!
    lowerCode k envMap sEnv jpMap' onReturn (fuel - 1) isDirectEntryRet
    let savedBlk := (← get).curBlock
    switchBlock jpBlk
    match stateParamIdx? with
    | some spIdx =>
      let tJp ← freshStateTok
      modify fun st => { st with curStateTok := some tJp }
      let p := jpDecl.params[spIdx]!
      jpSEnv := jpSEnv.insert p.fvarId (STree.forType env p.type tJp)
    | none =>
      let inSts := (← get).jpInStates.getD jpDecl.fvarId #[]
      let agreedTok : Option Nat :=
        if h : 0 < inSts.size then
          match inSts[0] with
          | some t0 => if inSts.all (· == some t0) then some t0 else none
          | none => none
        else none
      modify fun st => { st with curStateTok := agreedTok }
    lowerCode jpDecl.value jpEnv jpSEnv jpMap onReturn (fuel - 1) isDirectEntryRet
    switchBlock savedBlk

  | .jmp fid args =>
    match jpMap.get? fid with
    | some jp =>
      let _ ← checkArgsStateLinear args (some jp.paramTypes) sEnv "join point jump"
      if jp.stateParamIdx.isNone then
        let cur := (← get).curStateTok
        modify fun st => { st with jpInStates := st.jpInStates.insert fid ((st.jpInStates.getD fid #[]).push cur) }
      -- Item-3 bookkeeping: join-point parameters receiving possibly-trapping `SvmStep` values.
      for idx in [0:min args.size jp.paramFVars.size] do
        if let .fvar a := args[idx]! then
          if let some o := (← get).trapErrVars.get? a then markTrapErrVar jp.paramFVars[idx]! o
      let mut jmpRegs : Array VReg := #[]
      for idx in [0:jp.paramLayouts.size] do
        let av := lowerArg envMap (args.getD idx .erased)
        jmpRegs := jmpRegs ++ (← packValToLayout av jp.paramLayouts[idx]!)
      setTerm (.jmp jp.blockId jmpRegs)
    | none => throw s!"undefined join point fvar: {fid.name}"

  | .cases cs =>
    if let some origin := (← get).trapErrVars.get? cs.discr then
      if cs.typeName == ``LeanSVM.SvmStep then
        checkTrapErrAlts env cs origin isDirectEntryRet
        -- The `.ok` payload may itself hold the marked step (`SolanaM Box` / `SolanaM (SvmStep α)`
        -- wrappers, Grok R45 F2). The state and the `.err` code never do, and marking them would
        -- taint everything after a trapping syscall.
        for a in cs.alts do
          if let .alt c ps _ _ := a then
            if getCtorIdx env c == getCtorIdx env ``LeanSVM.SvmStep.ok then
              if let some p := ps[0]? then
                if typeMayHoldSvmStep env p.type then markTrapErrVar p.fvarId origin
      else
        -- A wrapper (`Prod`, `Option`, a structure, ...) around a marked `SvmStep`: its fields may
        -- carry it.
        for a in cs.alts do
          if let .alt _ ps _ _ := a then
            for p in ps do markTrapErrVar p.fvarId origin
    let discrVal := envMap.getD cs.discr .erased
    let discrST := sEnv.getD cs.discr .none
    let _ ← checkSTreeLive discrST s!"`match` on `{cs.typeName}`"
    -- Helper to lower a chosen `Alt .pure` binding its constructor fields strictly (never silently zeroing!)
    let lowerAlt (alt : Alt .pure) (fields : Array Val) : LowerM Unit := do
      match alt with
      | .alt ctorName params body _ =>
        let isErr := ctorName == ``LeanSVM.SvmStep.err
        let mut e := envMap
        let mut se := sEnv
        for idx in [0:params.size] do
          if h : idx < fields.size then
            e := e.insert params[idx]!.fvarId fields[idx]
          else if isErasedType params[idx]!.type then
            e := e.insert params[idx]!.fvarId .erased
          else
            throw s!"cannot unpack non-erased field '{params[idx]!.binderName}' (idx {idx}) of constructor '{ctorName}' (only {fields.size} field(s) available)"
          se := se.insert params[idx]!.fvarId (discrST.field idx isErr)
        lowerCode body e se jpMap onReturn (fuel - 1) isDirectEntryRet
      | .default body =>
        lowerCode body envMap sEnv jpMap onReturn (fuel - 1) isDirectEntryRet
      | .ctorAlt _ body _ =>
        lowerCode body envMap sEnv jpMap onReturn (fuel - 1) isDirectEntryRet

    match discrVal with
    -- Case 1: Compile-time known constructor (ZERO instructions emitted! Folded completely!)
    | .ctorVal knownTag fields =>
      let matched? := cs.alts.find? fun alt =>
        match alt with
        | .alt ctorName _ _ _ => getCtorIdx env ctorName == knownTag
        | .default _ => false
        | .ctorAlt info _ _ => info.cidx == knownTag
      match matched? with
      | some alt => lowerAlt alt fields
      | none =>
        match cs.alts.find? (fun a => match a with | .default _ => true | _ => false) with
        | some dflt => lowerAlt dflt #[]
        | none => setTerm .unreach

    -- Case 2: Compile-time known 1-constructor struct (ZERO instructions!)
    | .structVal fields =>
      if cs.alts.size > 0 then lowerAlt cs.alts[0]! fields
      else setTerm .unreach

    -- Case 3: Dynamic tagged constructor (e.g. `SvmStep`, `Option`, `Except` across a join/loop/call!)
    | .dynCtor tagReg payloads ctorLayouts? =>
      lowerSwitch tagReg payloads ctorLayouts? cs.alts envMap sEnv discrST jpMap onReturn (fuel - 1) isDirectEntryRet

    -- Case 4: Dynamic scalar (`Bool`, `UInt8/64`, payload-free enum tag)
    | .reg tagReg =>
      lowerSwitch tagReg #[] none cs.alts envMap sEnv discrST jpMap onReturn (fuel - 1) isDirectEntryRet

    | .natLit n =>
      let r ← emitCheckedNatLit n
      lowerSwitch r #[] none cs.alts envMap sEnv discrST jpMap onReturn (fuel - 1) isDirectEntryRet

    | .erased =>
      if cs.alts.size == 1 then lowerAlt cs.alts[0]! #[]
      else if cs.alts.isEmpty then setTerm .unreach
      else throw s!"cannot branch across {cs.alts.size} alternatives on erased value"

    | other => throw s!"cannot branch on value: {repr other}"

where
  containsConst (c : Code .pure) (target : Name) : Bool :=
    match c with
    | .let d k =>
      let hit := match d.value with | .const n _ _ _ => n == target | _ => false
      hit || containsConst k target
    | .jp d k => containsConst d.value target || containsConst k target
    | .fun d k _ => containsConst d.value target || containsConst k target
    | .cases cs => cs.alts.any fun a =>
      match a with
      | .alt _ _ body _ | .default body | .ctorAlt _ body _ => containsConst body target
    | _ => false

  extractLoopVal (v : Val) : LowerM VReg :=
    match v with
    | .ctorVal _ fields => valToReg (fields.getD 0 .erased)
    | .dynCtor _ ps _ =>
      if h : 0 < ps.size then return ps[0]
      else throw "infallible SvmStep helper dynamic return missing payload register"
    | other => valToReg other

  lowerSwitch (tagReg : VReg) (payloadRegs : Array VReg)
      (ctorLayouts? : Option (Array (Array ValLayout))) (alts : Array (Alt .pure))
      (envMap : Std.HashMap FVarId Val) (sEnv : Std.HashMap FVarId STree) (discrST : STree)
      (jpMap : Std.HashMap FVarId JpInfo)
      (onReturn : Val → STree → LowerM Unit) (fuel : Nat) (isDirectEntryRet : Bool) : LowerM Unit := do
    let env := (← get).env
    -- Separate explicit constructor alternatives from optional default
    let mut explicit : Array (Nat × Alt .pure) := #[]
    let mut default? : Option (Alt .pure) := none
    for a in alts do
      match a with
      | .alt ctorName _ _ _ => explicit := explicit.push (getCtorIdx env ctorName, a)
      | .ctorAlt info _ _   => explicit := explicit.push (info.cidx, a)
      | .default _          => default? := some a

    let lowerOne (alt : Alt .pure) : LowerM Unit := do
      match alt with
      | .alt ctorName params body _ =>
        let cidx := getCtorIdx env ctorName
        let isErr := ctorName == ``LeanSVM.SvmStep.err
        let mut m := envMap
        let mut se := sEnv
        match ctorLayouts? with
        | some cls =>
          if hC : cidx < cls.size then
            let fls := cls[cidx]
            let mut pos := 0
            for idx in [0:params.size] do
              if hF : idx < fls.size then
                let (fv, nextPos) ← liftUnpack (unpackValFromRegs fls[idx] payloadRegs pos)
                m := m.insert params[idx]!.fvarId fv
                pos := nextPos
              else if isErasedType params[idx]!.type then
                m := m.insert params[idx]!.fvarId .erased
              else
                throw s!"constructor '{ctorName}' expects non-erased field '{params[idx]!.binderName}' (idx {idx}) missing from layout"
              se := se.insert params[idx]!.fvarId (discrST.field idx isErr)
          else
            throw s!"constructor '{ctorName}' (tag={cidx}) out of range for taggedSum layout ({cls.size} ctors)"
        | none =>
          for idx in [0:params.size] do
            if hP : idx < payloadRegs.size then
              match computeLayout? env params[idx]!.type with
              | some .erased => m := m.insert params[idx]!.fvarId .erased
              | some .scalar | some .enumTag => m := m.insert params[idx]!.fvarId (.reg payloadRegs[idx])
              | _ =>
                throw s!"cannot unpack non-scalar field '{params[idx]!.binderName}' (type `{params[idx]!.type}`) of '{ctorName}' without layout metadata"
            else if isErasedType params[idx]!.type then
              m := m.insert params[idx]!.fvarId .erased
            else
              throw s!"cannot unpack non-erased field '{params[idx]!.binderName}' (idx {idx}, type `{params[idx]!.type}`) of '{ctorName}' from scalar/payload-free value"
            se := se.insert params[idx]!.fvarId (discrST.field idx isErr)
        lowerCode body m se jpMap onReturn fuel isDirectEntryRet
      | .default body | .ctorAlt _ body _ =>
        lowerCode body envMap sEnv jpMap onReturn fuel isDirectEntryRet

    if explicit.isEmpty then
      match default? with
      | some d => lowerOne d
      | none => setTerm .unreach
    else if explicit.size == 1 && default?.isNone then
      lowerOne explicit[0]!.2
    else if explicit.size == 2 && default?.isNone then
      -- Fast 2-way branch (e.g., `Bool` or `SvmStep`) with scoped stack high-water-mark reuse!
      let (tag0, alt0) := explicit[0]!
      let (_, alt1) := explicit[1]!
      let savedStack := (← get).stackAllocBytes
      let savedRetSlot := (← get).callRetSlotOff?
      let savedArgsPack := (← get).callArgsPack?
      let savedStateTok := (← get).curStateTok
      let blk0 ← newBlock
      let blk1 ← newBlock
      setTerm (.brCmpImm .eq tagReg (Int32.ofInt tag0) blk0 #[] blk1 #[])
      switchBlock blk0
      lowerOne alt0
      let stack0 := (← get).stackAllocBytes
      modify fun st => { st with stackAllocBytes := savedStack, callRetSlotOff? := savedRetSlot, callArgsPack? := savedArgsPack, curStateTok := savedStateTok }
      switchBlock blk1
      lowerOne alt1
      let stack1 := (← get).stackAllocBytes
      modify fun st => { st with stackAllocBytes := max stack0 stack1, callRetSlotOff? := savedRetSlot, callArgsPack? := savedArgsPack, curStateTok := savedStateTok }
    else
      -- Multi-way switch chain with scoped stack reuse across mutually exclusive arms!
      let savedStack := (← get).stackAllocBytes
      let savedRetSlot := (← get).callRetSlotOff?
      let savedArgsPack := (← get).callArgsPack?
      let savedStateTok := (← get).curStateTok
      let mut maxStack := savedStack
      let mut curIdx := 0
      while curIdx < explicit.size do
        let (tagI, altI) := explicit[curIdx]!
        let isLast := curIdx + 1 == explicit.size && default?.isNone
        if isLast then
          modify fun st => { st with stackAllocBytes := savedStack, callRetSlotOff? := savedRetSlot, callArgsPack? := savedArgsPack, curStateTok := savedStateTok }
          lowerOne altI
          maxStack := max maxStack (← get).stackAllocBytes
        else
          let hitBlk ← newBlock
          let nextBlk ← newBlock
          setTerm (.brCmpImm .eq tagReg (Int32.ofInt tagI) hitBlk #[] nextBlk #[])
          switchBlock hitBlk
          modify fun st => { st with stackAllocBytes := savedStack, callRetSlotOff? := savedRetSlot, callArgsPack? := savedArgsPack, curStateTok := savedStateTok }
          lowerOne altI
          maxStack := max maxStack (← get).stackAllocBytes
          switchBlock nextBlk
        curIdx := curIdx + 1
      if let some d := default? then
        modify fun st => { st with stackAllocBytes := savedStack, callRetSlotOff? := savedRetSlot, callArgsPack? := savedArgsPack, curStateTok := savedStateTok }
        lowerOne d
        maxStack := max maxStack (← get).stackAllocBytes
      modify fun st => { st with stackAllocBytes := maxStack, callRetSlotOff? := savedRetSlot, callArgsPack? := savedArgsPack, curStateTok := savedStateTok }

/-- Fold redundant zero-test branches (`r == 0` / `r != 0`) in non-entry blocks whose
    unique predecessor `p` across `f` already branched on `r == 0` / `r != 0` with
    distinct targets (`pt != pe`), provided neither `b.params` nor `b.stmts` redefines
    `r`. Preserves `b.stmts` intact and rewrites `b.term` to `.jmp`. -/
def foldDecidedZeroTests (f : Func) : Func :=
  let entryId := f.blocks[0]?.map (·.id)
  let (blkMap, preds) := f.blocks.foldl
    (init := (({} : Std.HashMap BlockId Block), ({} : Std.HashMap BlockId (Array BlockId))))
    fun (bm, ps) b =>
      let bm' := bm.insert b.id b
      let ps' := b.term.succs.foldl (init := ps) fun m s =>
        m.insert s ((m.getD s #[]).push b.id)
      (bm', ps')
  let blocks' := f.blocks.map fun b =>
    if some b.id == entryId then b
    else
      match preds.getD b.id #[] with
      | #[p] =>
        if p == b.id then b
        else
          match blkMap.get? p with
          | some pb =>
            match pb.term, b.term with
            | .brCmpImm pop r pImm pt _ pe _, .brCmpImm op r' bImm t tArgs e eArgs =>
              if pImm == 0 && bImm == 0 &&
                 (pop == .eq || pop == .ne) && pt != pe && (b.id == pt || b.id == pe) &&
                 r' == r && (op == .eq || op == .ne) &&
                 !b.params.contains r && !b.stmts.any (fun s => s.defReg? == some r) then
                let nonZero := (pop == .ne) == (b.id == pt)
                let takeTrue := (op == .ne) == nonZero
                { b with term := if takeTrue then .jmp t tArgs else .jmp e eArgs }
              else b
            | _, _ => b
          | none => b
      | _ => b
  { f with blocks := blocks' }

/-- Lower a top-level Lean 4 Solana entrypoint declaration (`input : Ptr → SolanaM Unit` or `Ptr → UInt64`)
    from its monomorphic LCNF into an unoptimized `SbfIR.Program`. -/
def lowerEntrypoint (env : Environment) (entryName : Name) : Except String Program := do
  let some decl := lookupDecl? env entryName
    | throw s!"entrypoint declaration '{entryName}' not found in LCNF environment (ensure module is built and imported)"
  let body ← match decl.value with
    | .code c => pure c
    | .extern _ => throw s!"entrypoint '{entryName}' is extern and has no Lean body"

  let action : LowerM Func := do
    let entryBlk ← newBlock #[]
    switchBlock entryBlk
    -- Bind entrypoint parameters: param 0 is `input : Ptr` (in sBPF `r1`), param 1 (if `SolanaM`) is erased `SvmState`!
    let mut envMap : Std.HashMap FVarId Val := {}
    let mut sEnv : Std.HashMap FVarId STree := {}
    let mut irParams : Array VReg := #[]
    let mut entryStateCnt : Nat := 0
    for idx in [0:decl.params.size] do
      let p := decl.params[idx]!
      if idx == 0 && !isErasedType p.type then
        if computeLayout? env p.type != some .scalar then
          throw s!"Solana entrypoint '{entryName}' parameter '{p.binderName}' must be a scalar `Ptr` (got `{p.type}`)"
        let r ← freshVReg
        irParams := irParams.push r
        envMap := envMap.insert p.fvarId (.reg r)
      else if isErasedType p.type then
        envMap := envMap.insert p.fvarId .erased
        if typeMayHoldSvmState env p.type then
          entryStateCnt := entryStateCnt + 1
          if entryStateCnt == 1 then
            let t0 ← freshStateTok
            modify fun st => { st with curStateTok := some t0 }
            sEnv := sEnv.insert p.fvarId (STree.forType env p.type t0)
          else
            recordStateErr s!"Solana entrypoint '{entryName}' takes multiple `SvmState` parameters"
      else
        throw s!"Solana entrypoint '{entryName}' has unexpected extra parameter '{p.binderName}' (expected `(input : Ptr) : SolanaM Unit` or `(input : Ptr) : UInt64`)"
    lowerCode body envMap sEnv {} (fun rv _ => lowerEntryReturn rv) 100000 true
    if let some err := (← get).stateReuseErr? then
      throw err
    let st ← get
    let fn : Func := {
      name := entryName.toString
      params := irParams
      blocks := st.blocks
      stackAllocBytes := st.stackAllocBytes
      nextVReg := st.nextVReg
    }
    -- Frame-access gate for the entrypoint's own frame and the buffers it passes to outlined
    -- helpers (Grok R52 `Cx65`); the stack-escape checks do not apply to the bottom frame.
    let (esc?, _, _) := stackEscapeAnalysis fn irParams none none st.outlinedSummaries
      { numVals := irParams.size, usesPack := false, fallible := false } st.allocExt (layoutOnly := true)
    -- Inline retry when an auto-outlined callee triggers a direct-access conflict (`hasCalls`),
    -- while definite violations (`culprit = none`) fail closed without inlining.
    if let some (why, _, culprit?) := esc? then
      let msg := s!"entrypoint '{entryName}' {why}; SolanaM and sBPF lay the stack out differently " ++
        "(outlined call frames, compiler slots, slots shared by exclusive branches), so such an access " ++
        "may hit a different stack slot (keep stack accesses at compiler-boundable offsets inside their " ++
        "stackAlloc buffer)"
      match culprit? with
      | some c =>
        if Lean.Compiler.hasNoInlineAttribute env c ||
            Lean.Compiler.hasNoInlineAttribute env (stripRedArg c).1 then
          throw msg
        else
          throw s!"{msg}\n{inlineRetryTag}{c}]"
      | none => throw msg
    return fn

  let (counts, _) := countCodeCalls env body {} {} 16
  -- Inline retry: a `@[noinline]` helper whose frame-access check fails only because of an
  -- auto-outlined callee's summary is re-lowered with that callee inlined (bounded attempts).
  let mut rejected : Std.HashSet Name := {}
  for _ in [0:64] do
    let initState : LowerState := { env, callCounts := counts, outlineRejected := rejected }
    match action.run initState with
    | .ok (fn, finalSt) =>
      return {
        entry := foldDecidedZeroTests fn
        helpers := finalSt.outlinedHelpers.map foldDecidedZeroTests
        rodata := finalSt.rodata.bytes
      }
    | .error e =>
      match e.splitOn inlineRetryTag with
      | [msg, rest] =>
        let cStr := (rest.splitOn "]").headD ""
        let c? := counts.fold (init := none) fun acc n _ => if n.toString == cStr then some n else acc
        match c? <|> (if cStr.isEmpty then none else some cStr.toName) with
        | some c => if rejected.contains c then throw msg else rejected := rejected.insert c
        | none => throw msg
      | _ => throw e
  throw "inline retry limit reached"

end LeanSVM.Compiler
