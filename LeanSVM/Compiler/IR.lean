/-
  LeanSVM.Compiler.IR
  Minimal, register-oriented SSA / block-parameter Intermediate Representation (`SbfIR`).
  Every value is an unboxed 64-bit scalar (`VReg`); zero heap allocations exist in the IR.
  Supports direct `r10` stack accesses, immediate stores (`stImm`), and internal sBPF `call`s.
-/
import LeanSVM.SBPF.ISA

namespace LeanSVM.Compiler

abbrev VReg := Nat
abbrev BlockId := Nat

inductive BinOp where
  | add64 | sub64 | mul64 | div64 | mod64 | or64 | and64 | xor64 | lsh64 | rsh64 | arsh64
  | add32 | sub32 | mul32 | div32 | mod32 | or32 | and32 | xor32 | lsh32 | rsh32
  deriving Repr, BEq, DecidableEq, Inhabited

inductive CmpOp where
  | eq | ne | ult | ule | ugt | uge | slt | sle | sgt | sge
  deriving Repr, BEq, DecidableEq, Inhabited

namespace CmpOp
  def toJmpCond : CmpOp → SBPF.JmpCond
    | .eq  => .eq
    | .ne  => .ne
    | .ult => .lt
    | .ule => .le
    | .ugt => .gt
    | .uge => .ge
    | .slt => .slt
    | .sle => .sle
    | .sgt => .sgt
    | .sge => .sge

  def invert : CmpOp → CmpOp
    | .eq  => .ne
    | .ne  => .eq
    | .ult => .uge
    | .ule => .ugt
    | .ugt => .ule
    | .uge => .ult
    | .slt => .sge
    | .sle => .sgt
    | .sgt => .sle
    | .sge => .slt

  /-- Swap operands: `a op b` ↔ `b (flip op) a`. -/
  def flip : CmpOp → CmpOp
    | .eq  => .eq
    | .ne  => .ne
    | .ult => .ugt
    | .ule => .uge
    | .ugt => .ult
    | .uge => .ule
    | .slt => .sgt
    | .sle => .sge
    | .sgt => .slt
    | .sge => .sle

  def evalU64 (op : CmpOp) (a b : UInt64) : Bool :=
    match op with
    | .eq  => a == b
    | .ne  => a != b
    | .ult => a < b
    | .ule => a <= b
    | .ugt => a > b
    | .uge => a >= b
    | .slt => a.toInt64 < b.toInt64
    | .sle => a.toInt64 <= b.toInt64
    | .sgt => a.toInt64 > b.toInt64
    | .sge => a.toInt64 >= b.toInt64
end CmpOp

namespace BinOp
  def is32 : BinOp → Bool
    | .add32 | .sub32 | .mul32 | .div32 | .mod32
    | .or32  | .and32 | .xor32 | .lsh32 | .rsh32 => true
    | _ => false

  /-- True iff `op` can trap at runtime on Solana sBPF hardware (division/modulo by zero). -/
  def mayTrap : BinOp → Bool
    | .div64 | .mod64 | .div32 | .mod32 => true
    | _ => false

  /-- True iff `op` is a bit shift whose immediate must be strictly `< 64` (64-bit) or `< 32` (32-bit)
      to pass the Solana sBPF verifier. -/
  def isShift : BinOp → Bool
    | .lsh64 | .rsh64 | .arsh64 | .lsh32 | .rsh32 => true
    | _ => false

  /-- Mask a shift immediate into the exact verifier-legal range (`[0, 63]` for 64-bit shifts,
      `[0, 31]` for 32-bit shifts), preserving exact Lean/sBPF shift semantics. -/
  def maskShiftImm (op : BinOp) (imm : Int32) : Int32 :=
    match op with
    | .lsh64 | .rsh64 | .arsh64 => Int32.ofInt (imm.toUInt32.toNat % 64)
    | .lsh32 | .rsh32           => Int32.ofInt (imm.toUInt32.toNat % 32)
    | _                         => imm

  def isCommutative : BinOp → Bool
    | .add64 | .mul64 | .or64 | .and64 | .xor64
    | .add32 | .mul32 | .or32 | .and32 | .xor32 => true
    | _ => false

  def toAluOp : BinOp → SBPF.AluOp
    | .add64 | .add32 => .add
    | .sub64 | .sub32 => .sub
    | .mul64 | .mul32 => .mul
    | .div64 | .div32 => .div
    | .mod64 | .mod32 => .mod
    | .or64  | .or32  => .or
    | .and64 | .and32 => .and
    | .xor64 | .xor32 => .xor
    | .lsh64 | .lsh32 => .lsh
    | .rsh64 | .rsh32 => .rsh
    | .arsh64         => .arsh

  def evalConst (op : BinOp) (a b : UInt64) : Option UInt64 :=
    match op with
    | .add64  => some (a + b)
    | .sub64  => some (a - b)
    | .mul64  => some (a * b)
    | .div64  => if b == 0 then none else some (a / b)
    | .mod64  => if b == 0 then none else some (a % b)
    | .or64   => some (a ||| b)
    | .and64  => some (a &&& b)
    | .xor64  => some (a ^^^ b)
    | .lsh64  => some (a <<< (b &&& 63))
    | .rsh64  => some (a >>> (b &&& 63))
    | .arsh64 => some (a.toInt64 >>> (b &&& 63).toInt64).toUInt64
    | .add32  => some (a.toUInt32 + b.toUInt32).toUInt64
    | .sub32  => some (a.toUInt32 - b.toUInt32).toUInt64
    | .mul32  => some (a.toUInt32 * b.toUInt32).toUInt64
    | .div32  => if b.toUInt32 == 0 then none else some (a.toUInt32 / b.toUInt32).toUInt64
    | .mod32  => if b.toUInt32 == 0 then none else some (a.toUInt32 % b.toUInt32).toUInt64
    | .or32   => some (a.toUInt32 ||| b.toUInt32).toUInt64
    | .and32  => some (a.toUInt32 &&& b.toUInt32).toUInt64
    | .xor32  => some (a.toUInt32 ^^^ b.toUInt32).toUInt64
    | .lsh32  => some (a.toUInt32 <<< (b.toUInt32 &&& 31)).toUInt64
    | .rsh32  => some (a.toUInt32 >>> (b.toUInt32 &&& 31)).toUInt64
end BinOp

/-- The last word of the VM's stack region: how many bytes below it `stackAlloc` has taken. The VM zeroes the
region, so it starts at 0. -/
def stackCell : UInt64 := 0x20003FFF8

/-- SSA IR statement. -/
inductive Stmt where
  | constImm (dst : VReg) (val : UInt64)
  | constRodata (dst : VReg) (roOff : UInt32)
  | mov (dst src : VReg)
  | binOp (op : BinOp) (dst lhs rhs : VReg)
  | binImm (op : BinOp) (dst lhs : VReg) (imm : Int32)
  | neg64 (dst src : VReg)
  | cmp (op : CmpOp) (dst lhs rhs : VReg)
  | load (sz : SBPF.MemSize) (dst base : VReg) (off : Int16)
  | store (sz : SBPF.MemSize) (base : VReg) (off : Int16) (val : VReg)
  | storeImm (sz : SBPF.MemSize) (base : VReg) (off : Int16) (imm : Int32)
  | loadStack (sz : SBPF.MemSize) (dst : VReg) (stackOff : Int16)
  | storeStack (sz : SBPF.MemSize) (stackOff : Int16) (val : VReg)
  | storeStackImm (sz : SBPF.MemSize) (stackOff : Int16) (imm : Int32)
  | stackAddr (dst : VReg) (stackOff : Int16)
  | syscall (dst? : Option VReg) (sym : String) (args : Array VReg)
  | call (dst? : Option VReg) (fnLabel : String) (args : Array VReg)
  /-- Read-only `.rodata` table lookup (lean-svm#47): element `idx` (width `sz`, little-endian,
      zero-extended) of the `nElems`-element table interned at pool offset `roOff`. Total: reads the
      immutable program image (`IRState.rodataBytes`), never `IRState.mem`, and yields `0` when
      `idx ≥ nElems`. `CodeGen` emits an unguarded `ldx`, so `Lower` always dominates it by an
      explicit `idx < nElems` branch. -/
  | rodataLoad (sz : SBPF.MemSize) (dst idx : VReg) (roOff : UInt32) (nElems : Nat)
  /-- `stackAlloc` (lean-svm#173): add `size` to the count of bytes taken, kept in `stackCell`, and set `dst` to the
      address that far below the cell. Nothing gives the bytes back. -/
  | alloc (dst : VReg) (size : Int32)
  /-- A call to a helper that ends in `retTagWord` (lean-svm#173): `tag` gets the callee's `r0`, then `word`
      its `r1`. -/
  | callTagWord (tag word : VReg) (fnLabel : String) (args : Array VReg)
  deriving Repr, BEq, Inhabited

/-- SSA basic block terminator (supports block parameters for zero-overhead SSA). -/
inductive Term where
  | jmp (target : BlockId) (args : Array VReg)
  | br (cond : VReg) (tBlk : BlockId) (tArgs : Array VReg) (eBlk : BlockId) (eArgs : Array VReg)
  | brCmp (op : CmpOp) (lhs rhs : VReg) (tBlk : BlockId) (tArgs : Array VReg) (eBlk : BlockId) (eArgs : Array VReg)
  | brCmpImm (op : CmpOp) (lhs : VReg) (imm : Int32) (tBlk : BlockId) (tArgs : Array VReg) (eBlk : BlockId) (eArgs : Array VReg)
  | ret (val : VReg)
  | unreach
  /-- A helper returning two words: `tag` in `r0`, `word` in `r1`. Both are read before either is written. -/
  | retTagWord (tag word : VReg)
  deriving Repr, BEq, Inhabited

structure Block where
  id     : BlockId
  params : Array VReg := #[]
  stmts  : Array Stmt := #[]
  term   : Term := .unreach
  deriving Repr, Inhabited

structure Func where
  name            : String
  labelPrefix     : String := ""
  isEntry         : Bool := true
  params          : Array VReg
  blocks          : Array Block
  stackAllocBytes : Nat := 0
  nextVReg        : Nat := 0
  deriving Repr, Inhabited

/-- Deduplicated `.rodata` string/constant pool. -/
structure RodataPool where
  bytes   : ByteArray := ByteArray.empty
  entries : List (ByteArray × UInt32) := []

def RodataPool.internBytes (pool : RodataPool) (data : ByteArray) : RodataPool × UInt32 :=
  match pool.entries.find? (fun p => p.1 == data) with
  | some (_, off) => (pool, off)
  | none =>
    let off := pool.bytes.size.toUInt32
    let bytes' := pool.bytes ++ data
    ({ bytes := bytes', entries := (data, off) :: pool.entries }, off)

def RodataPool.internString (pool : RodataPool) (s : String) : RodataPool × UInt32 × UInt64 :=
  let utf8 := s.toUTF8
  let (pool', off) := pool.internBytes utf8
  (pool', off, utf8.size.toUInt64)

/-- `log2` of the element byte width of a `.rodataLoad` (`lsh64` scale of the index). -/
def rodataShift : SBPF.MemSize → Nat
  | .b1 => 0
  | .b2 => 1
  | .b4 => 2
  | .b8 => 3

/-- Element byte width (`= 2 ^ rodataShift sz`), which is also the required table alignment. -/
def rodataStride : SBPF.MemSize → Nat
  | .b1 => 1
  | .b2 => 2
  | .b4 => 4
  | .b8 => 8

/-- Largest table element count: keeps `Int32.ofNat n` exact under `signExt32` in the
    `brCmpImm .uge idx n` bounds branch (lean-svm#47). -/
def rodataMaxElems : Nat := 2147483647

/-- Largest `.rodata` pool size accepted once a table is interned: the image mapped at VA `0`
    (8-byte prefix, pool, tail padding) then stays inside the low 4 GiB window. -/
def rodataMaxPoolBytes : Nat := 2147483648

/-- Side certificate entry for one interned read-only table: pool span `[roOff, roOff + byteLen)`
    aligned to `align` (the element width). -/
structure RodataTable where
  roOff   : UInt32
  byteLen : Nat
  align   : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Intern a little-endian table image at an `align`-aligned pool offset. Zero padding is inserted
    before the table (never part of the dedup key), an equal earlier blob is reused only when its
    offset is already `align`-aligned, and pools that would leave the 4 GiB window are rejected. -/
def RodataPool.internTable (pool : RodataPool) (data : ByteArray) (align : Nat) :
    Except String (RodataPool × UInt32) :=
  if align = 0 then .error "rodata table alignment must be positive"
  else if pool.bytes.size > rodataMaxPoolBytes then
    .error s!".rodata pool already exceeds {rodataMaxPoolBytes} bytes"
  else
    match pool.entries.find? (fun p => p.1 == data && p.2.toNat % align == 0) with
    | some (_, off) => .ok (pool, off)
    | none =>
      let pad := (align - pool.bytes.size % align) % align
      let off := pool.bytes.size + pad
      if off + data.size > rodataMaxPoolBytes then
        .error s!".rodata pool would exceed {rodataMaxPoolBytes} bytes"
      else
        let padded := pool.bytes ++ ByteArray.mk (Array.replicate pad 0)
        .ok ({ bytes := padded ++ data, entries := (data, off.toUInt32) :: pool.entries },
          off.toUInt32)

structure Program where
  entry   : Func
  helpers : Array Func := #[]
  rodata  : ByteArray
  /-- Side certificate of every read-only table `Lower` interned in `rodata` (lean-svm#47). -/
  rodataTables : Array RodataTable := #[]

/-! ### Statement / Terminator Queries -/

def Stmt.isAlloc : Stmt → Bool
  | .alloc .. => true
  | _ => false

def Program.allocates (p : Program) : Bool :=
  -- Over lists, so that the kernel can run it.
  (p.entry :: p.helpers.toList).any fun f => f.blocks.toList.any fun b => b.stmts.toList.any Stmt.isAlloc

/-- The registers a statement writes. -/
def Stmt.defRegs : Stmt → List VReg
  | .constImm d _          => [d]
  | .constRodata d _       => [d]
  | .mov d _               => [d]
  | .binOp _ d _ _         => [d]
  | .binImm _ d _ _        => [d]
  | .neg64 d _             => [d]
  | .cmp _ d _ _           => [d]
  | .load _ d _ _          => [d]
  | .loadStack _ d _       => [d]
  | .store ..              => []
  | .storeImm ..           => []
  | .storeStack ..         => []
  | .storeStackImm ..      => []
  | .stackAddr d _         => [d]
  | .syscall d? _ _        => d?.toList
  | .call d? _ _           => d?.toList
  | .rodataLoad _ d _ _ _  => [d]
  | .callTagWord t w _ _   => [t, w]
  | .alloc d _             => [d]

def Stmt.hasSideEffect : Stmt → Bool
  | .binOp op _ _ _   => op.mayTrap
  | .binImm op _ _ im => op.mayTrap && im == 0
  | .load ..          => true -- arbitrary-pointer load may trap with sBPF AccessViolation
  | .store ..         => true
  | .storeImm ..      => true
  | .storeStack ..    => true
  | .storeStackImm .. => true
  | .syscall ..       => true
  | .call ..          => true
  | .callTagWord ..   => true
  | .rodataLoad ..    => true -- unguarded `ldx` in `CodeGen`: never dropped or speculated
  | .alloc ..         => true
  | _                 => false

def Stmt.isCallLike : Stmt → Bool
  | .syscall .. | .call .. | .callTagWord .. => true
  | _ => false

/-- The number of argument words a call passes, `0` for every other statement. -/
def Stmt.callArgCount : Stmt → Nat
  | .syscall _ _ args | .call _ _ args | .callTagWord _ _ _ args => args.size
  | _ => 0

def Stmt.usedRegs : Stmt → Array VReg
  | .constImm _ _          => #[]
  | .constRodata _ _       => #[]
  | .mov _ s               => #[s]
  | .binOp _ _ l r         => #[l, r]
  | .binImm _ _ l _        => #[l]
  | .neg64 _ s             => #[s]
  | .cmp _ _ l r           => #[l, r]
  | .load _ _ b _          => #[b]
  | .store _ b _ v         => #[b, v]
  | .storeImm _ b _ _      => #[b]
  | .loadStack _ _ _       => #[]
  | .storeStack _ _ v      => #[v]
  | .storeStackImm _ _ _   => #[]
  | .stackAddr _ _         => #[]
  | .syscall _ _ args      => args
  | .call _ _ args         => args
  | .rodataLoad _ _ i _ _  => #[i]
  | .alloc _ _             => #[]
  | .callTagWord _ _ _ args => args

def Term.usedRegs : Term → Array VReg
  | .jmp _ args                     => args
  | .br c _ ta _ ea                 => #[c] ++ ta ++ ea
  | .brCmp _ l r _ ta _ ea          => #[l, r] ++ ta ++ ea
  | .brCmpImm _ l _ _ ta _ ea       => #[l] ++ ta ++ ea
  | .ret v                          => #[v]
  | .unreach                        => #[]
  | .retTagWord t w                 => #[t, w]

def Term.succs : Term → Array BlockId
  | .jmp t _               => #[t]
  | .br _ t _ e _          => #[t, e]
  | .brCmp _ _ _ t _ e _   => #[t, e]
  | .brCmpImm _ _ _ t _ e _=> #[t, e]
  | .ret _                 => #[]
  | .unreach               => #[]
  | .retTagWord _ _        => #[]

/-! ### IR Pretty Printer (`--dump-ir`) -/

private def fmtVRegs (rs : Array VReg) : String :=
  String.intercalate ", " (rs.toList.map fun r => s!"v{r}")

def formatStmt : Stmt → String
  | .constImm d v          => s!"  v{d} = const {v} (0x{String.ofList (Nat.toDigits 16 v.toNat)})"
  | .constRodata d off     => s!"  v{d} = &.rodata+{off}"
  | .mov d s               => s!"  v{d} = v{s}"
  | .binOp op d l r        => s!"  v{d} = {repr op} v{l}, v{r}"
  | .binImm op d l imm     => s!"  v{d} = {repr op} v{l}, {imm}"
  | .neg64 d s             => s!"  v{d} = neg64 v{s}"
  | .cmp op d l r          => s!"  v{d} = cmp.{repr op} v{l}, v{r}"
  | .load sz d b off       => s!"  v{d} = load.{repr sz} [v{b} + {off}]"
  | .store sz b off v      => s!"  store.{repr sz} [v{b} + {off}], v{v}"
  | .storeImm sz b off imm => s!"  storeImm.{repr sz} [v{b} + {off}], {imm}"
  | .loadStack sz d off    => s!"  v{d} = load.{repr sz} [r10 + {off}]"
  | .storeStack sz off v   => s!"  store.{repr sz} [r10 + {off}], v{v}"
  | .storeStackImm sz off i=> s!"  storeImm.{repr sz} [r10 + {off}], {i}"
  | .stackAddr d off       => s!"  v{d} = r10 + {off}"
  | .alloc d size          => s!"  v{d} = alloc {size}"
  | .syscall none s a      => s!"  syscall {s}({fmtVRegs a})"
  | .syscall (some d) s a  => s!"  v{d} = syscall {s}({fmtVRegs a})"
  | .call none s a         => s!"  call {s}({fmtVRegs a})"
  | .call (some d) s a     => s!"  v{d} = call {s}({fmtVRegs a})"
  | .callTagWord t w s a   => s!"  v{t}, v{w} = call {s}({fmtVRegs a})"
  | .rodataLoad sz d i off n => s!"  v{d} = rodata.{repr sz} [.rodata+{off} + v{i}*{rodataStride sz}] (n={n})"

def formatTerm : Term → String
  | .jmp t a              => s!"  jmp bb{t}({fmtVRegs a})"
  | .br c t ta e ea       => s!"  br v{c}, bb{t}({fmtVRegs ta}), bb{e}({fmtVRegs ea})"
  | .brCmp op l r t ta e ea =>
    s!"  br.{repr op} v{l}, v{r}, bb{t}({fmtVRegs ta}), bb{e}({fmtVRegs ea})"
  | .brCmpImm op l imm t ta e ea =>
    s!"  br.{repr op} v{l}, {imm}, bb{t}({fmtVRegs ta}), bb{e}({fmtVRegs ea})"
  | .ret v                => s!"  ret v{v}"
  | .retTagWord t w       => s!"  ret v{t}, v{w}"
  | .unreach              => "  unreachable"

def formatFunc (f : Func) : String :=
  let hdr := s!"fn {f.name}({fmtVRegs f.params}) [stack={f.stackAllocBytes}B]:"
  let bStrs := f.blocks.toList.map fun b =>
    let bHdr := s!"bb{b.id}({fmtVRegs b.params}):"
    let sStrs := b.stmts.toList.map formatStmt
    String.intercalate "\n" ([bHdr] ++ sStrs ++ [formatTerm b.term])
  String.intercalate "\n" (hdr :: bStrs)

end LeanSVM.Compiler
