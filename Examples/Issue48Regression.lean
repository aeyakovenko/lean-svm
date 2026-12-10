/-
  Examples.Issue48Regression
  Build-time regression suite for the `Lower.lean` soundness findings of lean-svm#48.

  Every witness below either compiles under `compileEntrypointCertified` with EXACT
  `SolanaM.runEntry`-matching semantics (checked against `evalIRProg` of the certified optimized
  program on a grid of inputs) or is rejected with a specific, clear compiler error. A silent
  `--certify` pass with mismatching sBPF fails the build.

  1. [HIGH] Tail-call hijack across inlined mutual recursion (`probeRecScalarHijack`,
     `probeGuardHijack`): a self tail call reached from a NON-tail inlined helper must not jump
     to the enclosing loop block (dropping the helper's continuation, e.g. a `SolanaM.fail`).
  2. [MEDIUM-HIGH] Stack-frame escape guard bypasses: (A) phi-merged stack pointer
     (`probeStackLeak`), (B) laundering through `sysMemcpy` (`probeAutoLeakMemcpy`),
     (C) writes through caller out-pointers from `SolanaM Unit` helpers (`probeUnitOutPtrLeak`),
     (D) mutually recursive `@[noinline]` helpers (`probeMutStackEscape`), and (E) laundering
     through neighbouring (contiguous) allocations (`probeAdjLeak`, `probeDynAdjLeak`,
     `probeCpyAdjLeak`, `probeAutoAdjLeak`), and (F, Grok R45 F1) a frame pointer stored at a
     dynamic offset that reaches the CALLER's frame (`probeCrossFrame`), also relayed through a
     nested helper's parameter (`probeCrossRelay`); exact or rejected when auto-outlined
     (`probeAutoCrossFrame`). (G, Grok R52 `Cx65`) ANY load/store/`storeImm`/syscall buffer
     through a stack pointer must stay provably inside its `stackAlloc` buffer, whatever the
     value (`probeCursorClobber`, `probeCursorReg`, `probeFrameClobber`, `probeFrameRead`,
     `probeScalarRelay`, `probeMemsetClobber`, `probeMemcpyRead`, `probeStaticAbove`,
     `probeUnboundedStackIdx`, a caller buffer accessed by a helper at an unbounded offset:
     `probeEntryBufPoke`, `probeHelperBufPoke`; at the entrypoint, provably out-of-buffer offsets:
     `probeBranchLayout`, `probeAcrossCall`); bounded-reach escape `probeReachLeak` (vs
     `ctrlReachSafe`) and inline retry under a caller guard (`ctrlGuardedFill`). (H) Uninitialized
     reads of a reused outlined frame see `SolanaM`'s fresh zeros (`probeReadUninit`,
     `probeUninitViaCallee`, `probeUninitBelow`, `probeUninitMemcpy`, `probeUninitHash`). (I, Grok
     R63) Descriptor slice pointers stored into frame buffers must stay inside their `stackAlloc`
     buffer (`probeDescHash`), entry `memcpy`/`memmove` checks full length (`probeFarHi`), and
     entry dynamic-offset `stackAlloc` accesses force auto-outlined callees inline or reject
     `@[noinline]` callees (`probeDeadRead`, `probeDeadStore`, `ctrlDeadReadAutoInline`).
  3. [LOW-MEDIUM] Silent deletion of `.err` recovery branches on trapping hardware syscalls
     (`probeSysShaCatch`, `probeSysGetClockCatch`, `probeSysMemcpyCatch`, `probeHelperCatch`,
     `probeArgCatch`), also behind an identity `SvmStep` wrapper (Grok R45 F2: `probeLaunder`,
     `probeLaunderInline`, `probeLaunderBox`, `probeLaunderDeep`) or inside an `.ok` payload
     (`probeOkPayloadBox`, `probeOkPayloadNested`).
  4. [MEDIUM] Statement hygiene v4 sees `False`/`True` through plain definitions (Grok R45 F3:
     `HygProbe.hiddenFalseAnte`, `HygProbe.hiddenProofEx`, `HygProbe.hiddenTrue`); v5 also sees
     compound and `@[irreducible]` stand-ins and `δ`-tautologies (Grok R52 F2-F4 & R63:
     `HygProbe.notTrueAnte`, `andFalseAnte`, `piFalseAnte`, `badEqAnte`, `truOrConcl`, `idPtoP`,
     `pToIdP`, `iffRefl`, `idIff`, `iffId`, `irrAnte`, `nestedFal`).

  Positive controls check that legitimate patterns still compile with exact semantics:
  tail-recursive loops calling non-recursive helpers, `@[noinline]` helpers building
  pointer-holding scratch structures in their own frame (CPI/`sol_sha256` descriptor style),
  scalar writes through caller out-pointers, and standard `do`-notation syscall error
  propagation (including the `SolanaM.runEntry` entrypoint shape), BOUNDED dynamic-index
  scalar stores into a helper's own stack array, a guard-bounded (`require (n ≤ 16)`) syscall
  length, an account-memory dynamic index, a callee that writes a buffer before the caller reads
  it, an identity `SvmStep` wrapper around a propagated syscall result, and user-level `.err`
  recovery downstream of a trapping syscall's scalar `.ok` result.
-/
import LeanSVM
import LeanSVM.Verify.Hygiene

open LeanSVM

namespace Examples.Issue48Regression

/-! ### 1. Tail-call hijack across inlined mutual recursion -/

mutual
partial def recScalarOuter (n m : UInt64) : UInt64 :=
  if n == 0 then m
  else if m == 0 then recScalarOuter (n - 1) m
  else recScalarInner n + 1

partial def recScalarInner (n : UInt64) : UInt64 :=
  recScalarOuter (n - 1) 0
end

def probeRecScalarHijack (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input 0
  let m ← loadU64 input 8
  let res := recScalarOuter n m
  if res == 0 then SolanaM.fail 77 else pure ()

mutual
partial def guardOuter (n m : UInt64) : SolanaM Unit := do
  if n == 0 then
    if m == 0 then pure () else SolanaM.fail 77
  else if m == 0 then
    guardOuter (n - 1) m
  else
    guardInner n
    SolanaM.fail 99

partial def guardInner (n : UInt64) : SolanaM Unit :=
  guardOuter (n - 1) 0
end

def probeGuardHijack (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input 0
  let m ← loadU64 input 8
  guardOuter n m

/-! ### 2. Stack-frame escape guard bypasses -/

/-- (A) Stack pointer merged through a CFG join (block parameter), stored and reloaded. -/
@[noinline]
def helperStackViaJp (c : UInt64) : SolanaM Ptr := do
  let slot ← stackAlloc 16
  let a ← stackAlloc 8
  storeU64 a 0 c
  let s : Ptr := if c == 0 then slot else slot + 8
  storeU64 s 0 a
  let q ← loadU64 s 0
  pure q

def probeStackLeak (input : Ptr) : SolanaM Unit := do
  let x ← loadU64 input 0
  let p1 ← helperStackViaJp x
  let p2 ← helperStackViaJp (x + 1)
  let v1 ← loadU64 p1 0
  let v2 ← loadU64 p2 0
  if v1 == v2 then SolanaM.fail 99 else pure ()

/-- (B) Stack pointer laundered through `sysMemcpy` (no `@[noinline]`: auto-outline candidate). -/
def autoHelperLeakMemcpy (c : UInt64) : SolanaM UInt64 := do
  let slot ← stackAlloc 8
  let tmp ← stackAlloc 8
  let a ← stackAlloc 8
  storeU64 a 0 c
  storeU64 tmp 0 a
  memcpy slot tmp 8
  let q ← loadU64 slot 0
  let r1 := q + 1
  let r2 := r1 - 1
  if c == 999 then SolanaM.fail 5 else pure r2

def probeAutoLeakMemcpy (input : Ptr) : SolanaM Unit := do
  let x ← loadU64 input 0
  let p1 ← autoHelperLeakMemcpy x
  let p2 ← autoHelperLeakMemcpy (x + 1)
  let v1 ← loadU64 p1 0
  let v2 ← loadU64 p2 0
  if v1 == v2 then SolanaM.fail 77 else pure ()

/-- (C) `SolanaM Unit` helper writing its own stack pointer through a caller out-pointer. -/
def autoHelperUnitOutPtr (outPtr : Ptr) (c : UInt64) : SolanaM Unit := do
  let a ← stackAlloc 8
  storeU64 a 0 c
  let t1 := c + 1
  let t2 := t1 * 3
  let t3 := t2 ^^^ 7
  let t4 := t3 + 2
  let t5 := t4 - 1
  if t5 == 999999 then SolanaM.fail 55 else pure ()
  storeU64 outPtr 0 a

def probeUnitOutPtrLeak (input : Ptr) : SolanaM Unit := do
  let x ← loadU64 input 0
  let out1 ← stackAlloc 8
  let out2 ← stackAlloc 8
  autoHelperUnitOutPtr out1 x
  autoHelperUnitOutPtr out2 (x + 1)
  let p1 ← loadU64 out1 0
  let p2 ← loadU64 out2 0
  let v1 ← loadU64 p1 0
  let v2 ← loadU64 p2 0
  if v1 == v2 then SolanaM.fail 88 else pure ()

/-- (C') Same leak, but forced outlined via `@[noinline]`: must be rejected. -/
@[noinline]
def noinlineUnitOutPtr (outPtr : Ptr) (c : UInt64) : SolanaM Unit := do
  let a ← stackAlloc 8
  storeU64 a 0 c
  storeU64 outPtr 0 a

def probeNoinlineUnitOutPtrLeak (input : Ptr) : SolanaM Unit := do
  let x ← loadU64 input 0
  let out1 ← stackAlloc 8
  noinlineUnitOutPtr out1 x
  let p1 ← loadU64 out1 0
  let v1 ← loadU64 p1 0
  if v1 == x then pure () else SolanaM.fail 3

-- (D) Mutually recursive `@[noinline]` helpers passing a stack pointer into an in-progress one.
mutual
@[noinline] partial def mutEscA (p : Ptr) (n : UInt64) : SolanaM Ptr := do
  if n == 0 then pure p
  else mutEscB (n - 1)

@[noinline] partial def mutEscB (n : UInt64) : SolanaM Ptr := do
  let buf ← stackAlloc 32
  storeU64 buf 0 (n + 100)
  mutEscA buf n
end

def probeMutStackEscape (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input 0
  let p1 ← mutEscA 0 n
  let p2 ← mutEscA 0 (n + 1)
  let v1 ← loadU64 p1 0
  let v2 ← loadU64 p2 0
  if v1 == v2 then SolanaM.fail 88 else pure ()

/-- (E1) Laundering through a NEIGHBOURING allocation: stack allocations are contiguous, so
    `b + 8` is `a`. The pointer stored through `b + 8` is read back through `a`. -/
@[noinline] def adjLeak (c : UInt64) : SolanaM UInt64 := do
  let a ← stackAlloc 8
  let b ← stackAlloc 8
  let x ← stackAlloc 8
  storeU64 x 0 c
  storeU64 b 8 x
  loadU64 a 0

def probeAdjLeak (input : Ptr) : SolanaM Unit := do
  let v ← loadU64 input 0
  let p1 ← adjLeak v
  let p2 ← adjLeak (v + 1)
  let v1 ← loadU64 p1 0
  let v2 ← loadU64 p2 0
  if v1 == v2 then SolanaM.fail 99 else pure ()

/-- (E2) Same, with a dynamic (input-controlled) offset from the neighbour. -/
@[noinline] def dynAdjLeak (c k : UInt64) : SolanaM UInt64 := do
  let a ← stackAlloc 8
  let b ← stackAlloc 8
  let x ← stackAlloc 8
  storeU64 x 0 c
  storeU64 (b + k) 0 x
  loadU64 a 0

def probeDynAdjLeak (input : Ptr) : SolanaM Unit := do
  let v ← loadU64 input 0
  let k ← loadU64 input 8
  let p1 ← dynAdjLeak v k
  let p2 ← dynAdjLeak (v + 1) k
  let v1 ← loadU64 p1 0
  let v2 ← loadU64 p2 0
  if v1 == v2 then SolanaM.fail 99 else pure ()

/-- (E3) `sysMemcpy` overrun: copying 16 bytes from an 8-byte buffer also copies the pointer
    stored in its neighbour. -/
@[noinline] def cpyAdjLeak (c : UInt64) : SolanaM UInt64 := do
  let holder ← stackAlloc 8
  let src ← stackAlloc 8
  let dst ← stackAlloc 16
  let x ← stackAlloc 8
  storeU64 x 0 c
  storeU64 holder 0 x
  storeU64 src 0 c
  memcpy dst src 16
  loadU64 dst 8

def probeCpyAdjLeak (input : Ptr) : SolanaM Unit := do
  let v ← loadU64 input 0
  let p1 ← cpyAdjLeak v
  let p2 ← cpyAdjLeak (v + 1)
  let v1 ← loadU64 p1 0
  let v2 ← loadU64 p2 0
  if v1 == v2 then SolanaM.fail 99 else pure ()

/-- (E4) Non-`@[noinline]` neighbour laundering (auto-outline candidate): exact or rejected. -/
def autoAdjLeak (c : UInt64) : SolanaM UInt64 := do
  let a ← stackAlloc 8
  let b ← stackAlloc 8
  let x ← stackAlloc 8
  storeU64 x 0 c
  storeU64 b 8 x
  let q ← loadU64 a 0
  let r1 := q + 3
  let r2 := r1 - 3
  if c == 999 then SolanaM.fail 5 else pure r2

def probeAutoAdjLeak (input : Ptr) : SolanaM Unit := do
  let v ← loadU64 input 0
  let p1 ← autoAdjLeak v
  let p2 ← autoAdjLeak (v + 1)
  let v1 ← loadU64 p1 0
  let v2 ← loadU64 p2 0
  if v1 == v2 then SolanaM.fail 99 else pure ()

/-- (F1, Grok R45 F1) Frame pointer stored at `x - k` with `k = 4096` reloaded from memory (not
    a foldable constant): an outlined call frame sits at the caller's `r10 + 4096`, so in sBPF
    this hits the CALLER's first slot (`SolanaM`'s single descending cursor does not). -/
@[noinline] def leakAcrossFrame (sink : Ptr) : SolanaM Unit := do
  let x ← stackAlloc 8
  storeU64 x 0 42
  let tmp ← stackAlloc 8
  storeU64 tmp 0 4096
  storeU64 sink 0 1
  let k ← loadU64 tmp 0
  storeU64 (x - k) 0 x

def probeCrossFrame (_input : Ptr) : SolanaM Unit := do
  let slot ← stackAlloc 8
  storeU64 slot 0 0
  let sink ← stackAlloc 8
  leakAcrossFrame sink
  let p ← loadU64 slot 0
  if p == 0 then pure () else SolanaM.fail 77

/-- (F2) Relay: `relayOuter`'s frame pointer is written two frames down by `relayInner`. -/
@[noinline] def relayInner (p sink : Ptr) : SolanaM Unit := do
  let z ← stackAlloc 8
  storeU64 z 0 5
  let tmp ← stackAlloc 8
  storeU64 tmp 0 8192
  storeU64 sink 0 1
  let k ← loadU64 tmp 0
  storeU64 (z - k) 0 p

@[noinline] def relayOuter (sink : Ptr) : SolanaM Unit := do
  let x ← stackAlloc 8
  storeU64 x 0 42
  relayInner x sink
  let v ← loadU64 x 0
  storeU64 sink 0 v

def probeCrossRelay (_input : Ptr) : SolanaM Unit := do
  let slot ← stackAlloc 8
  storeU64 slot 0 0
  let sink ← stackAlloc 8
  relayOuter sink
  let p ← loadU64 slot 0
  if p == 0 then pure () else SolanaM.fail 77

/-- (F3) Same store in an auto-outline candidate (no `@[noinline]`): exact or rejected. -/
def autoLeakAcrossFrame (sink : Ptr) : SolanaM Unit := do
  let x ← stackAlloc 8
  storeU64 x 0 42
  let tmp ← stackAlloc 8
  storeU64 tmp 0 4096
  storeU64 sink 0 1
  let k ← loadU64 tmp 0
  storeU64 (x - k) 0 x
  storeU64 sink 8 2
  storeU64 sink 16 3

def probeAutoCrossFrame (_input : Ptr) : SolanaM Unit := do
  let slot ← stackAlloc 8
  storeU64 slot 0 0
  let sink ← stackAlloc 24
  autoLeakAcrossFrame sink
  autoLeakAcrossFrame sink
  let p ← loadU64 slot 0
  if p == 0 then pure () else SolanaM.fail 77

/-! ### 3. `.err` recovery on trapping hardware syscalls -/

def probeSysShaCatch (_input : Ptr) : SolanaM Unit := fun s =>
  match sysSha256 0 1 0 s with
  | .ok _ s' => .err 5 s'
  | .err _ s' => .ok () s'

def probeSysGetClockCatch (input : Ptr) : SolanaM Unit := fun s =>
  match sysGetClock input s with
  | .ok _ s' => .err 6 s'
  | .err _ s' => .ok () s'

def probeSysMemcpyCatch (input : Ptr) : SolanaM Unit := fun s =>
  match sysMemcpy input (input + 1) 8 s with
  | .ok _ s' => .err 7 s'
  | .err _ s' => .ok () s'

/-- Standard propagation inside a helper, recovery in its caller (transitive case). -/
def hashBad : SolanaM UInt64 := do
  let rc ← sysSha256 0 1 0
  pure (rc + 1)

def probeHelperCatch (_input : Ptr) : SolanaM Unit := fun s =>
  match hashBad s with
  | .ok _ s' => .err 5 s'
  | .err _ s' => .ok () s'

/-- Outlined helper recovering from `.err` of its `SvmStep` ARGUMENT: first outlined through a
    harmless call, then handed a trapping syscall result (must still be caught). -/
@[noinline] def recoverStep (r : SvmStep Unit) : SvmStep Unit :=
  match r with
  | .err _ s => .ok () s
  | ok => ok

def probeArgCatch (_input : Ptr) : SolanaM Unit := fun s =>
  match recoverStep (.ok () s) with
  | .err c s1 => .err c s1
  | .ok _ s1 => recoverStep (sysMemcpy 8 9 8 s1)

/-- (Grok R45 F2) Identity wrapper: its result carries the trapping `sysMemcpy` `.err`. -/
@[noinline] def launderStep (r : SvmStep Unit) : SvmStep Unit := r

def probeLaunder (_input : Ptr) : SolanaM Unit := fun s =>
  match launderStep (sysMemcpy 8 9 8 s) with
  | .ok _ s' => .err 7 s'
  | .err _ s' => .ok () s'

/-- Inlined identity wrapper. -/
def launderInl (r : SvmStep Unit) : SvmStep Unit := r

def probeLaunderInline (_input : Ptr) : SolanaM Unit := fun s =>
  match launderInl (sysMemcpy 8 9 8 s) with
  | .ok _ s' => .err 7 s'
  | .err _ s' => .ok () s'

/-- Wrapped in a structure by an outlined helper, then projected back out. -/
structure StepBox where
  step : SvmStep Unit
  tag : UInt64

@[noinline] def boxStep (r : SvmStep Unit) : StepBox := ⟨r, 1⟩

def probeLaunderBox (_input : Ptr) : SolanaM Unit := fun s =>
  match (boxStep (sysMemcpy 8 9 8 s)).step with
  | .ok _ s' => .err 7 s'
  | .err _ s' => .ok () s'

/-- Outlined helper recovering from a value DERIVED from its argument (via `launderStep`), first
    outlined through a harmless call. -/
@[noinline] def recoverDeep (r : SvmStep Unit) : SvmStep Unit :=
  let r2 := launderStep r
  match r2 with
  | .err _ s => .ok () s
  | ok => ok

def probeLaunderDeep (_input : Ptr) : SolanaM Unit := fun s =>
  match recoverDeep (.ok () s) with
  | .err c s1 => .err c s1
  | .ok _ s1 => recoverDeep (sysMemcpy 8 9 8 s1)

/-- The trapping step returned INSIDE an `.ok` payload (a structure), the outer `.err` propagated. -/
@[noinline] def okBoxStep (r : SvmStep Unit) : SolanaM StepBox := fun s => .ok ⟨r, 1⟩ s

def probeOkPayloadBox (_input : Ptr) : SolanaM Unit := fun s =>
  match okBoxStep (sysMemcpy 8 9 8 s) s with
  | .err e s1 => .err e s1
  | .ok b _ =>
    match b.step with
    | .ok _ s' => .err 7 s'
    | .err _ s' => .ok () s'

/-- Same with a nested `SolanaM (SvmStep Unit)` payload. -/
@[noinline] def okNestStep (r : SvmStep Unit) : SolanaM (SvmStep Unit) := fun s => .ok r s

def probeOkPayloadNested (_input : Ptr) : SolanaM Unit := fun s =>
  match okNestStep (sysMemcpy 8 9 8 s) s with
  | .err e s1 => .err e s1
  | .ok r _ =>
    match r with
    | .ok _ s' => .err 7 s'
    | .err _ s' => .ok () s'

/-! ### 2G. Frame accesses must stay inside their `stackAlloc` buffer (Grok R52 `Cx65`)

`SolanaM` lays every `stackAlloc` out on ONE descending cursor; sBPF gives every outlined call a
fresh frame at the caller's `r10 + 4096`. A dynamic offset `x ± k` therefore reaches a caller slot
for `k = 16` in `SolanaM` but for `k = 4096` in sBPF, whatever the stored or loaded value is. Each
probe reads `k` from the input, so the offset is not a foldable immediate. -/

@[noinline] def cursorClobber (sink : Ptr) (k : UInt64) : SolanaM Unit := do
  let x ← stackAlloc 8
  storeU64 (x + k) 0 42
  storeU64 sink 0 1

def probeCursorClobber (input : Ptr) : SolanaM Unit := do
  let k ← loadU64 input 0
  let slot ← stackAlloc 8
  storeU64 slot 0 0
  let sink ← stackAlloc 8
  cursorClobber sink k
  let v ← loadU64 slot 0
  if v == 0 then pure () else SolanaM.fail 77

/-- Same address, register-valued store (`k + 7`), so it is not folded into `storeImm`. -/
@[noinline] def cursorReg (sink : Ptr) (k : UInt64) : SolanaM Unit := do
  let x ← stackAlloc 8
  let w := k + 7
  storeU64 (x + k) 0 w
  storeU64 sink 0 1

def probeCursorReg (input : Ptr) : SolanaM Unit := do
  let k ← loadU64 input 0
  let slot ← stackAlloc 8
  storeU64 slot 0 0
  let sink ← stackAlloc 8
  cursorReg sink k
  let v ← loadU64 slot 0
  if v == 0 then pure () else SolanaM.fail 77

@[noinline] def frameClobber (sink : Ptr) (k : UInt64) : SolanaM Unit := do
  let x ← stackAlloc 8
  storeU64 (x - k) 0 42
  storeU64 sink 0 1

def probeFrameClobber (input : Ptr) : SolanaM Unit := do
  let k ← loadU64 input 0
  let slot ← stackAlloc 8
  storeU64 slot 0 0
  let sink ← stackAlloc 8
  frameClobber sink k
  let v ← loadU64 slot 0
  if v == 0 then pure () else SolanaM.fail 77

/-- A LOAD through `x - k` observes the caller's slot. -/
@[noinline] def frameRead (sink : Ptr) (k : UInt64) : SolanaM Unit := do
  let x ← stackAlloc 8
  storeU64 sink 0 1
  let v ← loadU64 (x - k) 0
  if v == 99 then SolanaM.fail 77 else pure ()

def probeFrameRead (input : Ptr) : SolanaM Unit := do
  let k ← loadU64 input 0
  let slot ← stackAlloc 8
  storeU64 slot 0 99
  let sink ← stackAlloc 8
  frameRead sink k

/-- Two-level relay of a scalar store (`k = 8192`). -/
@[noinline] def relayScalarInner (sink : Ptr) (k : UInt64) : SolanaM Unit := do
  let z ← stackAlloc 8
  storeU64 (z - k) 0 42
  storeU64 sink 0 1

@[noinline] def relayScalarOuter (sink : Ptr) (k : UInt64) : SolanaM Unit := do
  let _x ← stackAlloc 8
  relayScalarInner sink k

def probeScalarRelay (input : Ptr) : SolanaM Unit := do
  let k ← loadU64 input 0
  let slot ← stackAlloc 8
  storeU64 slot 0 0
  let sink ← stackAlloc 8
  relayScalarOuter sink k
  let v ← loadU64 slot 0
  if v == 0 then pure () else SolanaM.fail 77

/-- Syscall buffers count too: `sol_memset_` through `x - k`. -/
@[noinline] def memsetClobber (sink : Ptr) (k : UInt64) : SolanaM Unit := do
  let x ← stackAlloc 8
  memset (x - k) 42 8
  storeU64 sink 0 1

def probeMemsetClobber (input : Ptr) : SolanaM Unit := do
  let k ← loadU64 input 0
  let slot ← stackAlloc 8
  storeU64 slot 0 0
  let sink ← stackAlloc 8
  memsetClobber sink k
  let v ← loadU64 slot 0
  if v == 0 then pure () else SolanaM.fail 77

/-- `sol_memcpy_` reading through `x - k`. -/
@[noinline] def memcpyRead (sink : Ptr) (k : UInt64) : SolanaM Unit := do
  let x ← stackAlloc 8
  memcpy sink (x - k) 8

def probeMemcpyRead (input : Ptr) : SolanaM Unit := do
  let k ← loadU64 input 0
  let slot ← stackAlloc 8
  storeU64 slot 0 99
  let sink ← stackAlloc 8
  storeU64 sink 0 0
  memcpyRead sink k
  let v ← loadU64 sink 0
  if v == 99 then SolanaM.fail 77 else pure ()

/-- A constant offset past the buffer is out of bounds too (`x + 16` of an 8-byte buffer). -/
@[noinline] def staticAbove (sink : Ptr) : SolanaM Unit := do
  let x ← stackAlloc 8
  storeU64 x 16 42
  storeU64 sink 0 1

def probeStaticAbove (_input : Ptr) : SolanaM Unit := do
  let slot ← stackAlloc 8
  storeU64 slot 0 0
  let sink ← stackAlloc 8
  staticAbove sink
  let v ← loadU64 slot 0
  if v == 0 then pure () else SolanaM.fail 77

/-- Unbounded stack index: rejected (`n * 8` may leave `buf`). -/
@[noinline] def unboundedStackIdx (n : UInt64) : SolanaM UInt64 := do
  let buf ← stackAlloc 64
  storeU64 (buf + n * 8) 0 1
  loadU64 buf 0

def probeUnboundedStackIdx (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input 0
  let v ← unboundedStackIdx n
  if v == 0 then pure () else SolanaM.fail 9

/-- Entrypoint: exclusive branches share stack slots, so `d + 8` is `a` in `SolanaM` (else-branch)
    but the branch's `b` in sBPF. Provably outside `d`'s 8 bytes: rejected even at the entry. -/
def probeBranchLayout (input : Ptr) : SolanaM Unit := do
  let c ← loadU64 input 0
  let a ← stackAlloc 8
  storeU64 a 0 0
  if c == 1 then
    let b ← stackAlloc 8
    storeU64 b 0 5
  else pure ()
  let d ← stackAlloc 8
  storeU64 d 8 42
  let v ← loadU64 a 0
  if v == 42 then SolanaM.fail 77 else pure ()

@[noinline] def touchSlot (sink : Ptr) : SolanaM Unit := do
  let x ← stackAlloc 8
  storeU64 x 0 7
  let y ← loadU64 x 0
  storeU64 sink 0 y

/-- Entrypoint: an outlined call between two allocations separates them in `SolanaM` only. -/
def probeAcrossCall (_input : Ptr) : SolanaM Unit := do
  let a ← stackAlloc 8
  storeU64 a 0 0
  touchSlot a
  let b ← stackAlloc 8
  storeU64 b 8 42
  let v ← loadU64 a 0
  if v == 42 then SolanaM.fail 77 else pure ()

/-- A caller's buffer accessed by a helper at an UNBOUNDED offset (`p + k`): rejected whether the
    caller is the entrypoint or an outlined helper. -/
@[noinline] def pokeAt (p : Ptr) (k : UInt64) : SolanaM UInt64 := do
  let t ← stackAlloc 8
  storeU64 t 0 1
  storeU64 (p + k) 0 42
  loadU64 t 0

def probeEntryBufPoke (input : Ptr) : SolanaM Unit := do
  let k ← loadU64 input 0
  let slot ← stackAlloc 8
  storeU64 slot 0 0
  let v ← pokeAt slot k
  if v == 42 then SolanaM.fail 77 else pure ()

@[noinline] def helperBufPoke (k : UInt64) : SolanaM UInt64 := do
  let slot ← stackAlloc 8
  storeU64 slot 0 0
  let _ ← pokeAt slot k
  loadU64 slot 0

def probeHelperBufPoke (input : Ptr) : SolanaM Unit := do
  let k ← loadU64 input 0
  let v ← helperBufPoke k
  if v == 0 then pure () else SolanaM.fail 77

/-- Inline retry: the auto-outlined loop only knows `i < 16` (128 bytes), but the `@[noinline]`
    caller's guard keeps `i < n ≤ 4` inside its 32-byte buffer, so it is re-lowered with the loop
    inlined and certifies. -/
def fillGuarded (buf : Ptr) (i n : UInt64) : SolanaM Unit := do
  if _h : i < 16 then
    if i < n then
      storeU64 (buf + i * 8) 0 (i + 1)
      log64 i n 0 0 0
      fillGuarded buf (i + 1) n
termination_by (16 - i.toNat)
decreasing_by
  have hlt : i.toNat < 16 := UInt64.lt_iff_toNat_lt.mp _h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  omega

@[noinline] def guardedFill (n : UInt64) : SolanaM UInt64 := do
  SolanaM.require (n <= 4) 3
  let buf ← stackAlloc 32
  storeU64 buf 0 0
  fillGuarded buf 0 n
  fillGuarded buf 0 (n &&& 1)
  loadU64 buf 0

def ctrlGuardedFill (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input 0
  let v ← guardedFill (n &&& 7)
  if v == 0 then pure () else SolanaM.fail 9

/-- Bounded reach: `pickWord` only reads `p[0, 16)`, so a frame pointer stored at `b + 8` reaches
    its result (an escape), but one stored at `b + 16` does not. -/
@[noinline] def pickWord (p : Ptr) (i : UInt64) : SolanaM UInt64 := loadU64 (p + (i &&& 1) * 8) 0

@[noinline] def reachLeak (c : UInt64) : SolanaM UInt64 := do
  let b ← stackAlloc 24
  let x ← stackAlloc 8
  storeU64 x 0 c
  storeU64 b 0 c
  storeU64 b 8 x
  storeU64 b 16 c
  pickWord b c

def probeReachLeak (input : Ptr) : SolanaM Unit := do
  let c ← loadU64 input 0
  let p ← reachLeak c
  let v ← loadU64 p 0
  if v == c + 1 then SolanaM.fail 77 else pure ()

@[noinline] def reachSafe (c : UInt64) : SolanaM UInt64 := do
  let b ← stackAlloc 24
  let x ← stackAlloc 8
  storeU64 x 0 c
  storeU64 b 0 c
  storeU64 b 8 (c + 1)
  storeU64 b 16 x
  pickWord b c

def ctrlReachSafe (input : Ptr) : SolanaM Unit := do
  let c ← loadU64 input 0
  let v ← reachSafe c
  if v == c || v == c + 1 then pure () else SolanaM.fail 9

/-! ### 2H. Fresh-stack zeros in reused outlined frames (Grok R52 follow-up)

`SolanaM` serves each `stackAlloc` from fresh (zero) stack memory; an sBPF frame is reused by every
call at its depth. The compiler zero-fills exactly the frame words an outlined helper may read
before writing them (`uninitZeroWords`), so each probe calls its helper twice and must be exact. -/

@[noinline] def readUninit (c : UInt64) : SolanaM UInt64 := do
  let x ← stackAlloc 8
  let v ← loadU64 x 0
  storeU64 x 0 c
  pure v

def probeReadUninit (_input : Ptr) : SolanaM Unit := do
  let a ← readUninit 5
  let b ← readUninit 6
  if a + b == 0 then pure () else SolanaM.fail 77

@[noinline] def readThrough (p : Ptr) : SolanaM UInt64 := loadU64 p 0
@[noinline] def readBelow (p : Ptr) : SolanaM UInt64 := loadU64 (p - 8) 0
@[noinline] def writeThrough (p : Ptr) (c : UInt64) : SolanaM Unit := storeU64 p 0 c

/-- A callee reads the caller helper's uninitialized buffer. -/
@[noinline] def uninitViaCallee (c : UInt64) : SolanaM UInt64 := do
  let x ← stackAlloc 8
  let v ← readThrough x
  storeU64 x 0 c
  pure v

def probeUninitViaCallee (_input : Ptr) : SolanaM Unit := do
  let a ← uninitViaCallee 5
  let b ← uninitViaCallee 6
  if a + b == 0 then pure () else SolanaM.fail 77

/-- A callee reads BELOW the passed pointer. -/
@[noinline] def uninitBelow (c : UInt64) : SolanaM UInt64 := do
  let x ← stackAlloc 16
  let v ← readBelow (x + 8)
  storeU64 x 0 c
  storeU64 x 8 c
  pure v

def probeUninitBelow (_input : Ptr) : SolanaM Unit := do
  let a ← uninitBelow 5
  let b ← uninitBelow 6
  if a + b == 0 then pure () else SolanaM.fail 77

/-- `sol_memcpy_` out of an uninitialized buffer. -/
@[noinline] def uninitMemcpy (sink : Ptr) (c : UInt64) : SolanaM Unit := do
  let x ← stackAlloc 8
  memcpy sink x 8
  storeU64 x 0 c

def probeUninitMemcpy (_input : Ptr) : SolanaM Unit := do
  let sink ← stackAlloc 8
  uninitMemcpy sink 5
  uninitMemcpy sink 6
  let v ← loadU64 sink 0
  if v == 0 then pure () else SolanaM.fail 77

/-- `sol_sha256` over a descriptor whose slice is only written after hashing. -/
@[noinline] def uninitHash (c : UInt64) : SolanaM UInt64 := do
  let data ← stackAlloc 16
  let desc ← stackAlloc 16
  storeU64 desc 0 data
  storeU64 desc 8 16
  let out ← stackAlloc 32
  let _ ← sha256 desc 1 out
  storeU64 data 0 c
  storeU64 data 8 c
  loadU64 out 0

def probeUninitHash (_input : Ptr) : SolanaM Unit := do
  let a ← uninitHash 5
  let b ← uninitHash 6
  if a == b then pure () else SolanaM.fail 77

/-- A callee that writes the buffer first (`mustWrites`): exact, and no zero-fill is needed. -/
@[noinline] def writtenByCallee (c : UInt64) : SolanaM UInt64 := do
  let x ← stackAlloc 8
  writeThrough x c
  loadU64 x 0

def ctrlWrittenByCallee (_input : Ptr) : SolanaM Unit := do
  let a ← writtenByCallee 5
  let b ← writtenByCallee 6
  if a + b == 11 then pure () else SolanaM.fail 77

/-- Guard-bounded length (`require (n ≤ 16)`): provably inside the buffer, stays outlined. -/
@[noinline] def guardedLen (n : UInt64) : SolanaM UInt64 := do
  SolanaM.require (n <= 16) 3
  let buf ← stackAlloc 128
  memset buf 7 (n * 8)
  loadU64 buf 0

def ctrlGuardedLen (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input 0
  let v ← guardedLen (n &&& 31)
  if v == 0 then pure () else SolanaM.fail 9

/-- Account-memory dynamic index (not a stack pointer): stays outlined. -/
@[noinline] def accountIdx (p : Ptr) (n : UInt64) : SolanaM UInt64 := do
  loadU64 (p + n * 8) 0

def ctrlAccountIdx (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input 0
  let v ← accountIdx input (n &&& 1)
  if v == 77 then SolanaM.fail 9 else pure ()

/-! ### 2I. Descriptor slice bounds, entry syscall length, & entry dynamic offset + calls (Grok R63) -/

/-- Outlined `sol_sha256` whose descriptor slice entry points outside its `stackAlloc` (`x - k`). -/
@[noinline] def hashCrossDyn (k : UInt64) : SolanaM UInt64 := do
  let x ← stackAlloc 8
  storeU64 x 0 1
  let desc ← stackAlloc 16
  storeU64 desc 0 (x - k)
  storeU64 desc 8 8
  let out ← stackAlloc 32
  let _ ← sha256 desc 1 out
  loadU64 out 0

def probeDescHash (input : Ptr) : SolanaM Unit := do
  let k ← loadU64 input 0
  let slot ← stackAlloc 8
  storeU64 slot 0 0x1111222233334444
  let h ← hashCrossDyn k
  SolanaM.fail h

@[noinline] def touchWord : SolanaM Unit := do
  let x ← stackAlloc 8
  storeU64 x 0 42

/-- Entrypoint dynamic load on its own `stackAlloc` while an outlined call runs: rejected. -/
def probeDeadRead (input : Ptr) : SolanaM Unit := do
  let k ← loadU64 input 0
  let a ← stackAlloc 8
  storeU64 a 0 99
  touchWord
  let b ← stackAlloc 8
  storeU64 b 0 0
  let v ← loadU64 (b + k) 0
  if v == 99 then SolanaM.fail 77 else pure ()

/-- Entrypoint dynamic store on its own `stackAlloc` while an outlined call runs: rejected. -/
def probeDeadStore (input : Ptr) : SolanaM Unit := do
  let k ← loadU64 input 0
  let a ← stackAlloc 8
  storeU64 a 0 7
  touchWord
  let b ← stackAlloc 8
  storeU64 b 0 0
  storeU64 (b + k) 0 99
  let v ← loadU64 a 0
  if v == 99 then SolanaM.fail 77 else pure ()

/-- Entrypoint `memcpy` with unbounded length on a `stackAlloc` buffer: rejected. -/
def probeFarHi (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input 0
  let a ← stackAlloc 8
  storeU64 a 0 99
  touchWord
  let buf ← stackAlloc 8
  storeU64 buf 0 0
  let dst : UInt64 := 0x400000000
  memcpy dst buf n
  let v ← loadU64 dst 8
  if v == 99 then SolanaM.fail 77 else pure ()

/-- Auto-outlined helper alongside an entry dynamic-offset `stackAlloc` read: forced inline. -/
def touchAutoDead (c : UInt64) : SolanaM Unit := do
  let x ← stackAlloc 8
  storeU64 x 0 c
  log64 c 0 0 0 0
  let t1 := c + 1
  let t2 := t1 * 3
  let t3 := t2 ^^^ 7
  if t3 == 999999 then SolanaM.fail 5 else pure ()

def ctrlDeadReadAutoInline (input : Ptr) : SolanaM Unit := do
  let m ← loadU64 input 0
  let a ← stackAlloc 8
  storeU64 a 0 99
  touchAutoDead 1
  touchAutoDead 2
  let b ← stackAlloc 8
  storeU64 b 0 0
  let tmp ← stackAlloc 8
  storeU64 tmp 0 (if m == 1 then 24 else 0)
  let off ← loadU64 tmp 0
  let v ← loadU64 (b + off) 0
  if v == 99 then SolanaM.fail 77 else pure ()

/-! ### 5. Linear `SvmState` enforcement: reject state reuse, duplication, and fabrication (lean-svm#54)

`Lower.lean` erases `SvmState` to in-place sBPF memory without rollback. Any program that reuses
an earlier `SvmState` (e.g. `StateT`-style `try`/`catch`, continuing from an earlier state after
`.ok`/`.err`, smuggling a stale state through a struct or join point, duplicating a state across
arguments, or passing a synthetic `SvmState.empty`) must be rejected. -/

@[inline] def tryCatchRollback (x : SolanaM α) (h : UInt64 → SolanaM α) : SolanaM α := fun s =>
  match x s with
  | .ok a s' => .ok a s'
  | .err e _ => h e s

@[inline] def tryCatchLinear (x : SolanaM α) (h : UInt64 → SolanaM α) : SolanaM α := fun s =>
  match x s with
  | .ok a s' => .ok a s'
  | .err e s' => h e s'

@[noinline] def srWriteThenThrow (p : Ptr) : SolanaM Unit := do
  storeU64 p 0 0xDEAD
  SolanaM.fail 7

@[noinline] def srWriteOk (p : Ptr) : SolanaM Unit :=
  storeU64 p 0 0xDEAD

/-- Exact lean-svm#54 repro #1: `try`/`catch` continuing from pre-call `s` after `.err`. -/
def probeTryCatchRollback (input : Ptr) : SolanaM Unit :=
  tryCatchRollback (srWriteThenThrow input) (fun _ => pure ())

/-- Exact lean-svm#54 repro #2: reading stack buffer from pre-call `s` after `.err`. -/
def probeReuseAfterErr (_input : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 8
  storeU64 buf 0 1
  fun s => match srWriteThenThrow buf s with
    | .err _ _ => (do
        let v ← loadU64 buf 0
        if v == 1 then SolanaM.fail 11 else SolanaM.fail 22) s
    | .ok () s' => SolanaM.fail 33 s'

/-- Exact lean-svm#54 repro #3: reading stack buffer from pre-call `s` after `.ok`. -/
def probeReuseAfterOk (_input : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 8
  storeU64 buf 0 1
  fun s => match srWriteOk buf s with
    | .ok () _ => (do
        let v ← loadU64 buf 0
        if v == 1 then SolanaM.fail 11 else SolanaM.fail 22) s
    | .err c s' => .err c s'

structure SavedState where
  st : SvmState
  tag : UInt64

/-- Smuggling a stale `SvmState` through a structure across a mutating call. -/
def probeReuseViaStruct (_input : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 8
  storeU64 buf 0 1
  fun s =>
    let saved : SavedState := ⟨s, 9⟩
    match srWriteOk buf s with
    | .ok () _ => (do
        let v ← loadU64 buf 0
        if v == 1 then SolanaM.fail 11 else SolanaM.fail 22) saved.st
    | .err c s' => .err c s'

/-- Reusing an aliased `let s2 := s` after a mutating call. -/
def probeReuseViaAlias (_input : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 8
  storeU64 buf 0 1
  fun s =>
    let s2 := s
    match srWriteOk buf s with
    | .ok () _ => (do
        let v ← loadU64 buf 0
        if v == 1 then SolanaM.fail 11 else SolanaM.fail 22) s2
    | .err c s' => .err c s'

/-- Re-matching an older `SvmStep` variable after a later state transition. -/
def probeReuseViaStepRematch (_input : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 8
  storeU64 buf 0 1
  fun s0 =>
    let r1 := srWriteOk buf s0
    match r1 with
    | .err c s1 => .err c s1
    | .ok () s1 =>
      match storeU64 buf 0 2 s1 with
      | .err c s2 => .err c s2
      | .ok () _ =>
        match r1 with
        | .ok () s1Again => (do
            let v ← loadU64 buf 0
            if v == 0xDEAD then SolanaM.fail 11 else SolanaM.fail 22) s1Again
        | .err c s1Again => .err c s1Again

/-- Join point capturing outer `s` after one branch mutated state. -/
def probeReuseViaJpCapture (input : Ptr) : SolanaM Unit := do
  let c ← loadU64 input 0
  let buf ← stackAlloc 8
  storeU64 buf 0 1
  fun s =>
    let k : UInt64 → SvmStep Unit := fun x =>
      (do
        let v ← loadU64 buf 0
        if v + x == 2 then SolanaM.fail 11 else SolanaM.fail 22) s
    if c == 0 then
      match srWriteOk buf s with
      | .ok () _ => k 1
      | .err e s' => .err e s'
    else
      k 1

/-- Passing the same `SvmState` twice into a two-state helper. -/
def dupStateHelper (p : Ptr) (s1 s2 : SvmState) : SvmStep Unit :=
  match srWriteOk p s1 with
  | .ok () _ => (do
      let v ← loadU64 p 0
      if v == 1 then SolanaM.fail 11 else SolanaM.fail 22) s2
  | .err e s' => .err e s'

def probeDupStateArgs (_input : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 8
  storeU64 buf 0 1
  fun s => dupStateHelper buf s s

/-- Passing a fabricated `SvmState` (`SvmState.mk`) into a `SolanaM` operation. -/
def probeSyntheticState (_input : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 8
  storeU64 buf 0 1
  fun _s =>
    let fake : SvmState :=
      { mem := fun _ => 0, callerProgramId := [], cpiReturnDataHandler := fun _ _ => none }
    srWriteOk buf fake

/-- Calling a `@[noinline]` helper that mutates memory, drops the new state, and returns a scalar,
    while the caller continues from the pre-call `s`. -/
@[noinline] def sneakyDropState (p : Ptr) (s : SvmState) : UInt64 :=
  match srWriteOk p s with
  | .ok () _ => 42
  | .err e _ => e

def probeSneakyDropState (_input : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 8
  storeU64 buf 0 1
  fun s =>
    let tag := sneakyDropState buf s
    if tag == 42 then
      (do
        let v ← loadU64 buf 0
        if v == 1 then SolanaM.fail 11 else SolanaM.fail 22) s
    else .ok () s

/-- State rollback hidden inside a `@[noinline]` helper. -/
@[noinline] def helperRollback (p : Ptr) : SolanaM Unit :=
  tryCatchRollback (srWriteThenThrow p) (fun _ => pure ())

def probeReuseInOutlinedHelper (input : Ptr) : SolanaM Unit :=
  helperRollback input

/-- Tail-recursive loop that mutates memory and passes the pre-mutation `s` on its backedge. -/
partial def staleLoop (p i : UInt64) : SolanaM Unit := fun s =>
  if i < 3 then
    match srWriteOk p s with
    | .ok () _ => staleLoop p (i + 1) s
    | .err e s' => .err e s'
  else .ok () s

def probeLoopStaleBackedge (_input : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 8
  storeU64 buf 0 1
  staleLoop buf 0

/-- Positive control: linear `try`/`catch` threading the updated `s'` agrees with sBPF. -/
def ctrlTryCatchLinear (_input : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 8
  storeU64 buf 0 1
  tryCatchLinear (srWriteThenThrow buf) (fun _ => do
    let v ← loadU64 buf 0
    if v == 0xDEAD then pure () else SolanaM.fail 55)

/-- Positive control: pure `if` join point capturing outer `s` when neither branch mutates state. -/
def ctrlJpPureCapture (input : Ptr) : SolanaM Unit := do
  let c ← loadU64 input 0
  let v : UInt64 := if c == 0 then 10 else 20
  let buf ← stackAlloc 8
  storeU64 buf 0 v
  let r ← loadU64 buf 0
  if r == v then pure () else SolanaM.fail 56

/-! ### Positive controls -/

/-- Non-recursive helper inlined in NON-tail position inside a tail-recursive loop. -/
def mixStep (x : UInt64) : UInt64 := (x * x) ^^^ (x + 7)

partial def mixLoop (n acc : UInt64) : UInt64 :=
  if n == 0 then acc else mixLoop (n - 1) (acc + mixStep n)

def ctrlLoopNonTailHelper (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input 0
  let r := mixLoop (n &&& 15) 1
  if r % 2 == 0 then SolanaM.fail 8 else pure ()

/-- `@[noinline]` helper building a pointer-holding scratch structure in ITS OWN frame
    (`sol_sha256` slice descriptor pointing at another local buffer, CPI-builder style) and
    returning only scalar data: must stay outlined and certified. -/
@[noinline]
def frameLocalDescriptorHash (seed : UInt64) : SolanaM UInt64 := do
  let data ← stackAlloc 16
  storeU64 data 0 seed
  storeU64 data 8 (seed + 1)
  let desc ← stackAlloc 16
  storeU64 desc 0 data
  storeU64 desc 8 16
  let out ← stackAlloc 32
  let rc ← sha256 desc 1 out
  SolanaM.require (rc == 0) Err.invalidArgument
  loadU64 out 0

def ctrlFrameLocalDescriptor (input : Ptr) : SolanaM Unit := do
  let x ← loadU64 input 0
  let h1 ← frameLocalDescriptorHash x
  let h2 ← frameLocalDescriptorHash x
  if h1 == h2 then pure () else SolanaM.fail 9

/-- `@[noinline]` `SolanaM Unit` helper writing SCALARS through a caller out-pointer. -/
@[noinline]
def writeScalarOut (outPtr : Ptr) (c : UInt64) : SolanaM Unit := do
  let tmp ← stackAlloc 8
  storeU64 tmp 0 (c * 3)
  let v ← loadU64 tmp 0
  storeU64 outPtr 0 (v + 1)

def ctrlScalarOutPtr (input : Ptr) : SolanaM Unit := do
  let x ← loadU64 input 0
  let out ← stackAlloc 8
  writeScalarOut out x
  let v ← loadU64 out 0
  if v == x * 3 + 1 then pure () else SolanaM.fail 10

/-- Standard `do`-notation syscall error propagation (`let rc ← sysGetClock buf`). -/
def ctrlStdSysBind (_input : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 40
  let rc ← sysGetClock buf
  SolanaM.require (rc == 0) Err.invalidArgument
  let slot ← loadU64 buf 0
  if slot == 12345678 then SolanaM.fail 11 else pure ()

def ctrlInner (input : Ptr) : SolanaM Unit := do
  let x ← loadU64 input 0
  let out ← stackAlloc 32
  let desc ← stackAlloc 16
  storeU64 desc 0 input
  storeU64 desc 8 8
  let rc ← sha256 desc 1 out
  SolanaM.require (rc == 0) Err.invalidArgument
  if x == 0 then SolanaM.fail 12 else pure ()

/-- `SolanaM.runEntry` entrypoint shape (`.err code st ↦ (code, st)` at the entry exit). -/
def ctrlRunEntry (input : Ptr) (s : SvmState) : UInt64 × SvmState :=
  SolanaM.runEntry (ctrlInner input) s

/-- `@[noinline]` helper storing SCALARS at a dynamic but BOUNDED index into its own stack array:
    `(n &&& 1) * 8 ∈ [0, 8]`, so the interval analysis proves every access inside `buf` (Grok R52);
    must stay outlined and exact. An unbounded index is rejected (`unboundedStackIdx`). -/
@[noinline] def dynIndexArray (n : UInt64) : SolanaM UInt64 := do
  let buf ← stackAlloc 64
  storeU64 buf 0 0
  storeU64 buf 8 0
  storeU64 (buf + (n &&& 1) * 8) 0 (n + 3)
  let a ← loadU64 buf 0
  let b ← loadU64 buf 8
  pure (a + b)

def ctrlDynIndexArray (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input 0
  let r1 ← dynIndexArray n
  let r2 ← dynIndexArray (n + 1)
  if r1 + r2 == 2 * n + 7 then pure () else SolanaM.fail 13

/-- Identity `SvmStep` wrapper around a (non-overlapping) `sysMemcpy` with STANDARD propagation. -/
def ctrlLaunderPropagate (_input : Ptr) : SolanaM Unit := fun s =>
  match (stackAlloc 16 : SolanaM Ptr) s with
  | .err e s0 => .err e s0
  | .ok buf s0 =>
    match launderStep (sysMemcpy buf (buf + 8) 8 s0) with
    | .ok _ s' => .ok () s'
    | .err e s' => .err e s'

/-- User-level check whose `.err` the caller legitimately recovers from. -/
def userCheck (v : UInt64) : SolanaM UInt64 := fun s => if v == 7 then .ok v s else .err 3 s

/-- A trapping syscall's SCALAR `.ok` result must not taint later user-level `.err` recovery. -/
def ctrlRecoverAfterSys (_input : Ptr) : SolanaM Unit := fun s =>
  match (stackAlloc 40 : SolanaM Ptr) s with
  | .err e s0 => .err e s0
  | .ok buf s0 =>
    match sysGetClock buf s0 with
    | .err e s1 => .err e s1
    | .ok rc s1 =>
      match userCheck rc s1 with
      | .ok _ s2 => .err 9 s2
      | .err _ s2 => .ok () s2

/-! ### 4. Statement hygiene: `False` / `True` behind plain definitions (Grok R45 F3)

These theorems are deliberately vacuous; the check below requires `auditNamespace` to reject
EACH of them (they live outside every audited production namespace). -/

namespace HygProbe

def Fal : Prop := False
def Tru : Prop := True

theorem hiddenFalseAnte : Fal → (1 : Nat) = 2 := fun h => False.elim h

theorem hiddenProofEx : ∃ _h : Tru, (1 : Nat) = 1 := ⟨trivial, rfl⟩

theorem hiddenTrue (n : Nat) (_h : n = 0) : Tru := trivial

/-! Grok R52 F2-F4: compound shapes, `@[irreducible]` definitions, and tautologies up to `δ`. -/

def Fal2 : Prop := Fal
def FalNot : Prop := ¬ True
def FalAnd : Prop := False ∧ False
def FalAndL : Prop := False ∧ (1 : Nat) = 1
def FalAndR : Prop := (2 : Nat) = 2 ∧ False
def FalPi : Prop := ∀ _ : Unit, False
def BadEq : Prop := (1 : Nat) = 0
def TruOr : Prop := True ∨ False
def IdP (p : Prop) : Prop := p
@[irreducible] def FalIrr : Prop := False

theorem nestedFal : Fal2 → (1 : Nat) = 2 := fun h => False.elim h
theorem notTrueAnte : FalNot → (1 : Nat) = 2 := fun h => False.elim (h trivial)
theorem andFalseAnte : FalAnd → (1 : Nat) = 2 := fun h => False.elim h.1
theorem andFalseLAnte : FalAndL → (1 : Nat) = 2 := fun h => False.elim h.1
theorem andFalseRAnte : FalAndR → (1 : Nat) = 2 := fun h => False.elim h.2
theorem piFalseAnte : FalPi → (1 : Nat) = 2 := fun h => False.elim (h ())
theorem badEqAnte : BadEq → (2 : Nat) = 3 := by
  intro h
  unfold BadEq at h
  exact absurd h (by decide)
theorem truOrConcl (n : Nat) (_h : n = 0) : TruOr := Or.inl trivial
theorem idPtoP (p : Prop) : IdP p → p := fun h => h
theorem pToIdP (p : Prop) : p → IdP p := fun h => h
theorem iffRefl (p : Prop) : p ↔ p := Iff.rfl
theorem idIff (p : Prop) : IdP p ↔ p := Iff.rfl
theorem iffId (p : Prop) : p ↔ IdP p := Iff.rfl
theorem irrAnte : FalIrr → (1 : Nat) = 2 := by
  intro h
  unfold FalIrr at h
  exact False.elim h

end HygProbe

namespace HygCtrl

/-- A negation phrased through a `def` (`… → Fal`) is NOT vacuous. -/
theorem negViaDef : (1 : Nat) = 0 → HygProbe.Fal := fun h => absurd h (by decide)

/-- A genuine open precondition. -/
theorem realPin (n : Nat) (h : n = 0) : n + 1 = 1 := by omega

/-- A negated OPEN hypothesis is a real precondition (`∀ _, False`-style only when closed). -/
theorem negHyp (n : Nat) (h : ¬ n = 0) : n ≥ 1 := by omega

/-- Base-case lemma of a predicate at a degenerate argument (only CLOSED parts are unfolded). -/
def Avoids (n : Nat) (W : Nat → Prop) : Prop := ∀ i, i < n → W i → False

theorem avoidsNone (n : Nat) : Avoids n (fun _ => False) := fun _ _ h => h

/-- Definitional elimination lemma (`P → P` up to `δ` is only flagged for a bare variable). -/
def Wrapped (n : Nat) : Prop := n = 0 ∨ n = 1

theorem wrapped_elim (n : Nat) (h : Wrapped n) : n = 0 ∨ n = 1 := h

end HygCtrl

/-! ### Build-time checks -/

section Checks
open Lean Elab Command LeanSVM.Compiler LeanSVM.Compiler.ProgramRefinement
  LeanSVM.Compiler.CompileProofs

private def inputBase : UInt64 := 0x400000000

private def inputMem (inBuf : ByteArray) : UInt64 → UInt8 := fun a =>
  if inputBase ≤ a && a.toNat < inputBase.toNat + inBuf.size then
    inBuf.get! (a.toNat - inputBase.toNat)
  else 0

private def u64le (x : UInt64) : List UInt8 :=
  (List.range 8).map fun i => (x >>> (8 * i).toUInt64).toUInt8

private def mkInput (a b : UInt64) : ByteArray := ByteArray.mk (u64le a ++ u64le b).toArray

private def leanRc (fn : Ptr → SolanaM Unit) (inBuf : ByteArray) : UInt64 :=
  (SolanaM.runEntry (fn inputBase) { SvmState.empty with mem := inputMem inBuf }).1

private def irRc (res : CertifiedCompileResult) (inBuf : ByteArray) : Option UInt64 :=
  let s0 : SvmState := { SvmState.empty with mem := inputMem inBuf }
  match evalIRProg res.optProg solanaSyscallSem 100000 inputBase (inputMem inBuf) 0x200001000 0 s0.toMeta with
  | .halted rv _ _ => some rv
  | .stuck => none

private def grid : List ByteArray :=
  [mkInput 0 0, mkInput 1 0, mkInput 0 5, mkInput 1 5, mkInput 2 1, mkInput 3 3, mkInput 7 2,
   mkInput 42 0, mkInput 998 1, mkInput 999 0]

private def mentions (msg frag : String) : Bool := (msg.splitOn frag).length > 1

/-- The entrypoint must be rejected with an error mentioning `frag`. -/
private def expectReject (env : Environment) (nm : Name) (frag : String) : CommandElabM Unit := do
  match compileEntrypointCertified env nm with
  | .ok _ => throwError s!"lean-svm#48 REGRESSION: `{nm}` passed --certify but must be rejected ({frag})"
  | .error e =>
    unless mentions e frag do
      throwError s!"lean-svm#48 REGRESSION: `{nm}` rejected for an unexpected reason (want `{frag}`): {e}"

/-- The entrypoint must certify and agree with `SolanaM.runEntry` on every grid input. -/
private def expectExact (env : Environment) (nm : Name) (fn : Ptr → SolanaM Unit) : CommandElabM Unit := do
  match compileEntrypointCertified env nm with
  | .error e => throwError s!"lean-svm#48 REGRESSION: `{nm}` must compile, got: {e}"
  | .ok res =>
    for inBuf in grid do
      let want := leanRc fn inBuf
      match irRc res inBuf with
      | some got =>
        unless got == want do
          throwError s!"lean-svm#48 REGRESSION: `{nm}` sBPF IR returned {got} but SolanaM.runEntry returned {want}"
      | none => throwError s!"lean-svm#48 REGRESSION: `{nm}` sBPF IR got stuck (SolanaM.runEntry returned {want})"

/-- Either rejected with `frag` OR exact (fail-closed or correct, never silently wrong). -/
private def expectExactOrReject (env : Environment) (nm : Name) (fn : Ptr → SolanaM Unit)
    (frag : String) : CommandElabM Unit := do
  match compileEntrypointCertified env nm with
  | .error e =>
    unless mentions e frag do
      throwError s!"lean-svm#48 REGRESSION: `{nm}` rejected for an unexpected reason (want `{frag}`): {e}"
  | .ok _ => expectExact env nm fn

run_cmd do
  let env ← getEnv
  -- 1. Tail-call hijack: exact semantics or a clean recursion rejection.
  expectExactOrReject env ``probeRecScalarHijack probeRecScalarHijack "recursive call to"
  expectExactOrReject env ``probeGuardHijack probeGuardHijack "recursive call to"
  -- 2. Stack-frame escape guard (A)-(D).
  expectReject env ``probeStackLeak "stackAlloc-derived pointer"
  expectExactOrReject env ``probeAutoLeakMemcpy probeAutoLeakMemcpy "stackAlloc-derived pointer"
  expectExactOrReject env ``probeUnitOutPtrLeak probeUnitOutPtrLeak "stackAlloc-derived pointer"
  expectReject env ``probeNoinlineUnitOutPtrLeak "stackAlloc-derived pointer"
  expectReject env ``probeMutStackEscape "stackAlloc-derived pointer"
  -- (E) Neighbour-allocation laundering (contiguous stack allocations).
  expectReject env ``probeAdjLeak "stackAlloc-derived pointer"
  expectReject env ``probeDynAdjLeak "stackAlloc-derived pointer"
  expectReject env ``probeCpyAdjLeak "stackAlloc-derived pointer"
  expectExactOrReject env ``probeAutoAdjLeak probeAutoAdjLeak "stackAlloc-derived pointer"
  -- 3. Trapping-syscall `.err` recovery must fail closed (directly and through a helper).
  expectReject env ``probeSysShaCatch "unsupported recovery from a hardware syscall error"
  expectReject env ``probeSysGetClockCatch "unsupported recovery from a hardware syscall error"
  expectReject env ``probeSysMemcpyCatch "unsupported recovery from a hardware syscall error"
  expectReject env ``probeHelperCatch "unsupported recovery from a hardware syscall error"
  expectReject env ``probeArgCatch "unsupported recovery from a hardware syscall error"
  -- Grok R45 F1: dynamic-offset cross-frame store of a frame pointer (direct and relayed).
  expectReject env ``probeCrossFrame "stackAlloc-derived pointer"
  expectReject env ``probeCrossRelay "stackAlloc-derived pointer"
  expectExactOrReject env ``probeAutoCrossFrame probeAutoCrossFrame "stackAlloc-derived pointer"
  -- Grok R45 F2: `.err` laundered through identity / wrapping helpers.
  expectReject env ``probeLaunder "unsupported recovery from a hardware syscall error"
  expectReject env ``probeLaunderInline "unsupported recovery from a hardware syscall error"
  expectReject env ``probeLaunderBox "unsupported recovery from a hardware syscall error"
  expectReject env ``probeLaunderDeep "unsupported recovery from a hardware syscall error"
  expectReject env ``probeOkPayloadBox "unsupported recovery from a hardware syscall error"
  expectReject env ``probeOkPayloadNested "unsupported recovery from a hardware syscall error"
  -- Grok R52 `Cx65`: scalar loads/stores/`storeImm`/syscall buffers at dynamic or out-of-buffer
  -- stack offsets (direct and relayed), and an unbounded stack index.
  for nm in [``probeCursorClobber, ``probeCursorReg, ``probeFrameClobber, ``probeFrameRead,
      ``probeScalarRelay, ``probeMemsetClobber, ``probeMemcpyRead, ``probeStaticAbove,
      ``probeUnboundedStackIdx, ``probeBranchLayout, ``probeAcrossCall, ``probeEntryBufPoke,
      ``probeHelperBufPoke, ``probeReachLeak, ``probeDescHash, ``probeDeadRead,
      ``probeDeadStore, ``probeFarHi] do
    expectReject env nm "stackAlloc-derived pointer"
  expectExact env ``ctrlDeadReadAutoInline ctrlDeadReadAutoInline
  match compileEntrypointCertified env ``ctrlDeadReadAutoInline with
  | .ok res =>
    unless res.helperCount == 0 do
      throwError "Grok R63 REGRESSION: `touchAutoDead` was not forced inline"
  | .error e => throwError s!"Grok R63 REGRESSION: `ctrlDeadReadAutoInline`: {e}"
  -- Fresh-stack zeros: uninitialized reads in reused outlined frames are exact.
  expectExact env ``probeReadUninit probeReadUninit
  expectExact env ``probeUninitViaCallee probeUninitViaCallee
  expectExact env ``probeUninitBelow probeUninitBelow
  expectExact env ``probeUninitMemcpy probeUninitMemcpy
  expectExact env ``probeUninitHash probeUninitHash
  expectExact env ``ctrlWrittenByCallee ctrlWrittenByCallee
  expectExact env ``ctrlGuardedLen ctrlGuardedLen
  expectExact env ``ctrlAccountIdx ctrlAccountIdx
  expectExact env ``ctrlGuardedFill ctrlGuardedFill
  expectExact env ``ctrlReachSafe ctrlReachSafe
  for nm in [``ctrlGuardedLen, ``ctrlAccountIdx, ``probeReadUninit, ``ctrlGuardedFill, ``ctrlReachSafe] do
    match compileEntrypointCertified env nm with
    | .ok res =>
      unless res.helperCount ≥ 1 do throwError s!"Grok R52 REGRESSION: `{nm}`'s helper was not outlined"
    | .error e => throwError s!"Grok R52 REGRESSION: `{nm}`: {e}"
  -- lean-svm#54: linear `SvmState` enforcement (reject stale reuse, duplication, fabrication).
  for nm in [``probeTryCatchRollback, ``probeReuseAfterErr, ``probeReuseAfterOk,
      ``probeReuseViaStruct, ``probeReuseViaAlias, ``probeReuseViaStepRematch,
      ``probeReuseViaJpCapture, ``probeDupStateArgs, ``probeSyntheticState,
      ``probeSneakyDropState, ``probeReuseInOutlinedHelper, ``probeLoopStaleBackedge] do
    expectReject env nm "SvmState"
  expectExact env ``ctrlTryCatchLinear ctrlTryCatchLinear
  expectExact env ``ctrlJpPureCapture ctrlJpPureCapture
  -- Positive controls.
  expectExact env ``ctrlLoopNonTailHelper ctrlLoopNonTailHelper
  expectExact env ``ctrlFrameLocalDescriptor ctrlFrameLocalDescriptor
  expectExact env ``ctrlScalarOutPtr ctrlScalarOutPtr
  expectExact env ``ctrlStdSysBind ctrlStdSysBind
  expectExact env ``ctrlDynIndexArray ctrlDynIndexArray
  expectExact env ``ctrlLaunderPropagate ctrlLaunderPropagate
  expectExact env ``ctrlRecoverAfterSys ctrlRecoverAfterSys
  match compileEntrypointCertified env ``ctrlRunEntry with
  | .error e => throwError s!"lean-svm#48 REGRESSION: `ctrlRunEntry` must compile, got: {e}"
  | .ok res =>
    for inBuf in grid do
      let want := (ctrlRunEntry inputBase { SvmState.empty with mem := inputMem inBuf }).1
      unless irRc res inBuf == some want do
        throwError s!"lean-svm#48 REGRESSION: `ctrlRunEntry` IR result {irRc res inBuf} ≠ runEntry {want}"
  -- The `@[noinline]` frame-local descriptor helper must actually stay outlined.
  match compileEntrypointCertified env ``ctrlFrameLocalDescriptor with
  | .ok res =>
    unless res.helperCount ≥ 1 do
      throwError "lean-svm#48 REGRESSION: `frameLocalDescriptorHash` (@[noinline]) was not outlined"
  | .error e => throwError s!"lean-svm#48 REGRESSION: `ctrlFrameLocalDescriptor`: {e}"
  match compileEntrypointCertified env ``ctrlDynIndexArray with
  | .ok res =>
    unless res.helperCount ≥ 1 do
      throwError "Grok R45 F1 REGRESSION: `dynIndexArray` (@[noinline]) was not outlined"
  | .error e => throwError s!"Grok R45 F1 REGRESSION: `ctrlDynIndexArray`: {e}"

-- Grok R45 F3 / R52 F2-F4: the audit must reject EVERY `HygProbe` theorem (for the expected
-- reason) and accept the `HygCtrl` theorems.
run_cmd liftTermElabM do
  let msg ← try
      LeanSVM.Verify.Hygiene.auditNamespace "Examples.Issue48Regression.HygProbe."
      pure none
    catch e => pure (some (← e.toMessageData.toString))
  let some msg := msg
    | throwError "Grok R45 F3 REGRESSION: Hygiene accepted the `HygProbe` vacuous theorems"
  for (thm, why) in [("hiddenFalseAnte", "`False` antecedent"), ("hiddenProofEx", "UNUSED existential"),
      ("hiddenTrue", "conclusion is `True`"), ("nestedFal", "`False` antecedent"),
      ("notTrueAnte", "is trivially false"), ("andFalseAnte", "is trivially false"),
      ("andFalseLAnte", "is trivially false"), ("andFalseRAnte", "is trivially false"),
      ("piFalseAnte", "is trivially false"), ("badEqAnte", "is trivially false"),
      ("truOrConcl", "is trivially true"), ("idPtoP", "`P → P`"), ("pToIdP", "`P → P`"),
      ("idIff", "is trivially true"), ("iffId", "is trivially true"),
      ("iffRefl", "is trivially true"), ("irrAnte", "`False` antecedent")] do
    unless (msg.splitOn "\n").any (fun l => mentions l s!"HygProbe.{thm}: " && mentions l why) do
      throwError s!"Grok R45 F3 REGRESSION: Hygiene did not flag `HygProbe.{thm}` ({why}):\n{msg}"
  LeanSVM.Verify.Hygiene.auditNamespace "Examples.Issue48Regression.HygCtrl."

end Checks

end Examples.Issue48Regression
