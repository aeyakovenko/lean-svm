/-
  SPIKE, not for main (lean-svm#173): what `SyscallWitness.cpiHost` needs for `sol_invoke_signed_c`,
  and, from `SourceCallsClear` on, the trial of getting it from the source run for the SDK transfer.
  Statements only; every proof is `sorry`.
-/
import LeanSVM.Compiler.RuntimeHostSafety
import LeanSVM.Compiler.RefusalSemantics
import LeanSVM.Compiler.LowerReachEndToEnd

set_option autoImplicit false

namespace LeanSVM.Compiler.CpiHostSpike

open LeanSVM LeanSVM.Compiler LeanSVM.Compiler.RuntimeHostSafety LeanSVM.Compiler.LowerSyscallFraming
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.ProgramRefinement
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.LowerSemantics LeanSVM.SBPF
open LeanSVM.Compiler.CertifiedAdmissibility LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerReachEndToEnd LeanSVM.Compiler.LowerReachSafety LeanSVM.Compiler.LowerProgramReplay

/-- What the compiled program may hold differently from the source: the frames below `floor` and the count. -/
def Private (floor : Nat) (a : UInt64) : Prop :=
  (0x200000000 ≤ a.toNat ∧ a.toNat < floor) ∨ (stackCell.toNat ≤ a.toNat ∧ a.toNat < stackCell.toNat + 8)

/-- `n` bytes from `p` are not private. -/
def Clear (floor : Nat) (p : UInt64) (n : Nat) : Prop := ∀ k < n, ¬ Private floor (p + UInt64.ofNat k)

/-- The most a window or a record of the call can reach from a data pointer. -/
def dataReach : Nat := MAX_ACCOUNT_DATA_LEN.toNat + MAX_PERMITTED_DATA_INCREASE.toNat

/-- One account info: the 56 bytes of the descriptor and what its four pointers lead to. -/
structure InfoClear (floor : Nat) (i : CpiAccountInfo) : Prop where
  record : Clear floor i.infoPtr 56
  key : Clear floor i.keyPtr 32
  owner : Clear floor i.ownerPtr 32
  lamports : Clear floor i.lamportsPtr 16
  dataLen : i.dataLen.toNat ≤ dataReach
  data : Clear floor i.dataPtr dataReach

def SeedSlicesClear (floor : Nat) (m : Memory) (arr : UInt64) : Nat → Prop
  | 0 => True
  | k + 1 => Clear floor arr 16 ∧ Clear floor (memReadU64 m arr) (memReadU64 m (arr + 8)).toNat ∧
      SeedSlicesClear floor m (arr + 16) k

/-- The signer groups: each a pointer and a count of seed slices. -/
def SeedsClear (floor : Nat) (m : Memory) (signers : UInt64) : Nat → Prop
  | 0 => True
  | k + 1 => Clear floor signers 16 ∧
      SeedSlicesClear floor m (memReadU64 m signers) (memReadU64 m (signers + 8)).toNat ∧
      SeedsClear floor m (signers + 16) k

/-- Everything the call reads through a pointer. `a` are the five arguments. -/
structure CallClear (floor : Nat) (m : Memory) (inv : CpiInvocation) (a : Args) : Prop where
  header : Clear floor a.1 40
  infoArray : Clear floor a.2.1 (56 * a.2.2.1.toNat)
  program : Clear floor inv.progKeyPtr 32
  data : Clear floor inv.dataPtr inv.dataLen.toNat
  metas : Clear floor inv.metasPtr (16 * inv.metasLen.toNat)
  metaKeys : ∀ x ∈ decodeCpiMetas m inv.metasPtr inv.metasLen.toNat, Clear floor x.pubkeyPtr 32
  infos : ∀ i ∈ inv.infos, InfoClear floor i
  slots : ∀ s ∈ inv.callerSlots, InfoClear floor s.info
  seeds : SeedsClear floor m a.2.2.2.1 a.2.2.2.2.toNat
  /-- The runtime's own walk of the input reads nothing private. It follows lengths stored in the input. -/
  walk : ∀ m' : Memory, (∀ x, ¬ Private floor x → m' x = m x) →
    decodeCpiCallerSlots m' inv.callerSlotOrigDataLens = decodeCpiCallerSlots m inv.callerSlotOrigDataLens

/-- `cpiHost` from `CallClear` on the source's memory alone. -/
theorem hostMemoryContract_of_clear {floor : Nat} {priv D : Ptr → Prop} {env : SvmMeta} {a : Args} {m₁ m₂ : Memory}
    (hFloor : floor ≤ 0x300000000)
    (hPriv : ∀ x, priv x → Private floor x) (hDirty : ∀ x, D x → priv x) (hAgree : MemAgreeOutside D m₁ m₂)
    (hHost : HostRespectsPrivate priv env.cpiHandler env.cpiReturnDataHandler)
    (hBase : env.cpiBaselineMem = none)
    (hClear : CallClear floor m₁ (invocation m₁ env a) a) :
    HostMemoryContract priv env a m₁ m₂ := by
  sorry

/-- A pinned info needs no tracking beyond its length: the runtime's own check gives the pointers. -/
theorem infoClear_of_pinned {floor : Nat} {i : CpiAccountInfo} (hFloor : floor ≤ 0x300000000)
    (hPinned : cpiAccountInfoPinned i = true) (hRecord : Clear floor i.infoPtr 56)
    (hLen : i.dataLen.toNat ≤ dataReach) : InfoClear floor i := by
  sorry

/-- The rule's state for one buffer: at offset `off` lies a pointer with `room` clear bytes after it. -/
def WordsClear (floor : Nat) (m : Memory) (base : UInt64) (words : List (Nat × Nat)) : Prop :=
  ∀ w ∈ words, Clear floor (base + UInt64.ofNat w.1) 8 ∧
    Clear floor (memReadU64 m (base + UInt64.ofNat w.1)) w.2

/-- Writes outside the listed words keep the table. A helper needs only its write footprint. -/
theorem wordsClear_frame {floor : Nat} {m m' : Memory} {base : UInt64} {words : List (Nat × Nat)}
    (hKeep : ∀ w ∈ words, ∀ k < 8, m' (base + UInt64.ofNat w.1 + UInt64.ofNat k)
      = m (base + UInt64.ofNat w.1 + UInt64.ofNat k))
    (h : WordsClear floor m base words) : WordsClear floor m' base words := by
  sorry

/-! ### The source run: what the certificate must show about the program -/

/-- Every call to another program reached from `s` reads only clear bytes. -/
def ClearFrom (floor : Nat) (m : MonoProgram) (ro : MonoRodata) (s : MonoState) : Prop :=
  ∀ st, MonoStepStar m ro s st →
    ∀ dst args body env k mc xs a,
      st = .running (.letBind dst (.externCall "sol_invoke_signed_c" args) body) env k mc →
      evalAtoms env args = some xs → sysArgs xs = some a →
      CallClear floor mc.mem (invocation mc.mem mc.host a) a

/-- What the certificate must show about the program. It mentions no private region, no IR and no machine,
    so nothing about the lowering is needed to prove it. -/
def SourceCallsClear (floor : Nat) (m : MonoProgram) (ro : MonoRodata) (x : Input) : Prop :=
  ClearFrom floor m ro (MonoState.init m x)

/-- How the generator composes it, one node at a time, as it composes the read-back. Any node but a call: -/
theorem clearFrom_step {floor : Nat} {m : MonoProgram} {ro : MonoRodata} {s s' : MonoState}
    (hStep : MonoStep m ro s s')
    (hNotCall : ∀ dst args body env k mc,
      s ≠ .running (.letBind dst (.externCall "sol_invoke_signed_c" args) body) env k mc)
    (h : ClearFrom floor m ro s') : ClearFrom floor m ro s := by
  sorry

/-- The call node. Its first premise is what the caller has to give: nothing proves it for a seed pointer
    that is an arbitrary number. -/
theorem clearFrom_call {floor : Nat} {m : MonoProgram} {ro : MonoRodata} {dst args body env k mc xs a}
    (hArgs : evalAtoms env args = some xs) (hSys : sysArgs xs = some a)
    (hCall : CallClear floor mc.mem (invocation mc.mem mc.host a) a)
    (h : ∀ s', MonoStep m ro (.running (.letBind dst (.externCall "sol_invoke_signed_c" args) body) env k mc) s' →
      ClearFrom floor m ro s') :
    ClearFrom floor m ro (.running (.letBind dst (.externCall "sol_invoke_signed_c" args) body) env k mc) := by
  sorry

/-- `CallClear` survives a change of the private bytes: the IR's memory differs there from the source's. -/
theorem callClear_stable {floor : Nat} {m m' : Memory} {env : SvmMeta} {a : Args}
    (hKeep : ∀ x, ¬ Private floor x → m' x = m x) (h : CallClear floor m (invocation m env a) a) :
    invocation m' env a = invocation m env a ∧ CallClear floor m' (invocation m env a) a := by
  sorry

/-! ### The SDK transfer: proved once, for any caller -/

/-- An account record in the input, with a length no window can carry past the address space. -/
structure AccountOk (m : Memory) (v : Ptr) : Prop where
  inInput : ACC_MEM_LO.toNat ≤ v.toNat
  noWrap : v.toNat + 88 + dataReach ≤ 2 ^ 64
  dataLen : (memReadU64 m (v + ABI.accDataLenOffset)).toNat ≤ dataReach

/-- What the caller of the transfer must give. `sp` is the source's stack pointer at the call; the helper
    takes the 344 bytes below it. -/
structure CallerOk (floor : Nat) (m : Memory) (sp : UInt64) (prog src mint dst auth : Ptr) (signers : Ptr) :
    Prop where
  room : floor + 344 ≤ sp.toNat
  stack : sp.toNat ≤ 0x300000000
  prog : AccountOk m prog
  src : AccountOk m src
  mint : AccountOk m mint
  dst : AccountOk m dst
  auth : AccountOk m auth
  /-- No signer, or one seed table that is clear and stays clear whatever the helper writes into its own
      344 bytes. A seed pointer that is an arbitrary number cannot meet this. -/
  signers : signers = 0 ∨
    ∀ m' : Memory, (∀ x, ¬ (sp.toNat - 344 ≤ x.toNat ∧ x.toNat < sp.toNat) → m' x = m x) →
      SeedsClear floor m' signers 1

/-- One account info as the SDK's `writeAccountInfo` leaves it. -/
structure InfoWritten (m m' : Memory) (at_ v : Ptr) : Prop where
  key : memReadU64 m' at_ = v + ABI.accKeyOffset
  lamports : memReadU64 m' (at_ + 8) = v + ABI.accLamportsOffset
  dataLen : memReadU64 m' (at_ + 16) = memReadU64 m (v + ABI.accDataLenOffset)
  data : memReadU64 m' (at_ + 24) = v + ABI.accDataOffset
  owner : memReadU64 m' (at_ + 32) = v + ABI.accOwnerOffset

/-- The 344 bytes of the transfer at the moment of the call. -/
structure TransferWritten (m m' : Memory) (buf prog src mint dst auth : Ptr) : Prop where
  progKey : memReadU64 m' buf = prog + ABI.accKeyOffset
  metas : memReadU64 m' (buf + 8) = buf + 40
  metaCount : memReadU64 m' (buf + 16) = 4
  dataPtr : memReadU64 m' (buf + 24) = buf + 328
  dataLen : memReadU64 m' (buf + 32) = 10
  meta0 : memReadU64 m' (buf + 40) = src + ABI.accKeyOffset
  meta1 : memReadU64 m' (buf + 56) = mint + ABI.accKeyOffset
  meta2 : memReadU64 m' (buf + 72) = dst + ABI.accKeyOffset
  meta3 : memReadU64 m' (buf + 88) = auth + ABI.accKeyOffset
  info0 : InfoWritten m m' (buf + 104) src
  info1 : InfoWritten m m' (buf + 160) mint
  info2 : InfoWritten m m' (buf + 216) dst
  info3 : InfoWritten m m' (buf + 272) auth

/-- The input's account headers still say what a walk of the input may follow. This is not a fact about one
    call: it holds only if no store of the whole run has hit the count, a duplicate marker or a length. -/
structure HeadersOk (floor : Nat) (m : Memory) (env : SvmMeta) : Prop where
  slots : ∀ s ∈ decodeCpiCallerSlots m env.callerSlotOrigDataLens, InfoClear floor s.info
  walk : ∀ m' : Memory, (∀ x, ¬ Private floor x → m' x = m x) →
    decodeCpiCallerSlots m' env.callerSlotOrigDataLens = decodeCpiCallerSlots m env.callerSlotOrigDataLens

/-- The one SDK lemma: a caller that gives `CallerOk` gets `CallClear` at the call inside the transfer. -/
theorem transfer_callClear {floor : Nat} {m m' : Memory} {env : SvmMeta} {sp : UInt64}
    {prog src mint dst auth signers : Ptr} (hFloor : stackCell.toNat + 8 ≤ floor)
    (h : CallerOk floor m sp prog src mint dst auth signers)
    (hWritten : TransferWritten m m' (sp - 344) prog src mint dst auth)
    (hOutside : ∀ x, ¬ ((sp - 344).toNat ≤ x.toNat ∧ x.toNat < sp.toNat) → m' x = m x)
    (hHeaders : HeadersOk floor m' env) :
    let a : Args := (sp - 344, sp - 344 + 104, 4, signers, if signers == 0 then 0 else 1)
    CallClear floor m' (invocation m' env a) a := by
  sorry

/-- The test: a number that points into the private stack is not a clear seed. -/
theorem stack_number_not_clear {floor : Nat} (h : 0x200000000 < floor) : ¬ Clear floor 0x200000000 32 := by
  sorry

/-! ### Transport to the optimized IR

`RuntimeAdmissibility.host` asks at every `ReachD` syscall state of the optimized IR. The lowering and
optimizer theorems speak of endings only. One way across: a syscall semantics that refuses a call which is
not clear. The optimizer theorem holds for any semantics, and a halting run under this one has passed every
check. -/

abbrev Guard := String → Args → Memory → SvmMeta → Prop

def clearGuard (floor : Nat) : Guard := fun sym a m env =>
  sym = "sol_invoke_signed_c" → CallClear floor m (invocation m env a) a

open Classical in
noncomputable def guarded (G : Guard) : IRSyscallSem SvmMeta where
  call sym a m env := if G sym a m env then solanaSyscallSem.call sym a m env else none

theorem guarded_memset (floor : Nat) : OptimizeProofs.MemsetSyscallSpec (guarded (clearGuard floor)) := by
  sorry

/-- A halting guarded run passed the guard at every syscall the program can reach. -/
theorem guard_of_guarded_halts {G : Guard} {p : Program} {ec : FuncCert} {hs : List FuncCert} {x : Input}
    {fuel : Nat} {rv : UInt64} {mem : Memory} {host : SvmMeta}
    (hRun : runIRProg p (guarded G) fuel x.ptr x.initMem x.initStackSp x.rodataBase x.hostState
      = .halted rv mem host) :
    ∀ f fc d saved dst sym args ss D ir env,
      ReachD p ec hs x f fc d saved D (.stmts (.syscall dst sym args :: ss)) ir env →
      G sym (evalCallArgs ir args) ir.mem env := by
  sorry

/-- What is missing, and is the hard part: the lowered program's run under the guarded semantics. The
    lowering proof builds its IR steps with `solanaSyscallSem` written into `IRStep.syscall`, so this needs
    that step relation and the node simulation to take the semantics, with the guard at each call node.
    Stated for a program with no private bytes of the lowering's own (`checkNoPrivate`), which the
    read-back path requires today. -/
theorem lowered_guarded_halts {floor : Nat} (r : LowerProgramReplay .cursorScratch) {x : Input}
    (hNoPriv : checkNoPrivate r.ctx = true)
    (hObs : CursorObligationsCert r.regFacts.cert (lowerPrivate r.ctx) r.ctx x)
    (hClear : SourceCallsClear floor r.monoProg r.rodata x) {y : Output} (hRun : MonoHalts r.monoProg r.rodata x y) :
    ∃ fuel rv mem host, runIRProg r.target (guarded (clearGuard floor)) fuel x.ptr x.initMem x.initStackSp
      x.rodataBase x.hostState = .halted rv mem host := by
  sorry

end LeanSVM.Compiler.CpiHostSpike
