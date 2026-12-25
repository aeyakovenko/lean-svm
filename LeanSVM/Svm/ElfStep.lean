import LeanSVM.Svm.Chain
import LeanSVM.Compiler.RuntimeCpiPrivacy
import LeanSVM.Verify.CalleeDeployed
import LeanSVM.Verify.PromiseHistory

/-!
# What it means that a deployed ELF does what its Lean program does (`lean-svm#173`)

Statements only. `ElfStep` is one step of the chain in which the program's part is run by the raw machine on the ELF's
text; it mentions no Lean program. `ElfMatches` ties the two for one instruction, and the `…Statement` definitions
are the general theorems that carry every promise over `EntryStep`, `Reached`, `Attempt` and `CalleeRan` to the ELF.
-/

set_option autoImplicit false

namespace LeanSVM.Svm

open LeanSVM LeanSVM.SBPF.AssembleSound LeanSVM.Compiler LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.ExecutionContract LeanSVM.Verify
open LeanSVM.Compiler.RuntimeCpiPrivacy (HostRespectsPrivate)

/-! ## The ELF side -/

/-- The state the model starts an instruction in: the start of `EntryStep`, `Attempt.start` and `CalleeRan`. -/
def instrStart (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (data : ByteArray) (progId : Pubkey)
    (cpi : VerifyCpiHandler) (linked : List (List UInt8))
    (returns : (UInt64 → UInt8) → CpiInvocation → Option (List UInt8 × List UInt8)) : SvmState :=
  { serializeTxWithCpi c metas signers data progId cpi with
    linkedCalleeProgs := linked, cpiReturnDataHandler := returns }

/-- What the runtime gives the ELF for the same instruction: the model's start, with `.rodata` mapped at
`rodataBase` and the sBPF v3 entry stack pointer. -/
def elfInput (rodataBase : UInt64) (rodata : ByteArray) (s : SvmState) : Input :=
  { ptr := ACC_MEM_LO
    initMem := overlayRodata rodataBase rodata s.mem
    initStackSp := sbpfInitStackSp
    rodataBase
    hostState := { s.toMeta with stackSp := sbpfInitStackSp } }

/-- A check of the Solana runtime that `EntryStep` does not make: no written account grew by more than 10240 bytes. -/
def LengthsOk (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (post : SvmState) : Prop :=
  ∀ (i : Nat) (m : TxAccMeta) (spec : SerializedAccSpec),
    metas[i]? = some m → (txAccSpecs c metas signers)[i]? = some spec →
    metaIsWritable metas m.key = true → spec.isDup = false →
    (post.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i + ABI.accDataLenOffset)).toNat ≤
      spec.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat

/-- The ELF ran one instruction with success and ended in `z`. What it calls obeys the rules of a step, as in
`EntryStep`.
ASSUMED about them (`unseen`): called programs cannot tell what is in `priv`, the compiler's scratch memory in the
caller's stack. -/
structure ElfRan (text rodata : ByteArray) (rodataBase : UInt64) (priv : Ptr → Prop) (c : Chain)
    (metas : List TxAccMeta)
    (signers : List Pubkey) (data : ByteArray) (progId : Pubkey) (cpi : VerifyCpiHandler)
    (linked : List (List UInt8))
    (returns : (UInt64 → UInt8) → CpiInvocation → Option (List UInt8 × List UInt8)) (z : Output) : Prop where
  policy : CpiPolicyNested progId cpi
  unlinked : PinnedUnlinked linked
  unseen : HostRespectsPrivate priv cpi returns
  bounds : AgaveTxBounds c metas signers data
  runs : RawMachineHalts text rodata
    (elfInput rodataBase rodata (instrStart c metas signers data progId cpi linked returns)) z
  succeeded : z.retCode = 0
  lengths : LengthsOk c metas signers (machineSvmState z)

/-- `EntryStep` with the machine in the place of the Lean program. -/
inductive ElfStep (text rodata : ByteArray) (rodataBase : UInt64) (priv : Ptr → Prop) (d : Deployment) :
    Chain → TxEntry → Chain → Prop where
  | ours {c metas signers data cpi linked returns z}
      (signed : ExtendedSignerOk d.isOffCurve d.userSigns d.pdaSigns signers)
      (ran : ElfRan text rodata rodataBase priv c metas signers data d.progId cpi linked returns z) :
      ElfStep text rodata rodataBase priv d c (.ours metas signers data z.finalHost.cpiCalls)
        (commitIx c metas signers (machineSvmState z))
  | other {c c' p} (notOurs : p ≠ d.progId)
      (rules : AgaveExternalIxStep p d.isOffCurve d.isProgPda d.userSigns c c')
      (sameClock : c' = { c with accts := c'.accts, keysConsistent := c'.keysConsistent }) :
      ElfStep text rodata rodataBase priv d c (.other p) c'

/-! ## The tie, for one instruction -/

/-- On every instruction, and whatever the called programs do: what the program does with success the ELF does,
with the same account memory and the same calls; and when the program refuses, the ELF does not succeed (it may
return a code, trap or run on). -/
structure ElfMatches (text rodata : ByteArray) (rodataBase : UInt64) (priv : Ptr → Prop)
    (entry : Ptr → SolanaM Unit) : Prop where
  ok : ∀ c metas signers data progId cpi linked returns post,
    CpiPolicyNested progId cpi → PinnedUnlinked linked → HostRespectsPrivate priv cpi returns →
    AgaveTxBounds c metas signers data →
    entry ACC_MEM_LO (instrStart c metas signers data progId cpi linked returns) = .ok () post →
    ∃ z, RawMachineHalts text rodata
        (elfInput rodataBase rodata (instrStart c metas signers data progId cpi linked returns)) z ∧
      z.retCode = 0 ∧ AccMemEq (machineSvmState z) post ∧ z.finalHost.cpiCalls = post.cpiCalls
  err : ∀ c metas signers data progId cpi linked returns code post z,
    CpiPolicyNested progId cpi → PinnedUnlinked linked → HostRespectsPrivate priv cpi returns →
    AgaveTxBounds c metas signers data →
    entry ACC_MEM_LO (instrStart c metas signers data progId cpi linked returns) = .err code post →
    RawMachineHalts text rodata
      (elfInput rodataBase rodata (instrStart c metas signers data progId cpi linked returns)) z →
    z.retCode ≠ 0

/-! ## What `ElfMatches` gives, for every program (no premise on the program) -/

/-- The ELF does nothing that the program does not do. `Reached`, `Later` and `InRow` follow by induction. -/
def ElfStepSoundStatement : Prop :=
  ∀ (text rodata : ByteArray) (base : UInt64) (priv : Ptr → Prop) (d : Deployment),
    ElfMatches text rodata base priv d.entrypoint →
    ∀ c e c', ElfStep text rodata base priv d c e c' → EntryStep d c e c'

/-- And it does all that the program does, within the limit on account growth. -/
def ElfStepCompleteStatement : Prop :=
  ∀ (text rodata : ByteArray) (base : UInt64) (priv : Ptr → Prop) (d : Deployment),
    ElfMatches text rodata base priv d.entrypoint →
    ∀ c metas signers data cpi linked returns post,
      CpiPolicyNested d.progId cpi → PinnedUnlinked linked → HostRespectsPrivate priv cpi returns →
      ExtendedSignerOk d.isOffCurve d.userSigns d.pdaSigns signers → AgaveTxBounds c metas signers data →
      d.entrypoint ACC_MEM_LO (instrStart c metas signers data d.progId cpi linked returns) = .ok () post →
      LengthsOk c metas signers post →
      ElfStep text rodata base priv d c (.ours metas signers data post.cpiCalls) (commitIx c metas signers post)

/-- `Attempt`, which `svm_call` and the per-call promises use: it succeeds exactly when the ELF does, and then both
make the same calls and leave the same chain. -/
def ElfAttemptStatement : Prop :=
  ∀ (text rodata : ByteArray) (base : UInt64) (priv : Ptr → Prop) (entry : Ptr → SolanaM Unit)
    (op : UInt8) (n : Nat),
    ElfMatches text rodata base priv entry → ∀ d : Attempt entry op n,
    (∀ z, ElfRan text rodata base priv d.c d.metas d.sg d.ix d.pid d.cpi d.linked d.returns z →
      d.ok ∧ d.calls = z.finalHost.cpiCalls ∧ d.committed = commitIx d.c d.metas d.sg (machineSvmState z)) ∧
    (d.ok → HostRespectsPrivate priv d.cpi d.returns →
      ∃ z, RawMachineHalts text rodata (elfInput base rodata d.start) z ∧
      z.retCode = 0 ∧ z.finalHost.cpiCalls = d.calls ∧
      (LengthsOk d.c d.metas d.sg (machineSvmState z) →
        d.committed = commitIx d.c d.metas d.sg (machineSvmState z)))

/-! ## A called program -/

/-- `CalleeRan` with the machine in the place of the Lean program. -/
def ElfCalleeRan (text rodata : ByteArray) (base : UInt64) (priv : Ptr → Prop) (program : Pubkey) (data : List UInt8)
    (accounts : List (Pubkey × Bool × Bool)) (c c' : Chain) : Prop :=
  ∃ inner linked returns signers ix z, ix.data.toList = data ∧
    (∀ k, k ∈ signers ↔ ∃ w, (k, w, true) ∈ accounts) ∧
    ElfRan text rodata base priv c (metasOf accounts) signers ix program inner linked returns z ∧
    c' = commitIx c (metasOf accounts) signers (machineSvmState z)

/-- So `Deployed`, assumed of the ELF (with `ElfCalleeRan`), gives `Deployed program entry`. -/
def ElfCalleeStatement : Prop :=
  ∀ (text rodata : ByteArray) (base : UInt64) (priv : Ptr → Prop) (entry : Ptr → SolanaM Unit),
    ElfMatches text rodata base priv entry → ∀ program data accounts c c',
    ElfCalleeRan text rodata base priv program data accounts c c' → CalleeRan program entry data accounts c c'

/-! ## Where `ElfMatches` comes from, with today's compiler proof -/

/-- `RawOutcome`, and all of the host state except the stack cursor (calls, return data, logs). The certificate
proves this already (`machineHalts_of_runEntry_cert`); `ChainRefines` drops it. -/
def RawOutcomeHost (text rodata : ByteArray) (x : Input) (rc : UInt64) (post : SvmState) : Prop :=
  ∃ z : Output, RawMachineHalts text rodata x z ∧ z.retCode = rc ∧ AccMemEq (machineSvmState z) post ∧
    z.finalHost = { post.toMeta with stackSp := z.finalHost.stackSp }

/-- `ChainRefines` with `RawOutcomeHost`. -/
structure ChainRefinesHost (text rodata : ByteArray) (rodataBase : UInt64)
    (cpiTcb : VerifyCpiHandler → Prop) (entry : Ptr → SolanaM Unit) : Prop where
  ok : ∀ s x post, ChainExecSpec rodata rodataBase cpiTcb s x → entry ACC_MEM_LO s = .ok () post →
    RawOutcomeHost text rodata x 0 post
  err : ∀ s x code post, ChainExecSpec rodata rodataBase cpiTcb s x → entry ACC_MEM_LO s = .err code post →
    RawOutcomeHost text rodata x code post

/-- The fields of the state in which the two starts may differ. -/
def withHost (s : SvmState) (sp : UInt64) (cpi : VerifyCpiHandler) (linked : List (List UInt8))
    (returns : (UInt64 → UInt8) → CpiInvocation → Option (List UInt8 × List UInt8)) : SvmState :=
  { s with stackSp := sp, cpiHandler := cpi, linkedCalleeProgs := linked, cpiReturnDataHandler := returns }

def mapStep {α : Type} (f : SvmState → SvmState) : SvmStep α → SvmStep α
  | .ok a s => .ok a (f s)
  | .err code s => .err code (f s)

/-- The program neither uses the stack cursor nor what says what calls do. Closed under `bind`: a syntactic fact
that `certify` could prove, as it proves `NeverErr0`. -/
def StartBlind {α : Type} (m : SolanaM α) : Prop :=
  ∀ s sp cpi linked returns,
    m (withHost s sp cpi linked returns) = mapStep (withHost · sp cpi linked returns) (m s)

/-- The same for the ELF: its runs do not depend on what calls do. A fact about the bytes (no invoke syscall). -/
def TextIgnoresCalls (text rodata : ByteArray) : Prop :=
  ∀ (x : Input) (y : Output) (cpi : VerifyCpiHandler) (linked : List (List UInt8))
    (returns : (UInt64 → UInt8) → CpiInvocation → Option (List UInt8 × List UInt8)),
    let other (h : CompileProofs.SvmMeta) : CompileProofs.SvmMeta :=
      { h with cpiHandler := cpi, linkedCalleeProgs := linked, cpiReturnDataHandler := returns }
    RawMachineHalts text rodata x y →
      RawMachineHalts text rodata { x with hostState := other x.hostState } { y with finalHost := other y.finalHost }

/-- Today's reach: programs without stack allocation, calls and `.rodata`. -/
def ElfMatchesOfChainRefinesStatement : Prop :=
  ∀ (text : ByteArray) (cpiTcb : VerifyCpiHandler → Prop) (entry : Ptr → SolanaM Unit),
    ChainRefinesHost text ByteArray.empty 0 cpiTcb entry → cpiTcb defaultCpiHandler →
    StartBlind (entry ACC_MEM_LO) → TextIgnoresCalls text ByteArray.empty →
    (∀ s code post, entry ACC_MEM_LO s = .err code post → code ≠ 0) →
    ∀ priv, ElfMatches text ByteArray.empty 0 priv entry

end LeanSVM.Svm
