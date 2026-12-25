import LeanSVM.Svm.Chain
import LeanSVM.Compiler.RuntimeCpiPrivacy
import LeanSVM.Verify.CalleeDeployed
import LeanSVM.Verify.PromiseHistory

/-!
# What it means that a deployed ELF does what its Lean program does (`lean-svm#173`)

Statements only. `ElfStep` is one step of the chain in which the program's part is run by the raw machine on the ELF's
text. It mentions no Lean program. `ElfMatches` ties the two for one instruction, and the `…Statement` definitions
are the general theorems that carry every promise over `EntryStep`, `Reached`, `Attempt` and `CalleeRan` to the ELF.
`ElfStepBridge` gets `ElfMatches` from a compiler certificate.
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

/-- A called program gets the call (program id, account list, data, what the accounts hold, who signed) and nothing
else of its caller: whatever `priv` marks in the caller's memory below the accounts, changing it changes neither the
answer, nor the return data, nor what is written elsewhere. `defaultCpiHandler_sees_only_the_call` is an instance.

NOT said here: that the answer is the same when the caller keeps the call's buffers at other addresses. -/
def SeesOnlyTheCall (cpi : VerifyCpiHandler)
    (returns : (UInt64 → UInt8) → CpiInvocation → Option (List UInt8 × List UInt8)) : Prop :=
  ∀ priv : Ptr → Prop, (∀ a, priv a → a.toNat < ACC_MEM_LO.toNat) → HostRespectsPrivate priv cpi returns

/-- ASSUMED about Solana, for one instruction of the program at `progId`. -/
structure SolanaFacts (progId : Pubkey) (cpi : VerifyCpiHandler) (linked : List (List UInt8))
    (returns : (UInt64 → UInt8) → CpiInvocation → Option (List UInt8 × List UInt8))
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (data : ByteArray) : Prop where
  /-- A called program obeys the ownership, lamport and privilege rules of the runtime (`cpi` says what it does). -/
  policy : CpiPolicyNested progId cpi
  /-- SPL Token and the System program do not call further programs that write accounts of others. -/
  unlinked : PinnedUnlinked linked
  /-- A called program sees the call, not the caller's memory. -/
  seesOnlyTheCall : SeesOnlyTheCall cpi returns
  /-- At most 255 accounts, and the serialized transaction fits the input region. -/
  bounds : AgaveTxBounds c metas signers data

/-- The ELF ran one instruction with success and ended in `z`. -/
structure ElfRan (text rodata : ByteArray) (rodataBase : UInt64) (c : Chain) (metas : List TxAccMeta)
    (signers : List Pubkey) (data : ByteArray) (progId : Pubkey) (cpi : VerifyCpiHandler)
    (linked : List (List UInt8))
    (returns : (UInt64 → UInt8) → CpiInvocation → Option (List UInt8 × List UInt8)) (z : Output) : Prop where
  solana : SolanaFacts progId cpi linked returns c metas signers data
  runs : RawMachineHalts text rodata
    (elfInput rodataBase rodata (instrStart c metas signers data progId cpi linked returns)) z
  succeeded : z.retCode = 0
  lengths : LengthsOk c metas signers (machineSvmState z)

/-- `EntryStep` with the machine in the place of the Lean program. -/
inductive ElfStep (text rodata : ByteArray) (rodataBase : UInt64) (d : Deployment) :
    Chain → TxEntry → Chain → Prop where
  | ours {c metas signers data cpi linked returns z}
      (signed : ExtendedSignerOk d.isOffCurve d.userSigns d.pdaSigns signers)
      (ran : ElfRan text rodata rodataBase c metas signers data d.progId cpi linked returns z) :
      ElfStep text rodata rodataBase d c (.ours metas signers data z.finalHost.cpiCalls)
        (commitIx c metas signers (machineSvmState z))
  | other {c c' p} (notOurs : p ≠ d.progId)
      (rules : AgaveExternalIxStep p d.isOffCurve d.isProgPda d.userSigns c c')
      (sameClock : c' = { c with accts := c'.accts, keysConsistent := c'.keysConsistent }) :
      ElfStep text rodata rodataBase d c (.other p) c'

/-! ## The tie, for one instruction -/

/-- On every instruction, and whatever the called programs do: what the program does with success the ELF does,
with the same account memory and the same calls. When the program refuses, the ELF does not succeed (it may
return a code, trap or run on). -/
structure ElfMatches (text rodata : ByteArray) (rodataBase : UInt64) (entry : Ptr → SolanaM Unit) : Prop where
  ok : ∀ c metas signers data progId cpi linked returns post,
    SolanaFacts progId cpi linked returns c metas signers data →
    entry ACC_MEM_LO (instrStart c metas signers data progId cpi linked returns) = .ok () post →
    ∃ z, RawMachineHalts text rodata
        (elfInput rodataBase rodata (instrStart c metas signers data progId cpi linked returns)) z ∧
      z.retCode = 0 ∧ AccMemEq (machineSvmState z) post ∧ z.finalHost.cpiCalls = post.cpiCalls
  err : ∀ c metas signers data progId cpi linked returns code post z,
    SolanaFacts progId cpi linked returns c metas signers data →
    entry ACC_MEM_LO (instrStart c metas signers data progId cpi linked returns) = .err code post →
    RawMachineHalts text rodata
      (elfInput rodataBase rodata (instrStart c metas signers data progId cpi linked returns)) z →
    z.retCode ≠ 0

/-! ## What `ElfMatches` gives, for every program (no premise on the program, proofs in `ElfStepProof`) -/

/-- The ELF does nothing that the program does not do. `Reached`, `Later` and `InRow` follow by induction. -/
def ElfStepSoundStatement : Prop :=
  ∀ (text rodata : ByteArray) (base : UInt64) (d : Deployment), ElfMatches text rodata base d.entrypoint →
    ∀ c e c', ElfStep text rodata base d c e c' → EntryStep d c e c'

/-- And it does all that the program does. `LengthsOk` is a check of the runtime that the model does not make. -/
def ElfStepCompleteStatement : Prop :=
  ∀ (text rodata : ByteArray) (base : UInt64) (d : Deployment), ElfMatches text rodata base d.entrypoint →
    ∀ c metas signers data cpi linked returns post,
      SolanaFacts d.progId cpi linked returns c metas signers data →
      ExtendedSignerOk d.isOffCurve d.userSigns d.pdaSigns signers →
      d.entrypoint ACC_MEM_LO (instrStart c metas signers data d.progId cpi linked returns) = .ok () post →
      LengthsOk c metas signers post →
      ElfStep text rodata base d c (.ours metas signers data post.cpiCalls) (commitIx c metas signers post)

/-- `Attempt`, which `svm_call` and the per-call promises use: it succeeds exactly when the ELF does, and then both
make the same calls and leave the same chain. -/
def ElfAttemptStatement : Prop :=
  ∀ (text rodata : ByteArray) (base : UInt64) (entry : Ptr → SolanaM Unit) (op : UInt8) (n : Nat),
    ElfMatches text rodata base entry → ∀ d : Attempt entry op n,
    (∀ z, ElfRan text rodata base d.c d.metas d.sg d.ix d.pid d.cpi d.linked d.returns z →
      d.ok ∧ d.calls = z.finalHost.cpiCalls ∧ d.committed = commitIx d.c d.metas d.sg (machineSvmState z)) ∧
    (d.ok → SeesOnlyTheCall d.cpi d.returns →
      ∃ z, RawMachineHalts text rodata (elfInput base rodata d.start) z ∧
      z.retCode = 0 ∧ z.finalHost.cpiCalls = d.calls ∧
      (LengthsOk d.c d.metas d.sg (machineSvmState z) →
        d.committed = commitIx d.c d.metas d.sg (machineSvmState z)))

/-! ## A called program -/

/-- `CalleeRan` with the machine in the place of the Lean program. -/
def ElfCalleeRan (text rodata : ByteArray) (base : UInt64) (program : Pubkey) (data : List UInt8)
    (accounts : List (Pubkey × Bool × Bool)) (c c' : Chain) : Prop :=
  ∃ inner linked returns signers ix z, ix.data.toList = data ∧
    (∀ k, k ∈ signers ↔ ∃ w, (k, w, true) ∈ accounts) ∧
    ElfRan text rodata base c (metasOf accounts) signers ix program inner linked returns z ∧
    c' = commitIx c (metasOf accounts) signers (machineSvmState z)

/-- So `Deployed`, assumed of the ELF (with `ElfCalleeRan`), gives `Deployed program entry`. -/
def ElfCalleeStatement : Prop :=
  ∀ (text rodata : ByteArray) (base : UInt64) (entry : Ptr → SolanaM Unit), ElfMatches text rodata base entry →
    ∀ program data accounts c c',
    ElfCalleeRan text rodata base program data accounts c c' → CalleeRan program entry data accounts c c'

/-! ## Where `ElfMatches` comes from -/

/-- The model's start as the ELF has it: the sBPF v3 entry stack pointer, and `.rodata` in memory. -/
def elfStart (rodataBase : UInt64) (rodata : ByteArray) (s : SvmState) : SvmState :=
  { s with mem := overlayRodata rodataBase rodata s.mem, stackSp := sbpfInitStackSp }

/-- Two runs end alike: the same error code, or success with the same account memory and calls. -/
def SameResult : SvmStep Unit → SvmStep Unit → Prop
  | .ok _ a, .ok _ b => AccMemEq a b ∧ a.cpiCalls = b.cpiCalls
  | .err code _, .err code' _ => code = code'
  | _, _ => False

/-- The program's result does not depend on where its stack starts or on `.rodata` being in memory. The one fact
about the program that the certificate does not give yet, and `ElfStepNoAlloc` proves it without stack buffers. -/
def StartIndependent (rodataBase : UInt64) (rodata : ByteArray) (entry : Ptr → SolanaM Unit) : Prop :=
  ∀ c metas signers data progId cpi linked returns, SolanaFacts progId cpi linked returns c metas signers data →
    SameResult (entry ACC_MEM_LO (instrStart c metas signers data progId cpi linked returns))
      (entry ACC_MEM_LO (elfStart rodataBase rodata (instrStart c metas signers data progId cpi linked returns)))

end LeanSVM.Svm
