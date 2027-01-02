import LeanSVM.Runtime
import LeanSVM.SBPF.IsaSemantics

/-!
# LeanSVM.Compiler.SyscallSemantics

Minimal, compiler-free host metadata and Solana syscall semantics (`SvmMeta`,
`SvmState.toMeta`/`ofMemMeta`, `solanaSyscallSem`) for `LeanSVM.Svm.Chain` (`lean-svm#124`).
-/

set_option autoImplicit false

namespace LeanSVM.Compiler.CompileProofs

open LeanSVM
open LeanSVM.Compiler.ProgramRefinement

/-- Host/metadata component of `SvmState` (everything other than flat memory `mem`). -/
structure SvmMeta where
  logs                : List String := []
  stackSp             : UInt64 := 0x200001000
  slot                : UInt64 := 0
  epochStartTimestamp : UInt64 := 0
  epoch               : UInt64 := 0
  leaderScheduleEpoch : UInt64 := 0
  unixTimestamp       : UInt64 := 0
  rent                : RentSysvar := {}
  returnData          : List UInt8 := []
  returnDataProgramId : List UInt8 := []
  callerProgramId     : List UInt8 := List.replicate 32 0
  txDataAllocated     : UInt64 := 0
  cpiHandler          : (UInt64 → UInt8) → CpiInvocation → UInt64 × (UInt64 → UInt8) :=
    defaultCpiHandler
  linkedCalleeProgs   : List (List UInt8) := []
  cpiBaselineMem      : Option (UInt64 → UInt8) := none
  cpiBaselineSlots    : List (UInt64 × Bool) := []
  cpiReturnDataHandler : (UInt64 → UInt8) → CpiInvocation → Option (List UInt8 × List UInt8) :=
    fun _ _ => none
  cpiTrace            : List CpiInvocation := []
  cpiCalls            : List CpiCall := []
  secp256k1RecoverHandler : ByteArray → UInt64 → ByteArray → Except UInt64 ByteArray :=
    fun _ recoveryId _ => if recoveryId > 3 then .error 2 else .error 3
  callerSlotPrivileges : UInt64 → Option (Bool × Bool) := fun _ => none
  callerSlots : List CpiCallerSlot := []
  roMapped : Nat := 0

def _root_.LeanSVM.SvmState.toMeta (s : SvmState) : SvmMeta where
  logs                := s.logs
  stackSp             := s.stackSp
  slot                := s.slot
  epochStartTimestamp := s.epochStartTimestamp
  epoch               := s.epoch
  leaderScheduleEpoch := s.leaderScheduleEpoch
  unixTimestamp       := s.unixTimestamp
  rent                := s.rent
  returnData          := s.returnData
  returnDataProgramId := s.returnDataProgramId
  callerProgramId     := s.callerProgramId
  txDataAllocated     := s.txDataAllocated
  cpiHandler          := s.cpiHandler
  linkedCalleeProgs   := s.linkedCalleeProgs
  cpiBaselineMem      := s.cpiBaselineMem
  cpiBaselineSlots    := s.cpiBaselineSlots
  cpiReturnDataHandler := s.cpiReturnDataHandler
  cpiTrace            := s.cpiTrace
  cpiCalls            := s.cpiCalls
  secp256k1RecoverHandler := s.secp256k1RecoverHandler
  callerSlotPrivileges := s.callerSlotPrivileges
  callerSlots := s.callerSlots
  roMapped := s.roMapped

def _root_.LeanSVM.SvmState.ofMemMeta (mem : UInt64 → UInt8) (md : SvmMeta) : SvmState where
  mem                 := mem
  logs                := md.logs
  stackSp             := md.stackSp
  slot                := md.slot
  epochStartTimestamp := md.epochStartTimestamp
  epoch               := md.epoch
  leaderScheduleEpoch := md.leaderScheduleEpoch
  unixTimestamp       := md.unixTimestamp
  rent                := md.rent
  returnData          := md.returnData
  returnDataProgramId := md.returnDataProgramId
  callerProgramId     := md.callerProgramId
  txDataAllocated     := md.txDataAllocated
  cpiHandler          := md.cpiHandler
  linkedCalleeProgs   := md.linkedCalleeProgs
  cpiBaselineMem      := md.cpiBaselineMem
  cpiBaselineSlots    := md.cpiBaselineSlots
  cpiReturnDataHandler := md.cpiReturnDataHandler
  cpiTrace            := md.cpiTrace
  cpiCalls            := md.cpiCalls
  secp256k1RecoverHandler := md.secp256k1RecoverHandler
  callerSlotPrivileges := md.callerSlotPrivileges
  callerSlots := md.callerSlots
  roMapped := md.roMapped

theorem _root_.LeanSVM.SvmState.ofMemMeta_toMeta (s : SvmState) :
    SvmState.ofMemMeta s.mem s.toMeta = s := by
  cases s
  rfl

theorem _root_.LeanSVM.SvmState.mem_ofMemMeta (mem : UInt64 → UInt8) (md : SvmMeta) :
    (SvmState.ofMemMeta mem md).mem = mem := rfl

theorem _root_.LeanSVM.SvmState.toMeta_ofMemMeta (mem : UInt64 → UInt8) (md : SvmMeta) :
    (SvmState.ofMemMeta mem md).toMeta = md := by
  cases md
  rfl

/-- Decode `len` UTF-8 bytes from `mem` at `ptr` into a `String` for `sol_log_`. -/
def readLogString (mem : UInt64 → UInt8) (ptr : UInt64) (len : Nat) : String :=
  let bytes := (List.range len).map (fun i => mem (ptr + UInt64.ofNat i))
  String.fromUTF8! (ByteArray.mk bytes.toArray)

/-- Exact `IRSyscallSem SvmMeta` matching all `LeanSVM.Runtime` syscalls. -/
def solanaSyscallSem : IRSyscallSem SvmMeta where
  call sym args mem md :=
    let s := SvmState.ofMemMeta mem md
    match sym with
    | "sol_log_" =>
      match sysLog (readLogString mem args.1 args.2.1.toNat) s with
      | .ok () s' => some (0, s'.mem, s'.toMeta)
      | .err _ _  => none
    | "sol_log_64_" =>
      match sysLog64 args.1 args.2.1 args.2.2.1 args.2.2.2.1 args.2.2.2.2 s with
      | .ok () s' => some (0, s'.mem, s'.toMeta)
      | .err _ _  => none
    | "sol_log_compute_units_" =>
      match sysLogComputeUnits s with
      | .ok () s' => some (0, s'.mem, s'.toMeta)
      | .err _ _  => none
    | "sol_memcpy_" =>
      match sysMemcpy args.1 args.2.1 args.2.2.1 s with
      | .ok () s' => some (0, s'.mem, s'.toMeta)
      | .err _ _  => none
    | "sol_memset_" =>
      match sysMemset args.1 args.2.1 args.2.2.1 s with
      | .ok () s' => some (0, s'.mem, s'.toMeta)
      | .err _ _  => none
    | "sol_memcmp_" =>
      match sysMemcmp args.1 args.2.1 args.2.2.1 args.2.2.2.1 s with
      | .ok () s' => some (0, s'.mem, s'.toMeta)
      | .err _ _  => none
    | "sol_sha256" =>
      match sysSha256 args.1 args.2.1 args.2.2.1 s with
      | .ok rc s' => some (rc, s'.mem, s'.toMeta)
      | .err _ _  => none
    | "sol_keccak256" =>
      match sysKeccak256 args.1 args.2.1 args.2.2.1 s with
      | .ok rc s' => some (rc, s'.mem, s'.toMeta)
      | .err _ _  => none
    | "sol_blake3" =>
      match sysBlake3 args.1 args.2.1 args.2.2.1 s with
      | .ok rc s' => some (rc, s'.mem, s'.toMeta)
      | .err _ _  => none
    | "sol_secp256k1_recover" =>
      match sysSecp256k1Recover args.1 args.2.1 args.2.2.1 args.2.2.2.1 s with
      | .ok rc s' => some (rc, s'.mem, s'.toMeta)
      | .err _ _  => none
    | "sol_get_clock_sysvar" =>
      match sysGetClock args.1 s with
      | .ok rc s' => some (rc, s'.mem, s'.toMeta)
      | .err _ _  => none
    | "sol_get_rent_sysvar" =>
      match sysGetRent args.1 s with
      | .ok rc s' => some (rc, s'.mem, s'.toMeta)
      | .err _ _  => none
    | "sol_set_return_data" =>
      match sysSetReturnData args.1 args.2.1 s with
      | .ok () s' => some (0, s'.mem, s'.toMeta)
      | .err _ _  => none
    | "sol_get_return_data" =>
      match sysGetReturnData args.1 args.2.1 args.2.2.1 s with
      | .ok rc s' => some (rc, s'.mem, s'.toMeta)
      | .err _ _  => none
    | "sol_create_program_address" =>
      match sysCreateProgramAddress args.1 args.2.1 args.2.2.1 args.2.2.2.1 s with
      | .ok rc s' => some (rc, s'.mem, s'.toMeta)
      | .err _ _  => none
    | "sol_try_find_program_address" =>
      match sysTryFindProgramAddress args.1 args.2.1 args.2.2.1 args.2.2.2.1 args.2.2.2.2 s with
      | .ok rc s' => some (rc, s'.mem, s'.toMeta)
      | .err _ _  => none
    | "sol_invoke_signed_c" =>
      match sysInvokeSignedC args.1 args.2.1 args.2.2.1 args.2.2.2.1 args.2.2.2.2 s with
      | .ok rc s' => some (rc, s'.mem, s'.toMeta)
      | .err _ _  => none
    | _ => none

end LeanSVM.Compiler.CompileProofs
