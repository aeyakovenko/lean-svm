/-
  LeanSVM.Compiler.CompileProofs
  Runtime-to-IR Bridge (`SolanaM` / `SvmState` ↔ `SbfIR` `evalIRProg`):

  1. Exact `SvmState` ↔ `(UInt64 → UInt8) × SvmMeta` isomorphism and `solanaSyscallSem : IRSyscallSem SvmMeta`
     faithful to all 15 Solana syscalls in `LeanSVM.Runtime` (`sol_log_`, `sol_log_64_`,
     `sol_log_compute_units_`, `sol_memcpy_`, `sol_memset_`, `sol_memcmp_`, `sol_sha256`,
     `sol_keccak256`, `sol_get_clock_sysvar`, `sol_get_rent_sysvar`, `sol_set_return_data`,
     `sol_get_return_data`, `sol_create_program_address`, `sol_try_find_program_address`,
     `sol_invoke_signed_c`).
  2. Bit-exact memory operation equivalence (pure kernel Lean, ZERO `bv_decide`):
     - `SvmState.readU8/U16/U32/U64` = `loadBytes` (`.b1/.b2/.b4/.b8`)
     - `SvmState.writeU8/U16/U32/U64` = `storeBytes` (`.b1/.b2/.b4/.b8`)
  3. Fuel monotonicity of `evalIRProgBlocks` (`evalIRProgBlocks_fuel_mono`).
-/
import LeanSVM.Runtime
import LeanSVM.Compiler.ProgramRefinement

namespace LeanSVM.Compiler.CompileProofs

open LeanSVM
open LeanSVM.SBPF
open LeanSVM.Compiler
open LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.LowerProofs
open LeanSVM.Compiler.ProgramRefinement

/-! ## 1. Exact `SvmState` ↔ `(mem, SvmMeta)` Isomorphism & `solanaSyscallSem` -/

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
  cpiHandler          : (UInt64 → UInt8) → CpiInvocation → UInt64 × (UInt64 → UInt8) := defaultCpiHandler
  linkedCalleeProgs   : List (List UInt8) := []
  cpiBaselineMem      : Option (UInt64 → UInt8) := none
  cpiBaselineSlots    : List (UInt64 × Bool) := []
  cpiReturnDataHandler : (UInt64 → UInt8) → CpiInvocation → Option (List UInt8 × List UInt8) := fun _ _ => none
  cpiTrace            : List CpiInvocation := []
  secp256k1RecoverHandler : ByteArray → UInt64 → ByteArray → Except UInt64 ByteArray :=
    fun _ recoveryId _ => if recoveryId > 3 then .error 2 else .error 3
  callerSlotPrivileges : UInt64 → Option (Bool × Bool) := fun _ => none
  callerSlotOrigDataLens : UInt64 → Option UInt64 := fun _ => none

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
  secp256k1RecoverHandler := s.secp256k1RecoverHandler
  callerSlotPrivileges := s.callerSlotPrivileges
  callerSlotOrigDataLens := s.callerSlotOrigDataLens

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
  secp256k1RecoverHandler := md.secp256k1RecoverHandler
  callerSlotPrivileges := md.callerSlotPrivileges
  callerSlotOrigDataLens := md.callerSlotOrigDataLens

theorem _root_.LeanSVM.SvmState.ofMemMeta_toMeta (s : SvmState) :
    SvmState.ofMemMeta s.mem s.toMeta = s := by
  cases s; rfl

theorem _root_.LeanSVM.SvmState.mem_ofMemMeta (mem : UInt64 → UInt8) (md : SvmMeta) :
    (SvmState.ofMemMeta mem md).mem = mem := rfl

theorem _root_.LeanSVM.SvmState.toMeta_ofMemMeta (mem : UInt64 → UInt8) (md : SvmMeta) :
    (SvmState.ofMemMeta mem md).toMeta = md := by
  cases md; rfl

/-- Decode `len` UTF-8 bytes from `mem` at `ptr` into a `String` for `sol_log_`. -/
def readLogString (mem : UInt64 → UInt8) (ptr : UInt64) (len : Nat) : String :=
  let bytes := (List.range len).map (fun i => mem (ptr + UInt64.ofNat i))
  String.fromUTF8! (ByteArray.mk bytes.toArray)

/-- Exact `IRSyscallSem SvmMeta` matching all 15 `LeanSVM.Runtime` syscalls! -/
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

/-! ## 2. Bit-Exact Memory Operation Equivalence (`SvmState` ↔ `loadBytes` / `storeBytes`) -/

private theorem ui64_add_add_nat (a : UInt64) (m n : Nat) :
    (a + UInt64.ofNat m) + UInt64.ofNat n = a + UInt64.ofNat (m + n) := by
  have hOfNat : ∀ k : Nat, (UInt64.ofNat k).toNat = k % 2 ^ 64 := fun _ => rfl
  apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_add, hOfNat, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

private theorem ui16_toUInt64_or (x y : UInt16) :
    (x ||| y).toUInt64 = x.toUInt64 ||| y.toUInt64 := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp

private theorem ui32_toUInt64_or (x y : UInt32) :
    (x ||| y).toUInt64 = x.toUInt64 ||| y.toUInt64 := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp

private theorem ui8_toUInt16_shl_toUInt64 (b : UInt8) :
    (b.toUInt16 <<< 8).toUInt64 = b.toUInt64 <<< 8 := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [UInt16.toBitVec_toUInt64, UInt8.toBitVec_toUInt16, UInt8.toBitVec_toUInt64,
    UInt16.toBitVec_shiftLeft, UInt64.toBitVec_shiftLeft, BitVec.getLsbD_setWidth]
  by_cases h16 : i < 16
  · by_cases h8 : i < 8 <;> simp [hi, h16, h8]
  · simp [hi, h16, BitVec.getLsbD_of_ge b.toBitVec (i - 8) (by omega)]

private theorem ui8_toUInt32_shl_toUInt64 (b : UInt8) (k : Nat) (hk : k = 8 ∨ k = 16 ∨ k = 24) :
    (b.toUInt32 <<< UInt32.ofNat k).toUInt64 = b.toUInt64 <<< UInt64.ofNat k := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rcases hk with rfl | rfl | rfl
  all_goals
    simp only [UInt32.toBitVec_toUInt64, UInt8.toBitVec_toUInt32, UInt8.toBitVec_toUInt64,
      UInt32.toBitVec_shiftLeft, UInt64.toBitVec_shiftLeft, BitVec.getLsbD_setWidth]
    by_cases h32 : i < 32
    · simp [hi, h32]
    · simp [hi, h32,
        BitVec.getLsbD_of_ge b.toBitVec (i - 8) (by omega),
        BitVec.getLsbD_of_ge b.toBitVec (i - 16) (by omega),
        BitVec.getLsbD_of_ge b.toBitVec (i - 24) (by omega)]

private theorem ui64_shl32_or (x y : UInt64) :
    (x ||| y) <<< 32 = (x <<< 32) ||| (y <<< 32) := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, BitVec.getLsbD_shiftLeft, Bool.and_or_distrib_left]

private theorem ui64_shl_shl (b : UInt64) (k : Nat) (hk : k = 8 ∨ k = 16 ∨ k = 24) :
    (b <<< UInt64.ofNat k) <<< 32 = b <<< UInt64.ofNat (k + 32) := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rcases hk with rfl | rfl | rfl
  · by_cases h : i < 40 <;> simp [hi, h]
  · by_cases h : i < 48 <;> simp [hi, h]
  · by_cases h : i < 56 <;> simp [hi, h]

theorem svmState_readU8_eq_loadBytes (s : SvmState) (addr : UInt64) :
    (s.readU8 addr).toUInt64 = loadBytes s.mem addr .b1 := rfl

theorem svmState_readU16_eq_loadBytes (s : SvmState) (addr : UInt64) :
    (s.readU16 addr).toUInt64 = loadBytes s.mem addr .b2 := by
  unfold SvmState.readU16 loadBytes
  rw [ui16_toUInt64_or, ui8_toUInt16_shl_toUInt64]
  rfl

theorem svmState_readU32_eq_loadBytes (s : SvmState) (addr : UInt64) :
    (s.readU32 addr).toUInt64 = loadBytes s.mem addr .b4 := by
  unfold SvmState.readU32 loadBytes
  rw [ui32_toUInt64_or, ui32_toUInt64_or, ui32_toUInt64_or]
  have h8 : (s.mem (addr + 1)).toUInt32 <<< 8 = (s.mem (addr + 1)).toUInt32 <<< UInt32.ofNat 8 := rfl
  have h16 : (s.mem (addr + 2)).toUInt32 <<< 16 = (s.mem (addr + 2)).toUInt32 <<< UInt32.ofNat 16 := rfl
  have h24 : (s.mem (addr + 3)).toUInt32 <<< 24 = (s.mem (addr + 3)).toUInt32 <<< UInt32.ofNat 24 := rfl
  rw [h8, h16, h24,
      ui8_toUInt32_shl_toUInt64 _ 8 (Or.inl rfl),
      ui8_toUInt32_shl_toUInt64 _ 16 (Or.inr (Or.inl rfl)),
      ui8_toUInt32_shl_toUInt64 _ 24 (Or.inr (Or.inr rfl))]
  rfl

theorem svmState_readU64_eq_loadBytes (s : SvmState) (addr : UInt64) :
    s.readU64 addr = loadBytes s.mem addr .b8 := by
  unfold SvmState.readU64
  rw [svmState_readU32_eq_loadBytes s addr, svmState_readU32_eq_loadBytes s (addr + 4)]
  unfold loadBytes; dsimp only
  rw [ui64_shl32_or, ui64_shl32_or, ui64_shl32_or]
  have h5 : (addr + 4) + 1 = addr + 5 := ui64_add_add_nat addr 4 1
  have h6 : (addr + 4) + 2 = addr + 6 := ui64_add_add_nat addr 4 2
  have h7 : (addr + 4) + 3 = addr + 7 := ui64_add_add_nat addr 4 3
  rw [h5, h6, h7]
  have h8 : (s.mem (addr + 5)).toUInt64 <<< 8 = (s.mem (addr + 5)).toUInt64 <<< UInt64.ofNat 8 := rfl
  have h16 : (s.mem (addr + 6)).toUInt64 <<< 16 = (s.mem (addr + 6)).toUInt64 <<< UInt64.ofNat 16 := rfl
  have h24 : (s.mem (addr + 7)).toUInt64 <<< 24 = (s.mem (addr + 7)).toUInt64 <<< UInt64.ofNat 24 := rfl
  rw [h8, h16, h24,
      ui64_shl_shl _ 8 (Or.inl rfl), ui64_shl_shl _ 16 (Or.inr (Or.inl rfl)),
      ui64_shl_shl _ 24 (Or.inr (Or.inr rfl))]
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [UInt64.toBitVec_or, Bool.or_assoc]

private theorem ui64_trunc_toUInt8_16 (v : UInt16) : v.toUInt8 = v.toUInt64.toUInt8 := by
  apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi, show i < 16 by omega]

private theorem ui16_shr8_toUInt8 (v : UInt16) : (v >>> 8).toUInt8 = (v.toUInt64 >>> 8).toUInt8 := by
  apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [UInt16.toBitVec_shiftRight, UInt64.toBitVec_shiftRight,
    BitVec.getLsbD_ushiftRight, hi, show 8 + i < 16 by omega, show 8 + i < 64 by omega]

theorem svmState_writeU8_eq_storeBytes (s : SvmState) (addr : UInt64) (v : UInt8) :
    (s.writeU8 addr v).mem = storeBytes s.mem addr .b1 v.toUInt64 := by
  unfold SvmState.writeU8 storeBytes writeByte
  have hv : v.toUInt64.toUInt8 = v := by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi]
  rw [hv]

theorem svmState_writeU16_eq_storeBytes (s : SvmState) (addr : UInt64) (v : UInt16) :
    (s.writeU16 addr v).mem = storeBytes s.mem addr .b2 v.toUInt64 := by
  unfold SvmState.writeU16 SvmState.writeU8 storeBytes writeByte
  rw [ui64_trunc_toUInt8_16, ui16_shr8_toUInt8]

theorem svmState_writeU32_eq_storeBytes (s : SvmState) (addr : UInt64) (v : UInt32) :
    (s.writeU32 addr v).mem = storeBytes s.mem addr .b4 v.toUInt64 := by
  unfold SvmState.writeU32 SvmState.writeU16 SvmState.writeU8 storeBytes writeByte
  have h3 : (addr + 2) + 1 = addr + 3 := ui64_add_add_nat addr 2 1
  rw [h3]
  have hb0 : v.toUInt16.toUInt8 = v.toUInt64.toUInt8 := by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show i < 32 by omega]
  have hb1 : (v.toUInt16 >>> 8).toUInt8 = (v.toUInt64 >>> 8).toUInt8 := by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [UInt16.toBitVec_shiftRight, UInt64.toBitVec_shiftRight,
      BitVec.getLsbD_ushiftRight, hi, show 8 + i < 16 by omega, show 8 + i < 32 by omega, show 8 + i < 64 by omega]
  have hb2 : (v >>> 16).toUInt16.toUInt8 = (v.toUInt64 >>> 16).toUInt8 := by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [UInt32.toBitVec_shiftRight, UInt64.toBitVec_shiftRight,
      BitVec.getLsbD_ushiftRight, hi, show 16 + i < 32 by omega, show 16 + i < 64 by omega]
  have hb3 : ((v >>> 16).toUInt16 >>> 8).toUInt8 = (v.toUInt64 >>> 24).toUInt8 := by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [UInt32.toBitVec_shiftRight, UInt16.toBitVec_shiftRight,
      UInt64.toBitVec_shiftRight, BitVec.getLsbD_ushiftRight,
      hi, show 8 + i < 16 by omega, show 24 + i < 64 by omega, show 16 + (8 + i) = 24 + i by omega]
  rw [hb0, hb1, hb2, hb3]

theorem svmState_writeU64_eq_storeBytes (s : SvmState) (addr v : UInt64) :
    (s.writeU64 addr v).mem = storeBytes s.mem addr .b8 v := by
  unfold SvmState.writeU64 SvmState.writeU32 SvmState.writeU16 SvmState.writeU8 storeBytes writeByte
  have h3 : (addr + 2) + 1 = addr + 3 := ui64_add_add_nat addr 2 1
  have h5 : (addr + 4) + 1 = addr + 5 := ui64_add_add_nat addr 4 1
  have h6 : (addr + 4) + 2 = addr + 6 := ui64_add_add_nat addr 4 2
  have h7 : ((addr + 4) + 2) + 1 = addr + 7 := by rw [h6]; exact ui64_add_add_nat addr 6 1
  rw [h3, h5, h7, h6]
  have hb0 : v.toUInt32.toUInt16.toUInt8 = v.toUInt8 := by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi]
  have hb1 : (v.toUInt32.toUInt16 >>> 8).toUInt8 = (v >>> 8).toUInt8 := by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [UInt16.toBitVec_shiftRight, UInt64.toBitVec_shiftRight,
      BitVec.getLsbD_ushiftRight, hi, show 8 + i < 16 by omega]
  have hb2 : (v.toUInt32 >>> 16).toUInt16.toUInt8 = (v >>> 16).toUInt8 := by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [UInt32.toBitVec_shiftRight, UInt64.toBitVec_shiftRight,
      BitVec.getLsbD_ushiftRight, hi, show 16 + i < 32 by omega]
  have hb3 : ((v.toUInt32 >>> 16).toUInt16 >>> 8).toUInt8 = (v >>> 24).toUInt8 := by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [UInt32.toBitVec_shiftRight, UInt16.toBitVec_shiftRight,
      UInt64.toBitVec_shiftRight, BitVec.getLsbD_ushiftRight,
      hi, show 8 + i < 16 by omega, show 24 + i < 32 by omega, show 16 + (8 + i) = 24 + i by omega]
  have hb4 : (v >>> 32).toUInt32.toUInt16.toUInt8 = (v >>> 32).toUInt8 := by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [UInt64.toBitVec_shiftRight, BitVec.getLsbD_ushiftRight, hi]
  have hb5 : ((v >>> 32).toUInt32.toUInt16 >>> 8).toUInt8 = (v >>> 40).toUInt8 := by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [UInt16.toBitVec_shiftRight, UInt64.toBitVec_shiftRight,
      BitVec.getLsbD_ushiftRight, hi, show 8 + i < 16 by omega, show 32 + (8 + i) = 40 + i by omega]
  have hb6 : ((v >>> 32).toUInt32 >>> 16).toUInt16.toUInt8 = (v >>> 48).toUInt8 := by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [UInt32.toBitVec_shiftRight, UInt64.toBitVec_shiftRight,
      BitVec.getLsbD_ushiftRight, hi, show 16 + i < 32 by omega, show 32 + (16 + i) = 48 + i by omega]
  have hb7 : (((v >>> 32).toUInt32 >>> 16).toUInt16 >>> 8).toUInt8 = (v >>> 56).toUInt8 := by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [UInt32.toBitVec_shiftRight, UInt16.toBitVec_shiftRight,
      UInt64.toBitVec_shiftRight, BitVec.getLsbD_ushiftRight,
      hi, show 8 + i < 16 by omega, show 16 + (8 + i) < 32 by omega, show 32 + (16 + (8 + i)) = 56 + i by omega]
  rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]

/-- Uniform `MemSize`-indexed load in `SolanaM` matching `rawLoadU8/U16/U32/U64`! -/
def solanaLoad (sz : MemSize) (addr : UInt64) : SolanaM UInt64 :=
  match sz with
  | .b1 => do let v ← rawLoadU8 addr; return v.toUInt64
  | .b2 => do let v ← rawLoadU16 addr; return v.toUInt64
  | .b4 => do let v ← rawLoadU32 addr; return v.toUInt64
  | .b8 => rawLoadU64 addr

/-- Uniform `MemSize`-indexed store in `SolanaM` matching `rawStoreU8/U16/U32/U64`! -/
def solanaStore (sz : MemSize) (addr val : UInt64) : SolanaM Unit :=
  match sz with
  | .b1 => rawStoreU8 addr val.toUInt8
  | .b2 => rawStoreU16 addr val.toUInt16
  | .b4 => rawStoreU32 addr val.toUInt32
  | .b8 => rawStoreU64 addr val

theorem solanaLoad_eq_loadBytes (sz : MemSize) (addr : UInt64) (s : SvmState) :
    solanaLoad sz addr s = .ok (loadBytes s.mem addr sz) s := by
  cases sz with
  | b1 => simp [solanaLoad, Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, rawLoadU8, svmState_readU8_eq_loadBytes]
  | b2 => simp [solanaLoad, Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, rawLoadU16, svmState_readU16_eq_loadBytes]
  | b4 => simp [solanaLoad, Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, rawLoadU32, svmState_readU32_eq_loadBytes]
  | b8 => simp [solanaLoad, rawLoadU64, svmState_readU64_eq_loadBytes]

theorem solanaStore_eq_storeBytes (sz : MemSize) (addr val : UInt64) (s : SvmState) :
    solanaStore sz addr val s = .ok () (SvmState.ofMemMeta (storeBytes s.mem addr sz val) s.toMeta) := by
  have hShr : ∀ (x : UInt64) (k : Nat), k < 64 → (x >>> UInt64.ofNat k).toNat = x.toNat / 2 ^ k := fun x k hk => by
    rw [UInt64.toNat_shiftRight]
    have hK : (UInt64.ofNat k).toNat % 64 = k := by change (k % 2 ^ 64) % 64 = k; omega
    rw [hK, Nat.shiftRight_eq_div_pow]
  cases sz with
  | b1 =>
    simp only [solanaStore, rawStoreU8, SvmStep.ok.injEq, true_and]
    have hV : val.toUInt8.toUInt64.toUInt8 = val.toUInt8 := by
      apply UInt8.toNat_inj.mp
      simp only [UInt64.toNat_toUInt8, UInt8.toNat_toUInt64, UInt64.toNat_toUInt8]
      have := val.toUInt8.toNat_lt; omega
    have hMem : (s.writeU8 addr val.toUInt8).mem = storeBytes s.mem addr .b1 val :=
      (svmState_writeU8_eq_storeBytes s addr val.toUInt8).trans (by unfold storeBytes; rw [hV])
    cases s
    simp only [SvmState.writeU8, SvmState.ofMemMeta, SvmState.toMeta, SvmState.mk.injEq, and_true] at hMem ⊢
    exact hMem
  | b2 =>
    simp only [solanaStore, rawStoreU16, SvmStep.ok.injEq, true_and]
    have hb0 : val.toUInt16.toUInt64.toUInt8 = val.toUInt8 := by
      apply UInt8.toNat_inj.mp
      simp only [UInt64.toNat_toUInt8, UInt16.toNat_toUInt64, UInt64.toNat_toUInt16]; omega
    have hb1 : (val.toUInt16.toUInt64 >>> 8).toUInt8 = (val >>> 8).toUInt8 := by
      apply UInt8.toNat_inj.mp
      have h8 : ∀ x : UInt64, (x >>> 8).toNat = x.toNat / 256 := fun x => hShr x 8 (by omega)
      rw [UInt64.toNat_toUInt8, UInt64.toNat_toUInt8, h8, h8]
      simp only [UInt16.toNat_toUInt64, UInt64.toNat_toUInt16]; omega
    have hMem : (s.writeU16 addr val.toUInt16).mem = storeBytes s.mem addr .b2 val :=
      (svmState_writeU16_eq_storeBytes s addr val.toUInt16).trans (by unfold storeBytes; rw [hb0, hb1])
    cases s
    simp only [SvmState.writeU16, SvmState.writeU8, SvmState.ofMemMeta, SvmState.toMeta, SvmState.mk.injEq, and_true] at hMem ⊢
    exact hMem
  | b4 =>
    simp only [solanaStore, rawStoreU32, SvmStep.ok.injEq, true_and]
    have hb0 : val.toUInt32.toUInt64.toUInt8 = val.toUInt8 := by
      apply UInt8.toNat_inj.mp
      simp only [UInt64.toNat_toUInt8, UInt32.toNat_toUInt64, UInt64.toNat_toUInt32]; omega
    have hb8 : (val.toUInt32.toUInt64 >>> 8).toUInt8 = (val >>> 8).toUInt8 := by
      apply UInt8.toNat_inj.mp
      have h8 : ∀ x : UInt64, (x >>> 8).toNat = x.toNat / 256 := fun x => hShr x 8 (by omega)
      rw [UInt64.toNat_toUInt8, UInt64.toNat_toUInt8, h8, h8]
      simp only [UInt32.toNat_toUInt64, UInt64.toNat_toUInt32]; omega
    have hb16 : (val.toUInt32.toUInt64 >>> 16).toUInt8 = (val >>> 16).toUInt8 := by
      apply UInt8.toNat_inj.mp
      have h16 : ∀ x : UInt64, (x >>> 16).toNat = x.toNat / 65536 := fun x => hShr x 16 (by omega)
      rw [UInt64.toNat_toUInt8, UInt64.toNat_toUInt8, h16, h16]
      simp only [UInt32.toNat_toUInt64, UInt64.toNat_toUInt32]; omega
    have hb24 : (val.toUInt32.toUInt64 >>> 24).toUInt8 = (val >>> 24).toUInt8 := by
      apply UInt8.toNat_inj.mp
      have h24 : ∀ x : UInt64, (x >>> 24).toNat = x.toNat / 16777216 := fun x => hShr x 24 (by omega)
      rw [UInt64.toNat_toUInt8, UInt64.toNat_toUInt8, h24, h24]
      simp only [UInt32.toNat_toUInt64, UInt64.toNat_toUInt32]; omega
    have hMem : (s.writeU32 addr val.toUInt32).mem = storeBytes s.mem addr .b4 val :=
      (svmState_writeU32_eq_storeBytes s addr val.toUInt32).trans (by unfold storeBytes; rw [hb0, hb8, hb16, hb24])
    cases s
    simp only [SvmState.writeU32, SvmState.writeU16, SvmState.writeU8, SvmState.ofMemMeta, SvmState.toMeta, SvmState.mk.injEq, and_true] at hMem ⊢
    exact hMem
  | b8 =>
    simp only [solanaStore, rawStoreU64, SvmStep.ok.injEq, true_and]
    have hMem := svmState_writeU64_eq_storeBytes s addr val
    cases s
    simp only [SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8,
      SvmState.ofMemMeta, SvmState.toMeta, SvmState.mk.injEq, and_true] at hMem ⊢
    exact hMem

/-- Monotonicity of `evalIRProgBlocks` (and `evalIRProgStmts`) in fuel: once a program halts in
    `fuel1` steps, it halts with the exact same `(retVal, mem, env)` for EVERY `fuel2 ≥ fuel1`! -/
theorem evalIRProgBlocks_fuel_mono {σ : Type} (prog : Program) (sys : IRSyscallSem σ) :
    ∀ (fuel1 fuel2 : Nat), fuel1 ≤ fuel2 →
      (∀ f bid irst env rv m' e',
        evalIRProgBlocks prog sys f fuel1 bid irst env = .halted rv m' e' →
        evalIRProgBlocks prog sys f fuel2 bid irst env = .halted rv m' e') ∧
      (∀ ss irst env irst' env',
        evalIRProgBlocks.evalIRProgStmts prog sys fuel1 ss irst env = some (irst', env') →
        evalIRProgBlocks.evalIRProgStmts prog sys fuel2 ss irst env = some (irst', env')) := by
  intro fuel1
  induction fuel1 with
  | zero =>
    intro fuel2 _
    constructor
    · intro f bid irst env rv m' e' h; simp [evalIRProgBlocks] at h
    · intro ss
      induction ss with
      | nil => intro irst env irst' env' h; simpa [evalIRProgBlocks.evalIRProgStmts] using h
      | cons s rest ihS =>
        intro irst env irst' env' h
        rw [evalIRProgStmts_cons_eq] at h ⊢
        cases s with
        | syscall dst? sym args =>
          dsimp only at h ⊢
          cases hC : sys.call sym (evalCallArgs irst args) irst.mem env with
          | none => rw [hC] at h; cases h
          | some res => rw [hC] at h; exact ihS _ _ _ _ h
        | call dst? fnLabel args =>
          dsimp only at h ⊢
          cases hH : findHelper? prog.helpers.toList fnLabel with
          | none => rw [hH] at h; cases h
          | some hf =>
            rw [hH] at h
            by_cases hEq : (args.size == hf.params.size) = true
            · simp only [hEq, ↓reduceIte, evalIRProgBlocks] at h; cases h
            · have hF : (args.size == hf.params.size) = false := Bool.eq_false_iff.mpr hEq
              simp only [hF, Bool.false_eq_true, ↓reduceIte] at h; cases h
        | _ =>
          dsimp only at h ⊢
          cases hE : evalIRStmt _ irst with
          | none => rw [hE] at h; cases h
          | some irst1 => rw [hE] at h; exact ihS irst1 env irst' env' h
  | succ k ih =>
    intro fuel2 hLe
    cases fuel2 with
    | zero => omega
    | succ m =>
      have hkm : k ≤ m := Nat.le_of_succ_le_succ hLe
      have hIH := ih m hkm
      have hBlocks : ∀ f bid irst env rv m' e',
          evalIRProgBlocks prog sys f (k + 1) bid irst env = .halted rv m' e' →
          evalIRProgBlocks prog sys f (m + 1) bid irst env = .halted rv m' e' := by
        intro f bid irst env rv m' e' h
        unfold evalIRProgBlocks at h ⊢
        cases hB : findBlock? f.blocks.toList bid with
        | none => rw [hB] at h; cases h
        | some blk =>
          rw [hB] at h; dsimp only at h ⊢
          cases hS : evalIRProgBlocks.evalIRProgStmts prog sys k blk.stmts.toList irst env with
          | none => rw [hS] at h; cases h
          | some res =>
            rw [hS] at h; rcases res with ⟨irst1, env1⟩
            rw [hIH.2 blk.stmts.toList irst env irst1 env1 hS]
            dsimp only at h ⊢
            cases hT : evalIRTerm blk.term irst1 with
            | ret v => rw [hT] at h; exact h
            | trap => rw [hT] at h; cases h
            | jump tgt args =>
              rw [hT] at h; dsimp only at h ⊢
              cases hTB : findBlock? f.blocks.toList tgt with
              | none => rw [hTB] at h; cases h
              | some tb =>
                rw [hTB] at h; dsimp only at h ⊢
                by_cases hSz : (args.size == tb.params.size) = true
                · simp only [hSz, ↓reduceIte] at h ⊢
                  exact hIH.1 f tgt (bindBlockParams tb.params args irst1) env1 rv m' e' h
                · have hF : (args.size == tb.params.size) = false := Bool.eq_false_iff.mpr hSz
                  simp only [hF, Bool.false_eq_true, ↓reduceIte] at h; cases h
      refine ⟨hBlocks, ?_⟩
      intro ss
      induction ss with
      | nil => intro irst env irst' env' h; simpa [evalIRProgBlocks.evalIRProgStmts] using h
      | cons s rest ihS =>
        intro irst env irst' env' h
        rw [evalIRProgStmts_cons_eq] at h ⊢
        cases s with
        | syscall dst? sym args =>
          dsimp only at h ⊢
          cases hC : sys.call sym (evalCallArgs irst args) irst.mem env with
          | none => rw [hC] at h; cases h
          | some res => rw [hC] at h; exact ihS _ _ _ _ h
        | call dst? fnLabel args =>
          dsimp only at h ⊢
          cases hH : findHelper? prog.helpers.toList fnLabel with
          | none => rw [hH] at h; cases h
          | some hf =>
            rw [hH] at h
            by_cases hEq : (args.size == hf.params.size) = true
            · simp only [hEq, ↓reduceIte] at h ⊢
              cases hCall : evalIRProgBlocks prog sys hf (k + 1) 0
                  (initFuncIRState hf (args.toList.map irst.vregs) irst.mem (irst.stackPtr + 4096)
                    irst.rodataBase irst.rodataBytes) env with
              | stuck => rw [hCall] at h; cases h
              | halted rv mc ec =>
                rw [hCall] at h
                rw [hBlocks hf 0 _ env rv mc ec hCall]
                exact ihS _ _ _ _ h
            · have hF : (args.size == hf.params.size) = false := Bool.eq_false_iff.mpr hEq
              simp only [hF, Bool.false_eq_true, ↓reduceIte] at h; cases h
        | _ =>
          dsimp only at h ⊢
          cases hE : evalIRStmt _ irst with
          | none => rw [hE] at h; cases h
          | some irst1 => rw [hE] at h; exact ihS irst1 env irst' env' h


end LeanSVM.Compiler.CompileProofs
