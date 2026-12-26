/-
  LeanSVM.SBPF.SyscallCost
  Per-symbol syscall compute-unit table (`syscallCuCost`) transcribed from Agave 4.3.2
  `SVMTransactionExecutionCost::default()` (`program-runtime/src/execution_budget.rs:208-260`)
  and the `consume_checked` call sites in `syscalls/src/{lib,logging,mem_ops,sysvar}.rs` and
  `program-runtime/src/cpi.rs` (issue #92). `V3Machine.v3CallSyscall` charges this amount
  before running the syscall.

  Modelling notes:
  - Agave charges several syscalls incrementally (hash slices, `try_find` bumps, CPI
    translation). The table returns the total, so success and consumed CU agree with Agave,
    and a run that would exhaust the meter part-way is reported as out of compute up front.
  - Agave arithmetic is saturating `u64`. The table is in `Nat`, which agrees whenever the
    remaining budget fits in `u64`.
  - Callee-side CPI consumption (callee instructions, and the `data.len() / 250` charge for
    executable callee accounts) is not derivable from `Host.cpiHandler`, so it is supplied by
    a `CalleeCuOracle`.
-/
import LeanSVM.Compiler.CompileProofs
import LeanSVM.Verify.Hygiene

set_option autoImplicit false

namespace LeanSVM.SBPF.SyscallCost

open LeanSVM LeanSVM.Compiler.CompileProofs

/-! ### 1. `SVMTransactionExecutionCost::default()` constants -/

/-- `syscall_base_cost` (`execution_budget.rs:219`). -/
abbrev SYSCALL_BASE_COST : Nat := 100
/-- `log_64_units` (`execution_budget.rs:210`). -/
abbrev LOG_64_UNITS : Nat := 100
/-- `log_pubkey_units` (`execution_budget.rs:215`). -/
abbrev LOG_PUBKEY_UNITS : Nat := 100
/-- `create_program_address_units` (`execution_budget.rs:211`). -/
abbrev CREATE_PROGRAM_ADDRESS_UNITS : Nat := 1500
/-- `invoke_units = DEFAULT_INVOCATION_COST` (`execution_budget.rs:21,212`). -/
abbrev INVOKE_UNITS : Nat := 946
/-- `sha256_base_cost` (`execution_budget.rs:213`), shared by keccak256 and blake3. -/
abbrev SHA256_BASE_COST : Nat := 85
/-- `sha256_byte_cost` (`execution_budget.rs:214`), applied to `len / 2`. -/
abbrev SHA256_BYTE_COST : Nat := 1
/-- `sha256_max_slices`: more slices fail with `TooManySlices` before any charge. -/
abbrev SHA256_MAX_SLICES : Nat := 20000
/-- `cpi_bytes_per_unit` (`execution_budget.rs:216`). -/
abbrev CPI_BYTES_PER_UNIT : Nat := 250
/-- `sysvar_base_cost` (`execution_budget.rs:217`). -/
abbrev SYSVAR_BASE_COST : Nat := 100
/-- `secp256k1_recover_cost` (`execution_budget.rs:218`). -/
abbrev SECP256K1_RECOVER_COST : Nat := 25000
/-- `mem_op_base_cost` (`execution_budget.rs:233`). -/
abbrev MEM_OP_BASE_COST : Nat := 10
/-- `size_of::<AccountMeta>()` used by `translate_instruction_c` (`cpi.rs:699-704`). -/
abbrev ACCOUNT_META_BYTES : Nat := 34
/-- `ACCOUNT_INFO_BYTE_SIZE` (`cpi.rs:68`). -/
abbrev ACCOUNT_INFO_BYTES : Nat := 80

/-- The five syscall argument registers `r1..r5`. -/
abbrev SyscallArgs := UInt64 × UInt64 × UInt64 × UInt64 × UInt64

/-- Callee-side CU of one CPI: the callee's own consumption plus Agave's `data.len() / 250`
    charge for executable callee accounts (`cpi.rs:1014-1019`). -/
abbrev CalleeCuOracle := (UInt64 → UInt8) → CpiInvocation → Nat

/-! ### 2. Data-dependent cost terms -/

/-- `mem_op_consume` (`mem_ops.rs:3-9`): `max(mem_op_base_cost, n / cpi_bytes_per_unit)`. -/
def memOpCu (n : UInt64) : Nat := max MEM_OP_BASE_COST (n.toNat / CPI_BYTES_PER_UNIT)

/-- Lengths of `n` consecutive 16-byte `(ptr : u64, len : u64)` slice descriptors at `ptr`. -/
def sliceLens (mem : UInt64 → UInt8) (ptr : UInt64) : Nat → List Nat
  | 0 => []
  | k + 1 => (memReadU64 mem (ptr + 8)).toNat :: sliceLens mem (ptr + 16) k

/-- Per-slice hash charge (`lib.rs:2767-2775`): `max(mem_op_base_cost, byte_cost * (len / 2))`. -/
def hashSliceCu (len : Nat) : Nat := max MEM_OP_BASE_COST (SHA256_BYTE_COST * (len / 2))

/-- `sol_sha256` / `sol_keccak256` / `sol_blake3` (`lib.rs:2729-2777`): `TooManySlices` precedes
    every charge, otherwise the base cost plus one `hashSliceCu` per slice. -/
def hashCu (mem : UInt64 → UInt8) (valsPtr valsLen : UInt64) : Nat :=
  if valsLen.toNat > SHA256_MAX_SLICES then 0
  else SHA256_BASE_COST + ((sliceLens mem valsPtr valsLen.toNat).map hashSliceCu).sum

/-- `sol_log_data` (`logging.rs:122-140`): base, then base per field, then total field bytes. -/
def logDataCu (mem : UInt64 → UInt8) (ptr n : UInt64) : Nat :=
  SYSCALL_BASE_COST + SYSCALL_BASE_COST * n.toNat + (sliceLens mem ptr n.toNat).sum

/-- `sol_get_return_data` (`lib.rs:1974-1983`): base, plus `(n + 32) / 250` when the copied
    length `n = min(len, return_data.len())` is non-zero. -/
def getReturnDataCu (host : SvmMeta) (len : UInt64) : Nat :=
  let n := min len.toNat host.returnData.length
  SYSCALL_BASE_COST + (if n == 0 then 0 else (n + 32) / CPI_BYTES_PER_UNIT)

/-- `sol_try_find_program_address` (`lib.rs:870-912`): one `create_program_address_units` on
    entry and one more after every failed bump, so `1500 * (256 - bump)` on success and
    `1500 * 256` when no bump in `255..1` works (which includes the 16-seed case, where every
    attempt exceeds `MAX_SEEDS`). Input-validation failures abort after the entry charge. -/
def tryFindCu (mem : UInt64 → UInt8) (host : SvmMeta) (seedsPtr seedsLen programIdPtr : UInt64) : Nat :=
  let s := SvmState.ofMemMeta mem host
  if programIdPtr == 0 || seedsLen > MAX_PDA_SEEDS ||
     (seedsLen != 0 && (seedsPtr == 0 || seedsPtr.toNat % 8 != 0)) then
    CREATE_PROGRAM_ADDRESS_UNITS
  else
    match decodeSignerSeedGroup s.mem seedsPtr seedsLen.toNat with
    | none => CREATE_PROGRAM_ADDRESS_UNITS
    | some seedBytes =>
      if seedsLen == MAX_PDA_SEEDS then CREATE_PROGRAM_ADDRESS_UNITS * 256
      else
        match tryFindPda seedBytes (s.readBytes programIdPtr 32) with
        | some (_, bump) => CREATE_PROGRAM_ADDRESS_UNITS * (256 - bump.toNat)
        | none => CREATE_PROGRAM_ADDRESS_UNITS * 256

/-- `sol_invoke_signed_c` (`cpi.rs:785-786, 694-711, 933-938, 1052-1057`): `invoke_units`, then
    instruction data and account-meta bytes, then account-info bytes, then the data length of
    every distinct non-executable instruction account, each divided by `cpi_bytes_per_unit`,
    plus the callee-side CU from `calleeCu`. -/
def cpiCu (calleeCu : CalleeCuOracle) (mem : UInt64 → UInt8) (host : SvmMeta) (a : SyscallArgs) : Nat :=
  let s := SvmState.ofMemMeta mem host
  let inv := decodeCpiInvocation s.mem a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2
    s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
    s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch s.unixTimestamp s.rent
    s.callerSlots
  INVOKE_UNITS + inv.dataLen.toNat / CPI_BYTES_PER_UNIT +
    inv.metasLen.toNat * ACCOUNT_META_BYTES / CPI_BYTES_PER_UNIT +
    a.2.2.1.toNat * ACCOUNT_INFO_BYTES / CPI_BYTES_PER_UNIT +
    ((cpiActiveInfos s.mem inv).map (fun i => i.dataLen.toNat / CPI_BYTES_PER_UNIT)).sum +
    calleeCu s.mem inv

/-! ### 3. The per-symbol table -/

/-- Compute units Agave charges for syscall `sym` called with `a` in memory `mem` and host
    state `host`. Sysvar getters cost `sysvar_base_cost + size_of::<T>()` (`sysvar.rs:11-16`):
    `Clock` and `EpochSchedule` are 40 bytes, `Rent` 24, `Fees` and `LastRestartSlot` 8, and
    `EpochRewards` 96. `abort` charges nothing and `sol_panic_` charges its message length
    (`lib.rs:729, 745`). `sol_invoke_signed_rust` is charged only the `invoke_units` entry
    fee, because its Rust-ABI layout is not decoded by this model (the machine faults on it).
    Any other symbol is charged `syscall_base_cost`. -/
def syscallCuCost (calleeCu : CalleeCuOracle) (sym : String) (a : SyscallArgs)
    (mem : UInt64 → UInt8) (host : SvmMeta) : Nat :=
  match sym with
  | "sol_log_" => max SYSCALL_BASE_COST a.2.1.toNat
  | "sol_log_64_" => LOG_64_UNITS
  | "sol_log_compute_units_" => SYSCALL_BASE_COST
  | "sol_log_pubkey" => LOG_PUBKEY_UNITS
  | "sol_log_data" => logDataCu mem a.1 a.2.1
  | "sol_memcpy_" => memOpCu a.2.2.1
  | "sol_memmove_" => memOpCu a.2.2.1
  | "sol_memcmp_" => memOpCu a.2.2.1
  | "sol_memset_" => memOpCu a.2.2.1
  | "sol_sha256" => hashCu mem a.1 a.2.1
  | "sol_keccak256" => hashCu mem a.1 a.2.1
  | "sol_blake3" => hashCu mem a.1 a.2.1
  | "sol_secp256k1_recover" => SECP256K1_RECOVER_COST
  | "sol_get_clock_sysvar" => SYSVAR_BASE_COST + 40
  | "sol_get_epoch_schedule_sysvar" => SYSVAR_BASE_COST + 40
  | "sol_get_rent_sysvar" => SYSVAR_BASE_COST + 24
  | "sol_get_fees_sysvar" => SYSVAR_BASE_COST + 8
  | "sol_get_last_restart_slot" => SYSVAR_BASE_COST + 8
  | "sol_get_epoch_rewards_sysvar" => SYSVAR_BASE_COST + 96
  | "sol_set_return_data" => a.2.1.toNat / CPI_BYTES_PER_UNIT + SYSCALL_BASE_COST
  | "sol_get_return_data" => getReturnDataCu host a.2.1
  | "sol_create_program_address" => CREATE_PROGRAM_ADDRESS_UNITS
  | "sol_try_find_program_address" => tryFindCu mem host a.1 a.2.1 a.2.2.1
  | "sol_invoke_signed_c" => cpiCu calleeCu mem host a
  | "sol_invoke_signed_rust" => INVOKE_UNITS
  | "abort" => 0
  | "sol_panic_" => a.2.1.toNat
  | _ => SYSCALL_BASE_COST

/-! ### 4. Table facts -/

theorem memOpCu_ge (n : UInt64) : MEM_OP_BASE_COST ≤ memOpCu n := Nat.le_max_left _ _

theorem memOpCu_small (n : UInt64) (h : n.toNat < 2750) : memOpCu n = 10 := by
  simp only [memOpCu, MEM_OP_BASE_COST, CPI_BYTES_PER_UNIT]
  omega

theorem hashSliceCu_ge (len : Nat) : MEM_OP_BASE_COST ≤ hashSliceCu len := Nat.le_max_left _ _

theorem hashCu_empty (mem : UInt64 → UInt8) (p : UInt64) : hashCu mem p 0 = 85 := rfl

/-- Every CPI costs at least the `invoke_units` entry fee. -/
theorem cpiCu_ge_invoke (calleeCu : CalleeCuOracle) (mem : UInt64 → UInt8) (host : SvmMeta)
    (a : SyscallArgs) : 946 ≤ cpiCu calleeCu mem host a := by
  simp only [cpiCu, INVOKE_UNITS, CPI_BYTES_PER_UNIT, ACCOUNT_META_BYTES, ACCOUNT_INFO_BYTES]
  omega

/-- The flat rows of the table, for every argument tuple, memory and host. -/
theorem syscallCuCost_flat (c : CalleeCuOracle) (a : SyscallArgs) (m : UInt64 → UInt8) (h : SvmMeta) :
    syscallCuCost c "sol_log_64_" a m h = 100 ∧
    syscallCuCost c "sol_log_compute_units_" a m h = 100 ∧
    syscallCuCost c "sol_log_pubkey" a m h = 100 ∧
    syscallCuCost c "sol_secp256k1_recover" a m h = 25000 ∧
    syscallCuCost c "sol_get_clock_sysvar" a m h = 140 ∧
    syscallCuCost c "sol_get_epoch_schedule_sysvar" a m h = 140 ∧
    syscallCuCost c "sol_get_rent_sysvar" a m h = 124 ∧
    syscallCuCost c "sol_get_fees_sysvar" a m h = 108 ∧
    syscallCuCost c "sol_get_last_restart_slot" a m h = 108 ∧
    syscallCuCost c "sol_get_epoch_rewards_sysvar" a m h = 196 ∧
    syscallCuCost c "sol_create_program_address" a m h = 1500 ∧
    syscallCuCost c "sol_invoke_signed_rust" a m h = 946 ∧
    syscallCuCost c "abort" a m h = 0 ∧
    syscallCuCost c "sol_remaining_compute_units" a m h = 100 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The data-dependent rows of the table unfold to the Agave formulas. -/
theorem syscallCuCost_formulas (c : CalleeCuOracle) (a : SyscallArgs) (m : UInt64 → UInt8)
    (h : SvmMeta) :
    syscallCuCost c "sol_log_" a m h = max 100 a.2.1.toNat ∧
    syscallCuCost c "sol_log_data" a m h = logDataCu m a.1 a.2.1 ∧
    syscallCuCost c "sol_memcpy_" a m h = max 10 (a.2.2.1.toNat / 250) ∧
    syscallCuCost c "sol_memmove_" a m h = max 10 (a.2.2.1.toNat / 250) ∧
    syscallCuCost c "sol_memcmp_" a m h = max 10 (a.2.2.1.toNat / 250) ∧
    syscallCuCost c "sol_memset_" a m h = max 10 (a.2.2.1.toNat / 250) ∧
    syscallCuCost c "sol_sha256" a m h = hashCu m a.1 a.2.1 ∧
    syscallCuCost c "sol_keccak256" a m h = hashCu m a.1 a.2.1 ∧
    syscallCuCost c "sol_blake3" a m h = hashCu m a.1 a.2.1 ∧
    syscallCuCost c "sol_set_return_data" a m h = a.2.1.toNat / 250 + 100 ∧
    syscallCuCost c "sol_get_return_data" a m h = getReturnDataCu h a.2.1 ∧
    syscallCuCost c "sol_try_find_program_address" a m h = tryFindCu m h a.1 a.2.1 a.2.2.1 ∧
    syscallCuCost c "sol_invoke_signed_c" a m h = cpiCu c m h a ∧
    syscallCuCost c "sol_panic_" a m h = a.2.1.toNat :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Three slices of 0, 19 and 100 bytes hash for `85 + 10 + 10 + 50 = 155` CU. -/
theorem hashCu_three_slices :
    85 + ([0, 19, 100].map hashSliceCu).sum = 155 := by decide

end LeanSVM.SBPF.SyscallCost

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM
  (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.SBPF.SyscallCost.")
