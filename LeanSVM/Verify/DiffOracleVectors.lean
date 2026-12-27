/-
  LeanSVM.Verify.DiffOracleVectors
  Kernel-checked branch-exhaustive self-test vectors for `LeanSVM.Verify.DiffOracle` (`lean-svm#82` Tier 1),
  split by category so each category is its own `decide +kernel` proof (`lean-svm#89` #19d):
  1. `sbpfAluVectors`: ALU64/ALU32 wrap, sign/zero extension, shift masking, endian, runtime `DivideByZero`.
  2. `sbpfVerifierVectors`: every `RequisiteVerifier` rejection class except `TruncatedInstruction`.
  3. `sbpfBranchMemVectors`: JMP/JMP32 (imm and reg) taken and fallthrough, calls, call depth, region faults,
     CU exhaustion.
  4. `sbpfSyscallCuVectors`: per-symbol syscall charges and `ComputationalBudgetExceeded`.
  5. `runtimeCpiPrivVectors` / `runtimeCpiDiffVectors` / `runtimeCpiDepthVectors`: `cpiPrivilegesValid`,
     `cpiDirectDiffValid`, and the `depthCpiFullHandler` nested-CPI depth budget.
  6. `runtimeRentVectors`: every disjunct and conjunct of `rentStateTransitionValid`.
  7. `runtimeTxnVectors`: `executeChainTxn` commit, revert, and read-only isolation.
  Every expectation is derived by hand from the model's definitions and then checked by the kernel.
  `writeRoMem_eq_ref` proves the `writeRoMem` overlay equal to its closure-per-byte reference semantics.
-/
import LeanSVM.Verify.DiffOracle

set_option autoImplicit false

namespace LeanSVM.Verify.DiffOracle

open Lean LeanSVM LeanSVM.SBPF LeanSVM.SBPF.RawBytes LeanSVM.SBPF.V3Decode LeanSVM.Verify.CalleeLinkDepth

/-! ### 1. Vector Builders -/

/-- A named request with the exact predicate its oracle result must satisfy. -/
abbrev Vec := String × OracleReq × (OracleRes → Bool)

private def sbpfExit : ByteArray := rawWordBytes 0x95 0 0 0 0
private def w (o d s : UInt8) (off : Int16) (imm : UInt32) : ByteArray := rawWordBytes o d s off imm
private def mov (d : UInt8) (imm : UInt32) : ByteArray := w (alu64ImmOpc .mov) d 0 0 imm
private def lddw (d : UInt8) (lo hi : UInt32) : ByteArray := pushRawInsn (w 0x18 d 0 0 lo) 0 0 0 0 hi
private def sys (sym : String) : ByteArray := w 0x85 0 0 0 (hashSyscallName sym)
private def neg1 : UInt32 := 0xffffffff
private def neg8 : UInt32 := 0xfffffff8

private def sbpfExactRegs (v vm : String) (pc cu r0 : Nat) (expRegs : List (Nat × UInt64))
    (r : OracleRes) : Bool :=
  match r.sbpf? with
  | none => false
  | some s =>
    r.kind == "sbpf" && r.ok == (v == "ok" && vm == "halted") && r.verdict == s!"{v}/{vm}" &&
      r.numVal == r0 && s.verifyTag == v && s.vmTag == vm && s.pc == pc && s.cuUsed == cu &&
      s.r0.toNat == r0 && (expRegs.isEmpty || s.regs == expRegs)

private def sbpfExact (v vm : String) (pc cu r0 : Nat) (r : OracleRes) : Bool :=
  sbpfExactRegs v vm pc cu r0 [] r

private def worldExact (k : String) (ok : Bool) (v : String) (n aux : Nat) (r : OracleRes) : Bool :=
  r.kind == k && r.ok == ok && r.verdict == v && r.numVal == n && r.auxVal == aux && r.sbpf?.isNone

/-- A verified program that halts at slot `pc` after `cu` compute units with `r0`. -/
private def halts (nm : String) (b : ByteArray) (pc cu r0 : Nat) (regs : List (Nat × UInt64) := [])
    (budget : Nat := 200) (rodata : ByteArray := ByteArray.empty) : Vec :=
  (nm, .sbpf { bytes := b, initRegs := regs, cuBudget := budget, rodata }, sbpfExact "ok" "halted" pc cu r0)

/-- A verified program that faults with `fault` at slot `pc` after `cu` compute units with `r0`. -/
private def faults (nm : String) (b : ByteArray) (fault : String) (pc cu r0 : Nat)
    (regs : List (Nat × UInt64) := []) (budget : Nat := 200) (rodata : ByteArray := ByteArray.empty) : Vec :=
  (nm, .sbpf { bytes := b, initRegs := regs, cuBudget := budget, rodata }, sbpfExact "ok" s!"fault:{fault}" pc cu r0)

private def verr (nm : String) (b : ByteArray) (tag : String) : Vec :=
  (nm, .sbpf { bytes := b, runOnVerify := false }, sbpfExact s!"err:{tag}" "skipped" 0 0 0)

/-- `[mov r1 a][jcc r1 … +2][mov r0 99][exit][mov r0 7][exit]`: `r0 = 7` at slot 5 iff the branch is taken. -/
private def branch (nm : String) (a : UInt32) (jcc : ByteArray) (taken : Bool) : Vec :=
  halts nm (mov 1 a ++ jcc ++ mov 0 99 ++ sbpfExit ++ mov 0 7 ++ sbpfExit)
    (if taken then 5 else 3) 4 (if taken then 7 else 99)

/-- `[jcc32 r1 r2 +2][mov r0 99][exit][mov r0 7][exit]` from preset `r1`/`r2`: `r0 = 7` at slot 4 iff taken. -/
private def branch32Reg (nm : String) (c : JmpCond) (r1 r2 : UInt64) (taken : Bool) : Vec :=
  halts nm (w (jmp32RegOpc c) 1 2 2 0 ++ mov 0 99 ++ sbpfExit ++ mov 0 7 ++ sbpfExit)
    (if taken then 4 else 2) 3 (if taken then 7 else 99) (regs := [(1, r1), (2, r2)])

/-- The CPI passes `seedsLen` (default: all of `seeds`) signer-seed groups at `seedsPtr`. -/
private def priv (nm : String) (slots : List PrivSlotSpec) (metas : List (Nat × Bool × Bool)) (ok : Bool)
    (slotTable : Bool := false) (seeds : List ByteArray := []) (seedsPtr : UInt64 := seedGroupsPtr)
    (seedsLen : Option UInt64 := none) : Vec :=
  (nm, .priv { callerSlots := slots, calleeMetas := metas, slotTable, seedGroups := seeds, seedsPtr,
               seedsLen := seedsLen.getD (UInt64.ofNat seeds.length) },
    worldExact "priv" ok (if ok then "ok" else "err:PrivilegeEscalation") 0 0)

private def diff (nm : String) (r : DiffReq) (ok : Bool) : Vec :=
  (nm, .diff r, worldExact "diff" ok (if ok then "ok" else "err:AccountDiffRejected") 0 0)

private def depth (nm : String) (budget hops : Nat) (verdict : String) (leafFails : Bool := false) : Vec :=
  (nm, .depth { budget, hops, leafFails }, worldExact "depth" (verdict == "ok") verdict hops 0)

private def rent (nm : String) (pre : UInt64) (preLen : Nat) (post : UInt64) (postLen : Nat) (ok : Bool)
    (minBal : Nat) (postOwnerSeed : Nat := 1) (rate : UInt64 := 3480) : Vec :=
  (nm, .rent { lamportsPerByteYear := rate, preLamports := pre, preDataLen := preLen, postLamports := post,
               postDataLen := postLen, postOwnerSeed },
    worldExact "rent" ok (if ok then "ok" else "err:InsufficientFundsForRent") minBal 0)

/-- Account 0 starts with `100` lamports and one zero data byte. `postLam`/`postByte` are its committed state. -/
private def txn (nm : String) (writable : Bool) (action : TxnAction) (ok : Bool) (postLam : Nat)
    (postByte : Nat := 0) : Vec :=
  (nm, .txn { acct0Lam := 100, acct0Writable := writable, acct0Signer := false, action },
    worldExact "txn" ok (if ok then "committed" else "reverted") postLam postByte)

private def sW : PrivSlotSpec := { keySeed := 1, isSigner := true, isWritable := true }
private def sRo : PrivSlotSpec := { keySeed := 1, isSigner := true, isWritable := false }
private def wRo : PrivSlotSpec := { keySeed := 1, isSigner := false, isWritable := true }
private def exe : PrivSlotSpec := { keySeed := 1, isSigner := false, isWritable := true, isExecutable := true }
private def ro2 : PrivSlotSpec := { keySeed := 2, isSigner := false, isWritable := false }
/-- Single-byte signer seeds for caller program `99`: `[3]` and `[5]` derive off-curve PDAs, `[0]` an
    on-curve digest that `create_program_address` rejects. `pda3` is the non-signer slot keyed by PDA `[3]`. -/
private def seed (b : UInt8) : ByteArray := ByteArray.mk #[b]
private def pda3 : PrivSlotSpec := { keySeed := 3, isSigner := false, isWritable := true, pdaSeed := seed 3 }

/-! ### 2. sBPF ALU64 / ALU32 / Shift / Endian / Runtime Division -/

def sbpfAluVectors : List Vec := [
  halts "s1_alu64_exit" (mov 0 42 ++ sbpfExit) 1 2 42,
  halts "s2_alu32_zext" (mov 1 neg1 ++ w (alu32ImmOpc .and) 1 0 0 neg1 ++ w (alu64RegOpc .mov) 0 1 0 0 ++ sbpfExit)
    3 4 0xffffffff,
  halts "s3_lddw_imm64" (lddw 0 0x55667788 0x11223344 ++ sbpfExit) 2 2 0x1122334455667788,
  halts "s6_endian_be32_le16" (mov 1 0x12345678 ++ w beOpc 1 0 0 32 ++ w leOpc 1 0 0 16 ++
    w (alu64RegOpc .mov) 0 1 0 0 ++ sbpfExit) 4 5 0x3412,
  halts "s7_neg32_zext" (lddw 1 9 1 ++ w neg32Opc 1 0 0 0 ++ w (alu64RegOpc .mov) 0 1 0 0 ++ sbpfExit)
    4 4 0xfffffff7,
  halts "a1_add64_wraps" (mov 0 neg1 ++ w (alu64ImmOpc .add) 0 0 0 2 ++ sbpfExit) 2 3 1,
  halts "a2_mul64_wraps" (mov 0 neg1 ++ w (alu64ImmOpc .mul) 0 0 0 3 ++ sbpfExit) 2 3 0xfffffffffffffffd,
  halts "a3_sub64_reg_borrows" (mov 0 1 ++ mov 1 2 ++ w (alu64RegOpc .sub) 0 1 0 0 ++ sbpfExit)
    3 4 0xffffffffffffffff,
  halts "a4_or_xor_and64" (mov 0 0xf0 ++ w (alu64ImmOpc .or) 0 0 0 0x0f ++ w (alu64ImmOpc .xor) 0 0 0 0xaa ++
    w (alu64ImmOpc .and) 0 0 0 0x0f ++ sbpfExit) 4 5 5,
  halts "a5_neg64" (mov 0 5 ++ w neg64Opc 0 0 0 0 ++ sbpfExit) 2 3 0xfffffffffffffffb,
  halts "a6_lsh64_by_63" (mov 0 1 ++ w (alu64ImmOpc .lsh) 0 0 0 63 ++ sbpfExit) 2 3 0x8000000000000000,
  halts "a7_rsh64_reg_masks_count_to_6_bits" (mov 0 neg1 ++ mov 1 65 ++ w (alu64RegOpc .rsh) 0 1 0 0 ++ sbpfExit)
    3 4 0x7fffffffffffffff,
  halts "a8_arsh64_keeps_sign" (mov 0 neg8 ++ w (alu64ImmOpc .arsh) 0 0 0 1 ++ sbpfExit) 2 3 0xfffffffffffffffc,
  halts "a9_add32_sign_extends" (mov 0 0x7fffffff ++ w (alu32ImmOpc .add) 0 0 0 1 ++ sbpfExit)
    2 3 0xffffffff80000000,
  halts "a10_sub32_sign_extends" (mov 0 0 ++ w (alu32ImmOpc .sub) 0 0 0 1 ++ sbpfExit) 2 3 0xffffffffffffffff,
  halts "a11_mul32_sign_extends" (mov 0 0x40000000 ++ w (alu32ImmOpc .mul) 0 0 0 2 ++ sbpfExit)
    2 3 0xffffffff80000000,
  halts "a12_mov32_zero_extends" (w (alu32ImmOpc .mov) 0 0 0 neg1 ++ sbpfExit) 1 2 0xffffffff,
  halts "a13_lsh32_by_31_zero_extends" (mov 0 1 ++ w (alu32ImmOpc .lsh) 0 0 0 31 ++ sbpfExit) 2 3 0x80000000,
  halts "a14_arsh32_zero_extends" (mov 0 neg8 ++ w (alu32ImmOpc .arsh) 0 0 0 1 ++ sbpfExit) 2 3 0xfffffffc,
  halts "a15_rsh32_reg_masks_count_to_5_bits" (mov 0 neg1 ++ mov 1 33 ++ w (alu32RegOpc .rsh) 0 1 0 0 ++ sbpfExit)
    3 4 0x7fffffff,
  halts "a16_div64_reg" (mov 0 100 ++ mov 1 7 ++ w (alu64RegOpc .div) 0 1 0 0 ++ sbpfExit) 3 4 14,
  halts "a17_mod64_reg" (mov 0 100 ++ mov 1 7 ++ w (alu64RegOpc .mod) 0 1 0 0 ++ sbpfExit) 3 4 2,
  halts "a18_div32_truncates_dividend" (lddw 0 9 1 ++ w (alu32ImmOpc .div) 0 0 0 2 ++ sbpfExit) 3 3 4,
  halts "a19_div64_divisor_above_32_bits" (w (alu64RegOpc .div) 0 1 0 0 ++ sbpfExit) 1 2 2
    (regs := [(0, 0x200000000), (1, 0x100000000)]),
  faults "a20_div64_reg_by_zero" (mov 0 5 ++ w (alu64RegOpc .div) 0 1 0 0 ++ sbpfExit) "DivideByZero" 1 2 5,
  faults "a21_mod64_reg_by_zero" (mov 0 5 ++ w (alu64RegOpc .mod) 0 1 0 0 ++ sbpfExit) "DivideByZero" 1 2 5,
  faults "a22_div32_divisor_low_32_bits_zero" (w (alu32RegOpc .div) 0 1 0 0 ++ sbpfExit) "DivideByZero" 0 1 9
    (regs := [(0, 9), (1, 0x100000000)]),
  faults "a23_mod32_divisor_low_32_bits_zero" (w (alu32RegOpc .mod) 0 1 0 0 ++ sbpfExit) "DivideByZero" 0 1 9
    (regs := [(0, 9), (1, 0x100000000)]),
  halts "a24_be64_swaps" (mov 0 0x01020304 ++ w beOpc 0 0 0 64 ++ sbpfExit) 2 3 0x0403020100000000,
  halts "a25_le32_truncates" (mov 0 neg1 ++ w leOpc 0 0 0 32 ++ sbpfExit) 2 3 0xffffffff,
  ("a26_verifier_rejected_div_imm_zero_still_traps_in_vm",
    .sbpf { bytes := mov 0 5 ++ w (alu64ImmOpc .div) 0 0 0 0 ++ sbpfExit },
    sbpfExact "err:DivisionByZero" "fault:DivideByZero" 1 2 5),
  halts "a27_be16_swaps_and_truncates" (lddw 0 0x55667788 0x11223344 ++ w beOpc 0 0 0 16 ++ sbpfExit) 3 3 0x8877,
  halts "a28_le64_preserves" (lddw 0 0x55667788 0x11223344 ++ w leOpc 0 0 0 64 ++ sbpfExit) 3 3 0x1122334455667788,
  halts "a29_le16_truncates_high_bits" (lddw 0 0x55667788 0x11223344 ++ w leOpc 0 0 0 16 ++ sbpfExit) 3 3 0x7788,
  halts "a30_be32_truncates_high_bits" (lddw 0 0x55667788 0x11223344 ++ w beOpc 0 0 0 32 ++ sbpfExit)
    3 3 0x88776655,
  halts "a31_neg32_zero_clears_high_bits" (lddw 0 0 1 ++ w neg32Opc 0 0 0 0 ++ sbpfExit) 3 3 0,
  halts "a32_neg32_min_i32_zext" (mov 0 0x80000000 ++ w neg32Opc 0 0 0 0 ++ sbpfExit) 2 3 0x80000000,
  ("a33_verifier_rejected_endian_invalid_size_traps_in_vm",
    .sbpf { bytes := mov 0 5 ++ w leOpc 0 0 0 24 ++ sbpfExit },
    sbpfExact "err:InvalidEndianSize" "fault:DecodeError(InvalidEndianSize)" 1 2 5) ]

/-! ### 3. `RequisiteVerifier` Rejections -/

def sbpfVerifierVectors : List Vec := [
  verr "v1_empty" ByteArray.empty "EmptyProgram",
  verr "v2_unaligned" (ByteArray.mk #[1, 2, 3]) "UnalignedProgramLength",
  verr "v3_invalid_reg" (w (alu64RegOpc .add) 1 11 0 0 ++ sbpfExit) "InvalidRegister",
  verr "v4_write_r10_alu" (mov 10 5 ++ sbpfExit) "CannotWriteR10",
  verr "v5_write_r10_exit" (w 0x95 10 0 0 0) "CannotWriteR10",
  verr "v6_div_zero_static" (w (alu64ImmOpc .div) 1 0 0 0 ++ sbpfExit) "DivisionByZero",
  verr "v7_shift_oob" (w (alu32ImmOpc .lsh) 1 0 0 32 ++ sbpfExit) "InvalidShiftImmediate",
  verr "v8_jump_oob" (w 0x05 0 0 4 0 ++ sbpfExit) "JumpOutOfBounds",
  verr "v9_jump_mid_lddw" (lddw 1 1 2 ++ w (jmp32ImmOpc .eq) 1 0 (-2) 0 ++ sbpfExit) "JumpToMiddleOfLddw",
  verr "v10_trunc_lddw" (w 0x18 1 0 0 42) "TruncatedLddw",
  verr "v11_bad_lddw2" (pushRawInsn (w 0x18 1 0 0 42) 0x95 0 0 0 0 ++ sbpfExit) "InvalidLddwSecondSlot",
  verr "v12_unknown_opc_falloff" (w 0xFF 0 0 0 0 ++ sbpfExit) "UnknownOpcode",
  verr "v13_falloff" (mov 0 1) "CannotFallOffEnd",
  verr "v14_lsh64_imm_64" (w (alu64ImmOpc .lsh) 1 0 0 64 ++ sbpfExit) "InvalidShiftImmediate",
  verr "v15_rsh64_imm_negative" (w (alu64ImmOpc .rsh) 1 0 0 neg1 ++ sbpfExit) "InvalidShiftImmediate",
  verr "v16_arsh32_imm_32" (w (alu32ImmOpc .arsh) 1 0 0 32 ++ sbpfExit) "InvalidShiftImmediate",
  verr "v17_mod32_imm_zero" (w (alu32ImmOpc .mod) 1 0 0 0 ++ sbpfExit) "DivisionByZero",
  verr "v18_ldx_into_r10" (w (ldxOpc .b8) 10 1 0 0 ++ sbpfExit) "CannotWriteR10",
  verr "v19_stx_src_r11" (w (stxOpc .b8) 1 11 0 0 ++ sbpfExit) "InvalidRegister",
  verr "v20_call_reg_r10" (w callRegOpc 10 0 0 0 ++ sbpfExit) "CannotWriteR10",
  verr "v21_jump_before_text" (w 0x05 0 0 (-2) 0 ++ sbpfExit) "JumpOutOfBounds",
  verr "v22_endian_width_24" (w beOpc 1 0 0 24 ++ sbpfExit) "InvalidEndianSize",
  verr "v23_call_local_oob" (w 0x85 0 1 0 5 ++ sbpfExit) "JumpOutOfBounds",
  verr "v24_le_width_24" (w leOpc 1 0 0 24 ++ sbpfExit) "InvalidEndianSize",
  verr "v25_be_width_0" (w beOpc 1 0 0 0 ++ sbpfExit) "InvalidEndianSize",
  verr "v26_le_r10" (w leOpc 10 0 0 32 ++ sbpfExit) "CannotWriteR10",
  verr "v27_be_r10" (w beOpc 10 0 0 16 ++ sbpfExit) "CannotWriteR10",
  verr "v28_neg32_r10" (w neg32Opc 10 0 0 0 ++ sbpfExit) "CannotWriteR10",
  verr "v29_neg32_invalid_dst" (w neg32Opc 11 0 0 0 ++ sbpfExit) "InvalidRegister",
  verr "v30_neg32_invalid_src" (w neg32Opc 1 11 0 0 ++ sbpfExit) "InvalidRegister",
  verr "v31_call_reg_invalid_dst" (w callRegOpc 11 0 0 0 ++ sbpfExit) "InvalidRegister",
  verr "v32_call_reg_invalid_src" (w callRegOpc 3 11 0 0 ++ sbpfExit) "InvalidRegister",
  verr "v33_endian_invalid_dst" (w beOpc 11 0 0 64 ++ sbpfExit) "InvalidRegister",
  verr "v34_endian_invalid_src" (w leOpc 1 11 0 64 ++ sbpfExit) "InvalidRegister" ]

/-! ### 4. sBPF Branches, Calls, Memory Regions, CU Exhaustion

Regions: rodata `[8, 72)` read-only (or `[8, 8 + rodata.size)`), stack `[0x1000, 0x3000)`,
heap `[0x300000000, +4096)`, input `[0x400000000, +4096)`. -/

def sbpfBranchMemVectors : List Vec := [
  halts "s4_jmp32_taken" (mov 1 (-5 : Int32).toUInt32 ++ w (jmp32ImmOpc .slt) 1 0 2 0 ++ mov 0 99 ++ sbpfExit ++
    mov 0 7 ++ sbpfExit) 5 4 7,
  halts "s5_jmp32_fallthrough" (mov 1 5 ++ w (jmp32ImmOpc .lt) 1 0 1 5 ++ mov 0 11 ++
    w (alu64ImmOpc .add) 0 0 0 1 ++ sbpfExit) 4 5 12,
  halts "s8_call_reg_ret" (mov 3 24 ++ w callRegOpc 3 0 0 0 ++ sbpfExit ++ mov 0 55 ++ sbpfExit) 2 5 55,
  halts "s9_stack_stx_ldx" (mov 1 0x1234 ++ w (stxOpc .b8) 10 1 (-8) 0 ++ w (ldxOpc .b8) 0 10 (-8) 0 ++ sbpfExit)
    3 4 0x1234,
  faults "f1_ro_store_fault" (w (stImmOpc .b8) 1 0 0 7 ++ sbpfExit) "AccessViolation(store,8,8)" 0 1 0
    (regs := [(1, 8)]),
  faults "f2_oob_load_fault" (w (ldxOpc .b4) 0 1 0 0 ++ sbpfExit) "AccessViolation(load,0,4)" 0 1 0,
  faults "f3_cu_exhausted" (mov 0 1 ++ w (alu64ImmOpc .add) 0 0 0 2 ++ sbpfExit) "ExceededMaxInstructions" 2 2 3
    (budget := 2),
  halts "j1_ja_skips" (w 0x05 0 0 1 0 ++ mov 0 99 ++ mov 0 7 ++ sbpfExit) 3 3 7,
  branch "j2_jeq64_imm_sign_extends" neg1 (w (jmp64ImmOpc .eq) 1 0 2 neg1) true,
  branch "j3_jgt64_unsigned_taken" neg1 (w (jmp64ImmOpc .gt) 1 0 2 0) true,
  branch "j4_jsgt64_signed_fallthrough" neg1 (w (jmp64ImmOpc .sgt) 1 0 2 0) false,
  branch "j5_jne64_equal_fallthrough" 5 (w (jmp64ImmOpc .ne) 1 0 2 5) false,
  branch "j6_jset64_reg_disjoint_fallthrough" 6 (w (jmp64RegOpc .set) 1 2 2 0) false,
  halts "j7_jeq64_sees_high_bits" (w (jmp64ImmOpc .eq) 1 0 2 5 ++ mov 0 99 ++ sbpfExit ++ mov 0 7 ++ sbpfExit)
    2 3 99 (regs := [(1, 0x100000005)]),
  halts "j8_jeq32_ignores_high_bits" (w (jmp32ImmOpc .eq) 1 0 2 5 ++ mov 0 99 ++ sbpfExit ++ mov 0 7 ++ sbpfExit)
    4 3 7 (regs := [(1, 0x100000005)]),
  branch32Reg "j9_jeq32_reg_taken_ignores_high_bits" .eq 0x100000005 0x200000005 true,
  branch32Reg "j10_jne32_reg_equal_low_words_fallthrough" .ne 0x100000005 0x200000005 false,
  branch32Reg "j11_jgt32_reg_fallthrough_ignores_high_bits" .gt 0x100000000 5 false,
  branch32Reg "j12_jslt32_reg_taken_signed_low_word" .slt 0xffffffff 0 true,
  halts "c1_call_local_ret" (w 0x85 0 1 0 1 ++ sbpfExit ++ mov 0 33 ++ sbpfExit) 1 4 33,
  faults "c2_call_depth_64_exceeded" (w 0x85 0 1 0 1 ++ sbpfExit ++ w 0x85 0 1 0 (-3 : Int32).toUInt32 ++ sbpfExit)
    "CallDepthExceeded" 2 64 0,
  ("c3_call_reg_outside_text",
    .sbpf { bytes := mov 3 800 ++ w callRegOpc 3 0 0 0 ++ sbpfExit, watchRegs := [0, 10] },
    sbpfExactRegs "ok" "fault:CallOutsideTextSegment(800)" 1 2 0 [(0, 0), (10, 0x3000)]),
  ("c4_call_reg_preserves_callee_saved",
    .sbpf {
      bytes := mov 6 42 ++ mov 3 56 ++ w callRegOpc 3 0 0 0 ++ w (alu64RegOpc .mov) 0 1 0 0 ++
        w (alu64RegOpc .sub) 0 10 0 0 ++ w (alu64RegOpc .add) 0 6 0 0 ++ sbpfExit ++
        mov 6 999 ++ w (alu64RegOpc .mov) 1 10 0 0 ++ w (stImmOpc .b8) 10 0 (-8) 7 ++ sbpfExit,
      watchRegs := [0, 1, 6, 10] },
    sbpfExactRegs "ok" "halted" 6 11 4138 [(0, 4138), (1, 0x3000), (6, 42), (10, 0x2000)]),
  ("c5_call_reg_with_text_base",
    .sbpf { bytes := lddw 3 32 1 ++ w callRegOpc 3 0 0 0 ++ sbpfExit ++ mov 0 77 ++ sbpfExit,
            textBase := 0x100000000 },
    sbpfExact "ok" "halted" 3 5 77),
  faults "c6_call_reg_depth_64_exceeded" (mov 3 8 ++ w callRegOpc 3 0 0 0 ++ sbpfExit)
    "CallDepthExceeded" 1 65 0,
  ("c7_call_reg_middle_of_lddw_faults",
    .sbpf { bytes := lddw 3 8 0 ++ w callRegOpc 3 0 0 0 ++ sbpfExit, watchRegs := [0, 10] },
    sbpfExactRegs "ok" "fault:DecodeError(UnknownOpcode)" 1 3 0 [(0, 0), (10, 0x3000)]),
  ("c8_call_reg_truncated_tail_slot",
    .sbpf { bytes := mov 3 16 ++ w callRegOpc 3 0 0 0 ++ ByteArray.mk #[0x95, 0, 0, 0], watchRegs := [0, 10] },
    sbpfExactRegs "err:UnalignedProgramLength" "fault:CallOutsideTextSegment(16)" 1 2 0 [(0, 0), (10, 0x3000)]),
  halts "c9_call_reg_exact_last_slot"
    (mov 3 24 ++ w callRegOpc 3 0 0 0 ++ sbpfExit ++ sbpfExit) 2 4 0,
  ("c10_call_reg_one_past_last_slot",
    .sbpf { bytes := mov 3 24 ++ w callRegOpc 3 0 0 0 ++ sbpfExit, watchRegs := [0, 10] },
    sbpfExactRegs "ok" "fault:CallOutsideTextSegment(24)" 1 2 0 [(0, 0), (10, 0x3000)]),
  halts "m1_stack_last_word" (w (stImmOpc .b8) 1 0 0 7 ++ w (ldxOpc .b8) 0 1 0 0 ++ sbpfExit) 2 3 7
    (regs := [(1, 0x2ff8)]),
  faults "m2_stack_straddles_end" (w (stImmOpc .b8) 1 0 0 7 ++ sbpfExit) "AccessViolation(store,12284,8)" 0 1 0
    (regs := [(1, 0x2ffc)]),
  faults "m3_below_stack_base" (w (ldxOpc .b1) 0 1 (-1) 0 ++ sbpfExit) "AccessViolation(load,4095,1)" 0 1 0
    (regs := [(1, 0x1000)]),
  halts "m4_ldx_b1_zero_extends" (w (stImmOpc .b1) 10 0 (-1) neg1 ++ w (ldxOpc .b1) 0 10 (-1) 0 ++ sbpfExit)
    2 3 0xff,
  halts "m5_rodata_load" (w (ldxOpc .b4) 0 1 0 0 ++ sbpfExit) 1 2 0x44332211 (regs := [(1, 8)])
    (rodata := ByteArray.mk #[0x11, 0x22, 0x33, 0x44]),
  faults "m6_rodata_load_past_end" (w (ldxOpc .b8) 0 1 0 0 ++ sbpfExit) "AccessViolation(load,8,8)" 0 1 0
    (regs := [(1, 8)]) (rodata := ByteArray.mk #[0x11, 0x22, 0x33, 0x44]),
  halts "m7_heap_last_two_bytes" (w (stImmOpc .b2) 1 0 4094 0x1234 ++ w (ldxOpc .b2) 0 1 4094 0 ++ sbpfExit)
    2 3 0x1234 (regs := [(1, 0x300000000)]),
  faults "m8_heap_one_past_end" (w (stxOpc .b1) 1 2 4096 0 ++ sbpfExit) "AccessViolation(store,12884905984,1)"
    0 1 0 (regs := [(1, 0x300000000)]),
  halts "m9_input_stx_b4_truncates" (mov 2 neg1 ++ w (stxOpc .b4) 1 2 0 0 ++ w (ldxOpc .b8) 0 1 0 0 ++ sbpfExit)
    3 4 0xffffffff (regs := [(1, 0x400000000)]),
  faults "m10_address_space_end" (w (ldxOpc .b2) 0 1 0 0 ++ sbpfExit)
    "AccessViolation(load,18446744073709551615,2)" 0 1 0 (regs := [(1, 0xffffffffffffffff)]),
  halts "u1_exact_budget_halts" (mov 0 9 ++ sbpfExit) 1 2 9 (budget := 2),
  faults "u2_budget_one_short" (mov 0 9 ++ sbpfExit) "ExceededMaxInstructions" 1 1 9 (budget := 1),
  faults "u3_zero_budget" (mov 0 9 ++ sbpfExit) "ExceededMaxInstructions" 0 0 0 (budget := 0),
  faults "u4_infinite_loop" (w 0x05 0 0 (-1) 0) "ExceededMaxInstructions" 0 5 0 (budget := 5) ]

/-! ### 5. Syscall Compute-Unit Charges

A syscall costs its own instruction (1 CU) plus the per-symbol charge, checked before the body runs:
`sol_log_64_` 100, `sol_get_clock_sysvar` 140, `sol_memset_` 10 (up to 2749 bytes, as `memOpCu 2750 = 11`),
unknown symbols 100. -/

def sbpfSyscallCuVectors : List Vec := [
  halts "y1_log64_charged_100" (sys "sol_log_64_" ++ sbpfExit) 1 102 0,
  halts "y2_log64_exact_budget" (sys "sol_log_64_" ++ sbpfExit) 1 102 0 (budget := 102),
  faults "y3_log64_charge_drains_meter" (sys "sol_log_64_" ++ sbpfExit) "ExceededMaxInstructions" 1 101 0
    (budget := 101),
  faults "y4_log64_charge_one_short" (sys "sol_log_64_" ++ sbpfExit) "ComputationalBudgetExceeded" 0 100 0
    (budget := 100),
  halts "y5_clock_null_ptr_charged_140" (sys "sol_get_clock_sysvar" ++ sbpfExit) 1 142 1,
  faults "y6_clock_charge_one_short" (sys "sol_get_clock_sysvar" ++ sbpfExit) "ComputationalBudgetExceeded" 0 140 0
    (budget := 140),
  halts "y7_memset_base_charge_10" (sys "sol_memset_" ++ sbpfExit) 1 12 0,
  faults "y8_unknown_syscall_charged_then_faults" (w 0x85 0 0 0 0xdeadbeef ++ sbpfExit)
    "UnknownSyscall(hash:3735928559)" 0 101 0 ]

/-! ### 6. CPI Privileges, Callee Account Diffs, Nested-CPI Depth

`cpiPrivilegesValid` is one `Bool`: signer-seed-table failures share the `PrivilegeEscalation` verdict.
`p15`/`p16` pass 17 and 16 groups over the same serialized table, so only `MAX_CPI_SIGNERS = 16` separates
them. `p17`-`p21` validate individual groups (the 32- and 33-byte seeds of `p19b`/`p19` both derive
off-curve digests, so only `MAX_PDA_SEED_LEN` separates them) and `p22`-`p25` authorize a PDA signer.
Agave's `MAX_INSTRUCTION_STACK_DEPTH = 5` is the top-level instruction plus four nested CPI levels.
The error code of a rejected CPI does not say why it was rejected, so `err:CallDepth` is reported only when the same chain
succeeds under a budget covering all hops. `c9`/`c10` fail without exhausting the budget, and `c11`
exhausts it on a chain that fails regardless, so all three report the raw error code instead. -/

def runtimeCpiPrivVectors : List Vec := [
  priv "r3_priv_escalation" [sRo] [(1, true, true)] false,
  priv "r4_priv_valid" [sW] [(1, true, true)] true,
  priv "p1_signer_escalation" [wRo] [(1, true, true)] false,
  priv "p2_deescalation_ok" [sW] [(1, false, false)] true,
  priv "p3_readonly_passthrough_ok" [ro2] [(2, false, false)] true,
  priv "p4_meta_key_absent_from_caller" [sW] [(2, false, false)] false,
  priv "p5_no_metas_ok" [sW] [] true,
  priv "p6_second_meta_escalates_writable" [sW, ro2] [(1, true, true), (2, false, true)] false,
  priv "p7_second_meta_within_privileges" [sW, ro2] [(1, true, true), (2, false, false)] true,
  priv "p8_dup_meta_writable_on_readonly_caller" [sRo] [(1, true, false), (1, false, true)] false,
  priv "p9_dup_meta_mixed_flags_ok" [sW] [(1, true, false), (1, false, true)] true,
  priv "p10_slot_table_executable_writable_ok" [exe] [(1, false, true)] true (slotTable := true),
  priv "p11_slot_table_executable_readonly_ok" [exe] [(1, false, false)] true (slotTable := true),
  priv "p12_slot_table_writable_ok" [sW] [(1, true, true)] true (slotTable := true),
  priv "p13_slot_table_key_absent" [sW] [(2, false, false)] false (slotTable := true),
  priv "p14_signer_seeds_null_ptr" [sW] [(1, true, true)] false (seeds := [seed 3]) (seedsPtr := 0),
  priv "p15_signer_seeds_17_valid_groups" [sW] [(1, true, true)] false (seeds := List.replicate 17 (seed 3)),
  priv "p16_signer_seeds_16_valid_groups_ok" [sW] [(1, true, true)] true (seeds := List.replicate 17 (seed 3))
    (seedsLen := some 16),
  priv "p17_signer_seed_group_off_curve_ok" [sW] [(1, true, true)] true (seeds := [seed 3]),
  priv "p18_signer_seed_group_on_curve" [sW] [(1, true, true)] false (seeds := [seed 0]),
  priv "p19_signer_seed_33_bytes" [sW] [(1, true, true)] false (seeds := [ByteArray.mk (Array.replicate 33 3)]),
  priv "p19b_signer_seed_32_bytes_ok" [sW] [(1, true, true)] true (seeds := [ByteArray.mk (Array.replicate 32 3)]),
  priv "p20_second_signer_seed_group_on_curve" [sW] [(1, true, true)] false (seeds := [seed 3, seed 0]),
  priv "p21_on_curve_group_beyond_seeds_len_ok" [sW] [(1, true, true)] true (seeds := [seed 3, seed 0])
    (seedsLen := some 1),
  priv "p22_pda_signer_authorized_by_its_seeds_ok" [pda3] [(3, true, true)] true (seeds := [seed 3]),
  priv "p23_pda_signer_without_seeds" [pda3] [(3, true, true)] false,
  priv "p24_pda_signer_with_other_valid_seeds" [pda3] [(3, true, true)] false (seeds := [seed 5]),
  priv "p25_pda_signer_matched_by_second_group_ok" [pda3] [(3, true, true)] true (seeds := [seed 5, seed 3]) ]

def runtimeCpiDiffVectors : List Vec := [
  diff "d1_readonly_unchanged_ok"
    { isWritable := false, calleeOwned := true, oldLam := 5, newLam := 5, oldLen := 1, newLen := 1,
      oldByte := 1, newByte := 1 } true,
  diff "d2_readonly_data_write"
    { isWritable := false, calleeOwned := true, oldLam := 5, newLam := 5, oldLen := 1, newLen := 1,
      oldByte := 1, newByte := 2 } false,
  diff "d3_readonly_lamport_credit" { isWritable := false, calleeOwned := true, oldLam := 5, newLam := 6 } false,
  diff "d4_readonly_resize"
    { isWritable := false, calleeOwned := true, oldLam := 5, newLam := 5, oldLen := 1, newLen := 2 } false,
  diff "d5_readonly_owner_change"
    { isWritable := false, calleeOwned := true, oldLam := 5, newLam := 5, ownerChanged := true } false,
  diff "d6_external_credit_ok" { isWritable := true, calleeOwned := false, oldLam := 5, newLam := 9 } true,
  diff "d7_external_debit" { isWritable := true, calleeOwned := false, oldLam := 5, newLam := 4 } false,
  diff "d8_external_data_write"
    { isWritable := true, calleeOwned := false, oldLam := 5, newLam := 5, oldLen := 1, newLen := 1,
      oldByte := 1, newByte := 2 } false,
  diff "d9_external_owner_change"
    { isWritable := true, calleeOwned := false, oldLam := 5, newLam := 5, ownerChanged := true } false,
  diff "d10_owned_debit_and_write_ok"
    { isWritable := true, calleeOwned := true, oldLam := 5, newLam := 1, oldLen := 1, newLen := 1,
      oldByte := 1, newByte := 2 } true,
  diff "d11_owned_grow_10240_ok"
    { isWritable := true, calleeOwned := true, oldLam := 5, newLam := 5, newLen := 10240 } true,
  diff "d12_owned_grow_10241"
    { isWritable := true, calleeOwned := true, oldLam := 5, newLam := 5, newLen := 10241 } false ]

def runtimeCpiDepthVectors : List Vec := [
  depth "c4_no_cpi_ok" (MAX_INSTRUCTION_STACK_DEPTH - 1) 0 "ok",
  depth "c5_four_nested_cpis_ok" (MAX_INSTRUCTION_STACK_DEPTH - 1) 4 "ok",
  depth "c6_fifth_nested_cpi" (MAX_INSTRUCTION_STACK_DEPTH - 1) 5 "err:CallDepth",
  depth "c6b_five_nested_cpis_ok_under_budget_5" 5 5 "ok",
  depth "c7_budget_1_second_hop" 1 2 "err:CallDepth",
  depth "c8_budget_0_any_cpi" 0 1 "err:CallDepth",
  depth "c9_top_level_error_reports_its_code" (MAX_INSTRUCTION_STACK_DEPTH - 1) 0 "err:8589934592"
    (leafFails := true),
  depth "c10_callee_error_within_budget_is_not_depth" (MAX_INSTRUCTION_STACK_DEPTH - 1) 1 "err:1"
    (leafFails := true),
  depth "c11_exhausted_chain_that_fails_anyway_reports_raw_code" (MAX_INSTRUCTION_STACK_DEPTH - 1) 5 "err:1"
    (leafFails := true) ]

/-! ### 7. Post-Transaction Rent-State Transitions

`rentExemptMinBalance` at `3480` lamports/byte-year: `890880` (0 B), `904800` (2 B), `2039280` (165 B). -/

def runtimeRentVectors : List Vec := [
  rent "r1_rent_transitions" 500000 0 400000 0 false 890880,
  rent "r2_rent_exempt_ok" 500000 0 890880 0 true 890880,
  rent "t1_closed_to_zero_ok" 500000 0 0 0 true 890880,
  rent "t2_new_account_exempt_at_min_ok" 0 165 2039280 165 true 2039280,
  rent "t3_new_account_one_below_min" 0 165 2039279 165 false 2039280,
  rent "t4_uninitialized_to_rent_paying" 0 0 1 0 false 890880,
  rent "t5_rent_paying_unchanged_ok" 500000 0 500000 0 true 890880,
  rent "t6_rent_paying_credited_ok" 500000 0 600000 0 true 890880,
  rent "t7_rent_paying_data_grown" 500000 0 600000 2 false 904800,
  rent "t8_rent_paying_data_shrunk_ok" 500000 2 500000 0 true 890880,
  rent "t9_rent_paying_owner_changed" 500000 0 500000 0 false 890880 (postOwnerSeed := 2),
  rent "t10_exempt_to_rent_paying" 890880 0 890879 0 false 890880,
  rent "t11_exempt_owner_changed_ok" 890880 0 890880 0 true 890880 (postOwnerSeed := 2),
  rent "t12_custom_rate_at_min_ok" 0 0 256 0 true 256 (rate := 1),
  rent "t13_custom_rate_one_below_min" 0 0 255 0 false 256 (rate := 1) ]

/-! ### 8. Atomic Transaction Commit / Revert

`.fail` credits account 0 by one lamport and sets its data byte to `0xff` before erroring, so `r6` expects
`100` lamports and byte `0` only because the error state is discarded (`x2` commits the same data write). -/

def runtimeTxnVectors : List Vec := [
  txn "r5_txn_commit_revert" true (.creditSlot0 25) true 125,
  txn "r6_txn_fail_reverts" true .fail false 100,
  txn "r7_txn_readonly_no_write" false (.creditSlot0 25) true 100,
  txn "x1_txn_noop_commits_unchanged" true .noop true 100,
  txn "x2_txn_poke_commits_data_byte" true (.pokeData0 7) true 100 7,
  txn "x3_txn_readonly_poke_not_committed" false (.pokeData0 7) true 100 ]

/-! ### 9. Per-Category Kernel Proofs and the Combined Self-Test -/

def selfTestVectors : List Vec :=
  sbpfAluVectors ++ sbpfVerifierVectors ++ sbpfBranchMemVectors ++ sbpfSyscallCuVectors ++
    runtimeCpiPrivVectors ++ runtimeCpiDiffVectors ++ runtimeCpiDepthVectors ++ runtimeRentVectors ++
    runtimeTxnVectors

/-- A vector passes iff its oracle result satisfies its exact expectation. -/
def vecOk (p : Vec) : Bool := p.2.2 (evalOracle p.2.1)

def oracleSelfTestB : Bool := selfTestVectors.all vecOk

def runSelfTestReport : Bool × List (String × Bool) :=
  let results := selfTestVectors.map (fun p => (p.1, vecOk p))
  (results.all (·.2), results)

theorem sbpfAluVectors_ok : sbpfAluVectors.all vecOk = true := by decide +kernel
theorem sbpfVerifierVectors_ok : sbpfVerifierVectors.all vecOk = true := by decide +kernel
theorem sbpfBranchMemVectors_ok : sbpfBranchMemVectors.all vecOk = true := by decide +kernel
theorem sbpfSyscallCuVectors_ok : sbpfSyscallCuVectors.all vecOk = true := by decide +kernel
theorem runtimeCpiPrivVectors_ok : runtimeCpiPrivVectors.all vecOk = true := by decide +kernel
theorem runtimeCpiDiffVectors_ok : runtimeCpiDiffVectors.all vecOk = true := by decide +kernel
theorem runtimeCpiDepthVectors_ok : runtimeCpiDepthVectors.all vecOk = true := by decide +kernel
theorem runtimeRentVectors_ok : runtimeRentVectors.all vecOk = true := by decide +kernel
theorem runtimeTxnVectors_ok : runtimeTxnVectors.all vecOk = true := by decide +kernel

theorem oracle_self_test_count : selfTestVectors.length = 193 := by decide +kernel

theorem oracle_self_test_decide : oracleSelfTestB = true := by
  unfold oracleSelfTestB selfTestVectors
  rw [List.all_append, List.all_append, List.all_append, List.all_append, List.all_append, List.all_append,
    List.all_append, List.all_append, sbpfAluVectors_ok, sbpfVerifierVectors_ok, sbpfBranchMemVectors_ok,
    sbpfSyscallCuVectors_ok, runtimeCpiPrivVectors_ok, runtimeCpiDiffVectors_ok, runtimeCpiDepthVectors_ok,
    runtimeRentVectors_ok, runtimeTxnVectors_ok]
  rfl

theorem oracle_default_maxSteps_triggers_cu_exhaustion :
    (match parseSbpfJson (Json.mkObj [
        ("bytesHex", Json.str "b70000000100000007000000020000009500000000000000"),
        ("cuBudget", Json.num 2)]) with
      | .ok r => sbpfExact "ok" "fault:ExceededMaxInstructions" 2 2 3 (evalOracle (.sbpf r))
      | .error _ => false) = true := by decide +kernel

/-! ### 10. `writeRoMem` Overlay = Closure-Per-Byte Reference (`lean-svm#89` #8c) -/

/-- Reference semantics of `writeRoMem`: one closure per byte, written in ascending index order. -/
def writeRoMemRef (ro : ByteArray) (base : UInt64) (idx : Nat) (m : MemFn) : MemFn :=
  if h : idx < ro.size then
    writeRoMemRef ro base (idx + 1) (fun a => if a == base + UInt64.ofNat idx then ro[idx] else m a)
  else m
  termination_by ro.size - idx

private theorem writeRoMemRef_apply (ro : ByteArray) (base : UInt64) (hSz : ro.size ≤ UInt64.size) (idx : Nat)
    (m : MemFn) (a : UInt64) : writeRoMemRef ro base idx m a =
      if idx ≤ (a - base).toNat ∧ (a - base).toNat < ro.size then ro.get! (a - base).toNat else m a := by
  induction idx, m using writeRoMemRef.induct ro base with
  | case1 idx m h ih =>
    rw [writeRoMemRef]
    simp only [h, ↓reduceDIte]
    simp only [dite_eq_ite] at ih
    rw [ih]
    have hIdx : (a == base + UInt64.ofNat idx) = decide ((a - base).toNat = idx) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
      constructor
      · intro hA
        subst hA
        rw [UInt64.add_comm, UInt64.add_sub_cancel, UInt64.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le h hSz)]
      · intro hA
        subst hA
        rw [UInt64.ofNat_toNat, UInt64.add_comm, UInt64.sub_add_cancel]
    by_cases hA : (a - base).toNat = idx
    · simp only [hIdx, hA, h, Nat.add_one_le_iff, Nat.lt_irrefl, Nat.le_refl, false_and, true_and, decide_true,
        ↓reduceIte]
      exact (getElem!_pos ro.data idx h).symm
    · simp only [hIdx, hA, decide_false, Bool.false_eq_true, ↓reduceIte]
      congr 1
      simp only [eq_iff_iff]
      omega
  | case2 idx m h =>
    rw [writeRoMemRef]
    simp only [h, ↓reduceDIte]
    exact (ite_eq_right_iff.mpr fun hLt => absurd (Nat.lt_of_le_of_lt hLt.1 hLt.2) h).symm

/-- **THEOREM (`writeRoMem_eq_ref`)**: for every `ro` whose indices fit the address space (beyond it
    the reference's wrapped writes alias and the last one wins), the single offset-checked overlay is
    the closure-per-byte write chain. -/
theorem writeRoMem_eq_ref (mem : MemFn) (base : UInt64) (ro : ByteArray) (hSz : ro.size ≤ UInt64.size) :
    writeRoMem mem base ro = writeRoMemRef ro base 0 mem := by
  funext a
  simp [writeRoMemRef_apply ro base hSz, writeRoMem]

end LeanSVM.Verify.DiffOracle

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM
  (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DiffOracle.")
