# `LeanSVM.Svm.Spec` — One-Time Audited Specification Surface

This directory documents the **one-time human-audited specification layer** of `lean-svm` (`lean-svm#124`).
For the full 5-section human audit guide (TCB boundary, what is *not* audited, exact verification commands,
reproducible ELF checks, and current gap list), see top-level [`AUDIT.md`](../../../AUDIT.md).

## Role in a Program Audit

Every Solana program verified with `lean-svm` splits its own repository into `Impl/`, `Audit/`, and `Proofs/`
(enforced by [`LeanSVM/Svm/Checker.lean`](../Checker.lean)). An auditor reads `Impl/` and `Audit/` per program,
and reads **`lean-svm`'s specification surface once** across all programs.

All compiler passes, translation validators, `FullCursorReplayCertificate`, `CheckedArtifact`, and proof bodies
are kernel-checked by Lean 4 and are **not** part of the audited specification.

## 1. Audited `LeanSVM/Svm/` Entry Files

| File | Total / Code LOC | Role | Audited? |
|---|---:|---|---|
| [`LeanSVM/Svm/Spec.lean`](../Spec.lean) | 373 / 287 | Zero-import clean-room SVM account-database DSL: little-endian byte ops (`bt`, `rd`, `wr`, `sub64`, `u64At`, `keyAt`), `Acct`/`Db`/`Ix`, declarative handler IR (`V`/`C`/`E`/`H`/`run`), foreign-program ownership rule (`OwnRule`/`Prog`/`World`), world traces (`Step`/`Reach`), and `Witnessed` non-vacuity combinators | Yes (once) |
| [`LeanSVM/Svm/Chain.lean`](../Chain.lean) | 450 / 383 | Compiler-validator-free compilation-chain statement: `ChainRefines`, `ChainExecSpec`, `RawOutcome`, `serializeTxWithRodata`, `overlayRodata` (zero `CheckedArtifact`, zero `CertifyBase`, zero `CertifiedProgramAuto`) | Statement only (once) |
| [`LeanSVM/Svm/Decl.lean`](../Decl.lean) | 149 / 89 | Thin re-export boundary for declarative `Query`, `VerifiedHandler`, `VerifiedHandler2`, `VerifiedCpiHandler2`, `VerifiedCloseHandler`, `Dsl*` handler kits, `Witnessed`, and `WitnessKit` | Statements only (once) |
| [`LeanSVM/Svm/WitnessKit.lean`](../WitnessKit.lean) | 285 / 205 | Fast concrete byte-buffer and `Chain` constructors (`mkZeroBytes`, `patchFieldList`, `mkChain`) used in non-vacuity witnesses | Definitions only (once) |
| [`LeanSVM/Svm/Checker.lean`](../Checker.lean) | 1,370 / 1,200 | CI audit-surface checker (`#audit_check`, `#audit_report`) enforcing import rules, Rule 2 `Svm.Decl` check, reach walk, axiom check, 1-to-1 non-trivial witness bijection, and code-line surface reporting | Yes (once, or cross-check manually via `#print axioms`) |

## 1.1 Automated Reachable-LOC Audit Table (`lean-svm#124`)

Reproduce the exact transitive import closure and dead-module check anytime via:

```bash
python3 -B scripts/audit_surface_report.py
```

| Layer | Before (`882e2da`) Mods / Non-Thm / Code / Total LOC | After (`#124` Trim) Mods / Non-Thm / Code / Total LOC | Delta |
|---|---:|---:|---:|
| `Svm/Spec` | 1 / 173 / 287 / 373 | 1 / 173 / 287 / 373 | 0 (zero imports) |
| `Svm/Decl` | 279 / 60,795 / 239,501 / 271,843 | **154 / 24,303 / 115,051 / 133,643** | **-125 mods / -36,492 non-thm (-60.0%) / -138,200 total (-50.8%), 0 `Compiler.*`** |
| `Svm/Chain` | 45 / 18,250 / 48,362 / 56,591 | **31 / 5,658 / 21,865 / 26,140** | **-14 mods / -12,592 non-thm (-69.0%) / -30,451 total (-53.8%)** |
| `Svm/Checker` | 1 / 1,213 / 1,213 / 1,383 | 1 / 1,213 / 1,213 / 1,383 | 0 (`import Lean` only) |
| `Svm/{Spec,Decl,Chain}` | 279 / 60,795 / 239,501 / 271,843 | **168 / 26,214 / 120,215 / 139,717** | **-111 mods / -34,581 non-thm (-56.9%) / -132,126 total (-48.6%)** |

## 2. Full Bytes-Chain Specification Vocabulary (Read Once for `ChainRefines`)

When a program states the top-level bytes-chain theorem (`LeanSVM.Svm.ChainRefines`), its statement reaches
four semantic subsystems (see `percolator-cli` `proof-ledger/lean-svm-surface/SURFACE.md` §5 for the
declaration-level keep list; proof bodies inside these files are kernel-checked and excluded from audit LOC):

### 2.1 sBPF v3 ISA & Raw Bytecode Machine

| File | Total / Code LOC | Audited Definitions (statements/semantics only) |
|---|---:|---|
| [`LeanSVM/SBPF/ISA.lean`](../../SBPF/ISA.lean) | 612 / 488 | `Reg`, `Insn`, `AluOp`, `JmpCond`, `MemSize`, opcode tables |
| [`LeanSVM/SBPF/IsaSemantics.lean`](../../SBPF/IsaSemantics.lean) | 380 / 315 | Pure ISA small-step semantics (`MachState`, `MachTrap`, `loadBytes`/`storeBytes`, `signExt32`/`zeroExt32`, `evalAlu*Checked`, `evalJmpCond`, `execInsnChecked`, `findLabelIdx`, `rodataByte`, `MemAgreeOutside`, `IRSyscallSem`, `RodataMirror`) — zero compiler-pass imports |
| [`LeanSVM/SBPF/RawDecoder.lean`](../../SBPF/RawDecoder.lean) | 458 / 422 | Raw 64-bit word decode half (`decodeWordAt`, `decodeOneWord`, `decodeInsnAt`, `syscallOfHash`) |
| [`LeanSVM/SBPF/AssembleSound.lean`](../../SBPF/AssembleSound.lean) | 450 / 427 | Raw bytecode step & halting predicate (`rawStepAt`, `rawMachineRun`, `RawMachineHalts`) |
| [`LeanSVM/Compiler/ProgramMachine.lean`](../../Compiler/ProgramMachine.lean) | 432 / 331 | `MachineState`, `CallFrame`, `Status`, `initState`, `MachineInputRel`, `MachineOutputRel` |

### 2.2 ELF64 sBPF v3 Readback

| File | Total / Code LOC | Audited Definitions |
|---|---:|---|
| [`LeanSVM/SBPF/ElfReadback.lean`](../../SBPF/ElfReadback.lean) | 1,303 / 63 audited defs (+ universal readback theorem) | `checkRodataTable`, `elfReadLE`, `verifyCertifiedElfBytes` (verifies ELF64 header, `e_machine = 247`, `e_flags = 3`, `e_entry = 0x100000000`, `PT_LOAD` `.text`/`.rodata` segments, and `.text` section header; imports only `LeanSVM.Compiler.IR` for `RodataTable`). Proves `verifyCertifiedElfBytes_assembled` once universally for `elfHeaderPrefix rodata text.size ++ text ++ elfSectionSuffix rodata text.size` (0 audited LOC added). |

### 2.3 Serialization ABI, Account Model & Runtime Contract

| File | Total / Code LOC | Audited Definitions |
|---|---:|---|
| [`LeanSVM/Types.lean`](../../Types.lean) | 91 / 64 | `Ptr`, `Pubkey`, `SvmError`, `Err` |
| [`LeanSVM/Input.lean`](../../Input.lean) | 851 / 680 | Agave input buffer layout (`ABI.*`, `AccountView`, `ACC_MEM_LO`, `STACK_MEM_LO`, `STACK_MEM_HI`) |
| [`LeanSVM/Verify/Layout.lean`](../../Verify/Layout.lean) | 919 / 776 | `ValidSerializedInput` (line 143), little-endian byte/field read-write primitives, and `FieldSpan` disjointness |
| [`LeanSVM/Compiler/ObservationCore.lean`](../../Compiler/ObservationCore.lean) | 133 / 98 | `Input`, `Output`, `ObsEq`, `Entrypoint`, `InputRep`, `OutputRep` (zero compiler-pass imports) |
| [`LeanSVM/Compiler/RuntimeContractCore.lean`](../../Compiler/RuntimeContractCore.lean) | 378 / 310 | `RuntimeInputContract`, `supportedHostSyscalls`, `sbpfInitStackSp`, `serializeTxWithCpiSp`, `AccMemEq`, `machineSvmState`, `CommitSlotsInAccMem` |
| [`LeanSVM/Verify/World.lean`](../../Verify/World.lean) | 2,904 / 2,461 | `Chain`, `ChainAcct`, `TxAccMeta`, `serializeTx`, `commitTx`, `executeChainTxn` |

### 2.4 Syscalls, Cryptography & CPI Specifications

| File | Total / Code LOC | Audited Definitions |
|---|---:|---|
| [`LeanSVM/Runtime.lean`](../../Runtime.lean) | 4,060 / 3,242 | `SvmState`, `SolanaM`, `SolanaM.runEntry`, `sys*` syscall handlers, `defaultCpiHandler`, `CpiInvocation`, `decodeCpiInvocation`, `cpiWriteWindowOf`, `sysInvokeSignedC` |
| [`LeanSVM/CPI.lean`](../../CPI.lean) | 946 / 786 | Zero-heap stack-allocated SPL Token, Token-2022, and System Program CPI marshaling & caller helpers (`writeMeta`, `writeInfo`, `tokenTransferChecked*`, `systemTransfer*`) |
| [`LeanSVM/Verify/ChainExt.lean`](../../Verify/ChainExt.lean) | 1,318 / 1,046 | `VerifyCpiHandler` (line 46) and serialized-chain CPI helpers |
| [`LeanSVM/Compiler/SyscallSemantics.lean`](../../Compiler/SyscallSemantics.lean) | 191 / 169 | `SvmMeta`, `SvmState.toMeta`/`ofMemMeta`, `solanaSyscallSem` (`IRSyscallSem` lives in `SBPF/IsaSemantics.lean`) |
| [`LeanSVM/Sha256.lean`](../../Sha256.lean) | 170 / 119 | Pure FIPS 180-4 SHA-256 specification (`sol_sha256`, PDA derivation) |
| [`LeanSVM/Keccak256.lean`](../../Keccak256.lean) | 454 / 343 | Pure Keccak-256 specification (reached via `solanaSyscallSem`'s `sol_keccak256` arm) |
| [`LeanSVM/Blake3.lean`](../../Blake3.lean) | 378 / 288 | Pure BLAKE3 specification (reached via `solanaSyscallSem`'s `sol_blake3` arm) |
| [`LeanSVM/Ed25519.lean`](../../Ed25519.lean) | 103 / 56 | Pure Ed25519 off-curve check (`isOffCurveBytes`, reached via PDA derivation) |

### 2.5 Declarative Program Model (Only When Promises Are Stated on Handlers)

| File | Total / Code LOC | Audited Definitions |
|---|---:|---|
| [`LeanSVM/Verify/Query.lean`](../../Verify/Query.lean) | 381 / 286 | `Query` declarative read/check/write DSL |
| [`LeanSVM/Verify/VerifiedHandler.lean`](../../Verify/VerifiedHandler.lean) | 986 / 810 | `AccountSpec`, `VerifiedHandler`, `VerifiedHandler2` declarations |
| [`LeanSVM/Verify/VerifiedCpiHandler.lean`](../../Verify/VerifiedCpiHandler.lean) | 1,422 / 1,249 | `VerifiedCpiHandler2`, `VerifiedCloseHandler`, `SplTransferCall`, `splAfter` declarations |

## 3. Top Theorem Shape

Every deployed program's bytes-chain promise reduces to [`LeanSVM.Svm.ChainRefines`](../Chain.lean):

```lean
structure ChainRefines (elfBytes textBytes rodataBytes : ByteArray) (rodataBase : UInt64)
    (cpiTcb : VerifyCpiHandler → Prop) (dispatch : Ptr → SolanaM Unit) : Prop where
  elfValid : verifyCertifiedElfBytes elfBytes textBytes rodataBytes = .ok ()
  okRefines :
    ∀ (s : SvmState) (x : Input) (post : SvmState),
      ChainExecSpec rodataBytes rodataBase cpiTcb s x →
      dispatch ACC_MEM_LO s = .ok () post →
      RawOutcome textBytes rodataBytes x 0 post
  errRefines :
    ∀ (s : SvmState) (x : Input) (errCode : UInt64) (post : SvmState),
      ChainExecSpec rodataBytes rodataBase cpiTcb s x →
      dispatch ACC_MEM_LO s = .err errCode post →
      RawOutcome textBytes rodataBytes x errCode post
```

See [`AUDIT.md`](../../../AUDIT.md) §1 and §5 for the full reading guide, TCB boundary, and remaining gaps.
