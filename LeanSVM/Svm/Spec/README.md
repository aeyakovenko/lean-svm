# `LeanSVM.Svm.Spec` — One-Time Audited Specification Surface

This directory documents the **one-time human-audited specification layer** of `lean-svm` (`lean-svm#124`).
What a human has to read, what is assumed and how to check: top-level [`AUDIT.md`](../../../AUDIT.md).

## Role in a Program Audit

Every Solana program verified with `lean-svm` splits its own repository into `Impl/`, `Audit/`, and `Proofs/`
(enforced by [`LeanSVM/Svm/Checker.lean`](../Checker.lean)). An auditor reads `Impl/` and `Audit/` per program,
and reads **`lean-svm`'s specification surface once** across all programs.

All compiler passes, translation validators, `FullCursorReplayCertificate`, and proof bodies
are kernel-checked by Lean 4 and are **not** part of the audited specification.

## 1. Audited `LeanSVM/Svm/` Entry Files

| File | Role | Audited? |
|---|---|---|
| [`LeanSVM/Svm/Spec.lean`](../Spec.lean) | Zero-import clean-room SVM account-database DSL: little-endian byte ops (`bt`, `rd`, `wr`, `sub64`, `u64At`, `keyAt`), `Acct`/`Db`/`Ix`, declarative handler IR (`V`/`C`/`E`/`H`/`run`), foreign-program ownership rule (`OwnRule`/`Prog`/`World`), world traces (`Step`/`Reach`), and `Witnessed` non-vacuity combinators | Yes (once) |
| [`LeanSVM/Svm/Chain.lean`](../Chain.lean) | Compiler-validator-free compilation-chain statement: `ChainRefines`, `ChainExecSpec`, `RawOutcome`, `serializeTxWithRodata`, `overlayRodata` (zero `CertifyBase`) | Statement only (once) |
| [`LeanSVM/Program.lean`](../../Program.lean) | One import for a program: the declared `Handler` and its entries, `Query`, calls, `Transactions` | Nothing to read |
| [`LeanSVM/Svm/WitnessKit.lean`](../WitnessKit.lean) | Fast concrete byte-buffer and `Chain` constructors (`mkZeroBytes`, `patchFieldList`, `mkChain`) used in non-vacuity witnesses | Definitions only (once) |
| [`LeanSVM/Svm/Checker.lean`](../Checker.lean) | CI audit-surface checker (`#audit_check`, `#audit_report`) enforcing import rules, Rule 2 surface check, reach walk, axiom check, 1-to-1 non-trivial witness bijection, and code-line surface reporting | Yes (once, or cross-check manually via `#print axioms`) |

## 2. Full Bytes-Chain Specification Vocabulary (Read Once for `ChainRefines`)

When a program states the top-level bytes-chain theorem (`LeanSVM.Svm.ChainRefines`), its statement reaches
four semantic subsystems (proof bodies inside these files are kernel-checked):

### 2.1 sBPF v3 ISA & Raw Bytecode Machine

| File | Audited Definitions (statements/semantics only) |
|---|---|
| [`LeanSVM/SBPF/ISA.lean`](../../SBPF/ISA.lean) | `Reg`, `Insn`, `AluOp`, `JmpCond`, `MemSize`, opcode tables |
| [`LeanSVM/SBPF/IsaSemantics.lean`](../../SBPF/IsaSemantics.lean) | Pure ISA small-step semantics (`MachState`, `MachTrap`, `loadBytes`/`storeBytes`, `signExt32`/`zeroExt32`, `evalAlu*Checked`, `evalJmpCond`, `execInsnChecked`, `findLabelIdx`, `rodataByte`, `MemAgreeOutside`, `IRSyscallSem`, `RodataMirror`) — zero compiler-pass imports |
| [`LeanSVM/SBPF/RawDecoder.lean`](../../SBPF/RawDecoder.lean) | Raw 64-bit word decode half (`decodeWordAt`, `decodeOneWord`, `decodeInsnAt`, `syscallOfHash`) |
| [`LeanSVM/SBPF/AssembleSound.lean`](../../SBPF/AssembleSound.lean) | Raw bytecode step & halting predicate (`rawStepAt`, `rawMachineRun`, `RawMachineHalts`) |
| [`LeanSVM/Compiler/ProgramMachine.lean`](../../Compiler/ProgramMachine.lean) | `MachineState`, `CallFrame`, `Status`, `initState`, `MachineInputRel`, `MachineOutputRel` |

### 2.2 ELF64 sBPF v3 Readback

| File | Audited Definitions |
|---|---|
| [`LeanSVM/SBPF/ElfReadback.lean`](../../SBPF/ElfReadback.lean) | `checkRodataTable`, `elfReadLE`, `verifyCertifiedElfBytes` (verifies ELF64 header, `e_machine = 247`, `e_flags = 3`, `e_entry = 0x100000000`, `PT_LOAD` `.text`/`.rodata` segments, and `.text` section header; imports only `LeanSVM.Compiler.IR` for `RodataTable`). Proves `verifyCertifiedElfBytes_assembled` once universally for `elfHeaderPrefix rodata text.size ++ text ++ elfSectionSuffix rodata text.size` (0 audited LOC added). |

### 2.3 Serialization ABI, Account Model & Runtime Contract

| File | Audited Definitions |
|---|---|
| [`LeanSVM/Types.lean`](../../Types.lean) | `Ptr`, `Pubkey`, `Err` |
| [`LeanSVM/Input.lean`](../../Input.lean) | Agave input buffer layout (`ABI.*`, `AccountView`, `ACC_MEM_LO`, `STACK_MEM_LO`, `STACK_MEM_HI`) |
| [`LeanSVM/Verify/Layout.lean`](../../Verify/Layout.lean) | `ValidSerializedInput` (line 143), little-endian byte/field read-write primitives, and `FieldSpan` disjointness |
| [`LeanSVM/Compiler/ObservationCore.lean`](../../Compiler/ObservationCore.lean) | `Input`, `Output`, `ObsEq`, `Entrypoint`, `InputRep`, `OutputRep` (zero compiler-pass imports) |
| [`LeanSVM/Compiler/RuntimeContractCore.lean`](../../Compiler/RuntimeContractCore.lean) | `RuntimeInputContract`, `supportedHostSyscalls`, `sbpfInitStackSp`, `serializeTxWithCpiSp`, `AccMemEq`, `machineSvmState`, `CommitSlotsInAccMem` |
| [`LeanSVM/Verify/World.lean`](../../Verify/World.lean) | `Chain`, `ChainAcct`, `TxAccMeta`, `serializeTx`, `commitTx`, `executeChainTxn` |

### 2.4 Syscalls, Cryptography & CPI Specifications

| File | Audited Definitions |
|---|---|
| [`LeanSVM/Runtime.lean`](../../Runtime.lean) | `SvmState`, `SolanaM`, `SolanaM.runEntry`, `sys*` syscall handlers, `defaultCpiHandler`, `CpiInvocation`, `decodeCpiInvocation`, `cpiWriteWindowOf`, `sysInvokeSignedC` |
| [`LeanSVM/CPI.lean`](../../CPI.lean) | Zero-heap stack-allocated SPL Token, Token-2022, and System Program CPI marshaling & caller helpers (`writeMeta`, `writeAccountInfo`, `tokenTransferChecked*`, `systemTransfer*`) |
| [`LeanSVM/Verify/ChainExt.lean`](../../Verify/ChainExt.lean) | `VerifyCpiHandler` (line 46) and serialized-chain CPI helpers |
| [`LeanSVM/Compiler/SyscallSemantics.lean`](../../Compiler/SyscallSemantics.lean) | `SvmMeta`, `SvmState.toMeta`/`ofMemMeta`, `solanaSyscallSem` (`IRSyscallSem` lives in `SBPF/IsaSemantics.lean`) |
| [`LeanSVM/Sha256.lean`](../../Sha256.lean) | Pure FIPS 180-4 SHA-256 specification (`sol_sha256`, PDA derivation) |
| [`LeanSVM/Keccak256.lean`](../../Keccak256.lean) | Pure Keccak-256 specification (reached via `solanaSyscallSem`'s `sol_keccak256` arm) |
| [`LeanSVM/Blake3.lean`](../../Blake3.lean) | Pure BLAKE3 specification (reached via `solanaSyscallSem`'s `sol_blake3` arm) |
| [`LeanSVM/Ed25519.lean`](../../Ed25519.lean) | Pure Ed25519 off-curve check (`isOffCurveBytes`, reached via PDA derivation) |

### 2.5 Declarative Program Model (Only When Promises Are Stated on Handlers)

| File | Audited Definitions |
|---|---|
| [`LeanSVM/Verify/Query.lean`](../../Verify/Query.lean) | `Query` declarative read/check/write DSL |
| [`LeanSVM/Verify/VerifiedHandler.lean`](../../Verify/VerifiedHandler.lean) | `AccountSpec` |
| [`LeanSVM/Verify/VerifiedCpiHandler.lean`](../../Verify/VerifiedCpiHandler.lean) | `SplTransferCall`, `splAfter` declarations |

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

See [`AUDIT.md`](../../../AUDIT.md) for what a human has to read, what is assumed and what is not covered.
