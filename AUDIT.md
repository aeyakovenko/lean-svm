# Auditing `lean-svm` (Human Audit Guide)

This guide structures `lean-svm` around a **one-time human audit** (`lean-svm#124`).
Every Solana program verified with `lean-svm` splits its own code into `Impl/`, `Audit/`, and `Proofs/`
(enforced by [`LeanSVM/Svm/Checker.lean`](LeanSVM/Svm/Checker.lean)). An auditor reads `Impl/` and `Audit/`
per program, and reads **`lean-svm`'s specification surface once** across all programs.

- **You read once:** the specification files listed in §1 (sBPF v3 ISA, ELF64 readback, Agave serialization
  ABI & account model, syscall/CPI specifications) and the single top-level chain statement (`ChainRefines`).
- **You do not read:** the compiler, its optimizers, its translation validators, `CheckedArtifact`, or any
  proof bodies (§3). Lean 4's kernel checks all of them, and the commands in §4 confirm it.

**Audience:** Solana / Rust engineers who know sBPF, ELF, and account serialization. No Lean proof-writing
background is required to audit the specification statements.

---

## 1. What an Auditor Reads Once

For a detailed module-by-module map of `LeanSVM/Svm/`, see [`LeanSVM/Svm/Spec/README.md`](LeanSVM/Svm/Spec/README.md).

### 1.1 Audited `LeanSVM/Svm/` Entry Surface

| File | Total / Code LOC | Role | Read? |
|---|---:|---|---|
| [`LeanSVM/Svm/Spec.lean`](LeanSVM/Svm/Spec.lean) | 373 / 287 | Zero-import clean-room SVM account-DB DSL (`Acct`/`Db`/`Ix`, `bt`/`rd`/`wr`/`sub64`, handler IR `V`/`C`/`E`/`H`, ownership rule `OwnRule`/`World`, traces `Step`/`Reach`, `Witnessed`) | Once (if program uses `Svm.Spec`) |
| [`LeanSVM/Svm/Chain.lean`](LeanSVM/Svm/Chain.lean) | 450 / 383 | Compiler-validator-free compilation-chain statement (`ChainRefines`, `ChainExecSpec`, `RawOutcome`, `serializeTxWithRodata`, `overlayRodata`) | Statement once |
| [`LeanSVM/Program.lean`](LeanSVM/Program.lean) | imports only | One import for a program: the declared `Handler` and its entries, `Query`, calls, `Transactions` | Nothing to read |
| [`LeanSVM/Svm/WitnessKit.lean`](LeanSVM/Svm/WitnessKit.lean) | 285 / 205 | Concrete byte-buffer and `Chain` constructors (`mkZeroBytes`, `patchFieldList`, `mkChain`) | Definitions once |
| [`LeanSVM/Svm/Checker.lean`](LeanSVM/Svm/Checker.lean) | 1,385 / 1,215 | CI audit-boundary checker (`#audit_check`, `#audit_report`, Rule 2 surface check) | Once (or cross-check manually via §4.2) |

### 1.2 Full Bytes-Chain Semantic Files (Read Once for `ChainRefines`)

In each file below, **only definitions and statement types** enter the audit surface; theorem proof bodies
are kernel-checked and contribute **0 audit LOC** (exact declaration-level keep/move classification in
`percolator-cli` `proof-ledger/lean-svm-surface/SURFACE.md` §5):

| Subsystem | Files | Total / Code LOC | Audited Semantics (definitions only) |
|---|---|---:|---|
| **sBPF v3 ISA & raw bytecode machine** | [`SBPF/ISA.lean`](LeanSVM/SBPF/ISA.lean), [`SBPF/IsaSemantics.lean`](LeanSVM/SBPF/IsaSemantics.lean), [`SBPF/RawDecoder.lean`](LeanSVM/SBPF/RawDecoder.lean), [`SBPF/AssembleSound.lean`](LeanSVM/SBPF/AssembleSound.lean), [`Compiler/ProgramMachine.lean`](LeanSVM/Compiler/ProgramMachine.lean) | 2,337 / 1,959 | `Reg`/`Insn`/`AluOp`/`JmpCond`/`MemSize`, `MachState`/`MachTrap`/`loadBytes`/`storeBytes`/`signExt32`/`zeroExt32`/`evalAlu*Checked`/`evalJmpCond`/`execInsnChecked`/`RodataMirror`/`IRSyscallSem`/`rodataByte`, `decodeWordAt`/`decodeInsnAt`/`syscallOfHash`, `MachineState`/`CallFrame`/`initState`, `rawStepAt`/`rawMachineRun`/`RawMachineHalts` |
| **ELF64 sBPF v3 readback** | [`SBPF/ElfReadback.lean`](LeanSVM/SBPF/ElfReadback.lean) | 1,303 / 1,206 (63 audited defs) | `checkRodataTable`, `elfReadLE`, `verifyCertifiedElfBytes` (header magic, `e_machine = 247`, `e_flags = 3`, `e_entry = 0x100000000`, `PT_LOAD` `.text`/`.rodata` segments, `.text` section header; imports only `LeanSVM.Compiler.IR` for `RodataTable`). Also proves `verifyCertifiedElfBytes_assembled` once universally for `elfHeaderPrefix rodata text.size ++ text ++ elfSectionSuffix rodata text.size` (0 audited LOC added; eliminates the 29.7 GB per-program kernel OOM). |
| **Serialization ABI, account model & runtime contract** | [`Types.lean`](LeanSVM/Types.lean), [`Input.lean`](LeanSVM/Input.lean), [`Verify/Layout.lean`](LeanSVM/Verify/Layout.lean), [`Compiler/ObservationCore.lean`](LeanSVM/Compiler/ObservationCore.lean), [`Compiler/RuntimeContractCore.lean`](LeanSVM/Compiler/RuntimeContractCore.lean), [`Verify/World.lean`](LeanSVM/Verify/World.lean) | 5,311 / 4,391 | `Ptr`/`Pubkey`/`Err`, `ABI.*`/`ACC_MEM_LO`/`STACK_MEM_LO`/`STACK_MEM_HI`, `ValidSerializedInput` (`Layout.lean:143`), `Input`/`Output`/`ObsEq`/`Entrypoint`/`InputRep`/`OutputRep`, `RuntimeInputContract`/`sbpfInitStackSp`/`serializeTxWithCpiSp`/`AccMemEq`/`machineSvmState`/`CommitSlotsInAccMem`, `Chain`/`TxAccMeta`/`serializeTx`/`commitTx` |
| **Syscalls, cryptography & CPI specifications** | [`Runtime.lean`](LeanSVM/Runtime.lean), [`CPI.lean`](LeanSVM/CPI.lean), [`Verify/ChainExt.lean`](LeanSVM/Verify/ChainExt.lean), [`Compiler/SyscallSemantics.lean`](LeanSVM/Compiler/SyscallSemantics.lean), [`Sha256.lean`](LeanSVM/Sha256.lean), [`Keccak256.lean`](LeanSVM/Keccak256.lean), [`Blake3.lean`](LeanSVM/Blake3.lean), [`Ed25519.lean`](LeanSVM/Ed25519.lean) | 7,614 / 6,043 | `SvmState`/`SolanaM`/`SolanaM.runEntry`, `sys*` handlers, `defaultCpiHandler`, `CpiInvocation`/`decodeCpiInvocation`/`cpiWriteWindowOf`/`sysInvokeSignedC` (all in `Runtime.lean`), stack-allocated SPL/Token-2022/System CPI callers (`CPI.lean`), `VerifyCpiHandler` (`ChainExt.lean:46`), `SvmMeta`/`solanaSyscallSem`, pure `Sha256`/`Keccak256`/`Blake3`/`Ed25519` |
| **Declarative handler DSL** *(only when promises are stated on handlers)* | [`Verify/Query.lean`](LeanSVM/Verify/Query.lean), [`Verify/VerifiedHandler.lean`](LeanSVM/Verify/VerifiedHandler.lean), [`Verify/VerifiedCpiHandler.lean`](LeanSVM/Verify/VerifiedCpiHandler.lean) | 2,802 / 2,332 | `Query`, `AccountSpec`, `SplTransferCall`, and the declared forms `Handler` (`HandlerForm.lean`) and `VerifiedHandlerN` (`DslMultiWrite.lean`) |

**Measured declaration-level audit surface (`REVIEW-a759fa0.md`, refreshed from `be6aa01`):**
- Legacy `CheckedArtifact` + `CheckedCursorRuntimeObligations` statements reach **18,573 LOC** raw
  (**18,452 LOC** deduped after cutting duplicate-name / macro-token artifacts — real delta vs `be6aa01`:
  `RawDecoder` hash table `-35`, `Dsl*` unroll `+15` moved from Percolator, `#110` spill validators).
- Restating over `ChainRefines` (with literal `ByteArray` ELF/text/rodata constants) cuts the lean-svm statement
  closure to **5,318 LOC** raw / **5,270 LOC** deduped (promises + link), **4,159 / 4,111 LOC** (chain vocabulary
  + 12 entrypoints), or **2,393 / 2,388 LOC** (MIN-A, promises over machine outcomes), with remaining compiler-module
  helper dependencies (`IRSyscallSem`, `Proofs.writeByte`/`zeroExt32`, `RawDecoder` jump-label helpers, and
  `RodataTable` from `Compiler.IR` in `ElfReadback.lean`).
- Extracting `LeanSVM/SBPF/ElfReadback.lean` (importing only `LeanSVM.Compiler.IR`, zero `Compiler.Validate`),
  splitting compiler-free core specification leaves (`SBPF/IsaSemantics.lean`, `Compiler/SyscallSemantics.lean`,
  `Compiler/ObservationCore.lean`, `Compiler/RuntimeContractCore.lean`), and decoupling `CheckedArtifact` /
  `HandlerCertified` / `SourceSimulation` from the declaration surface (`Verify/StrictInputCore.lean`, `SvmStep.state` in `Runtime.lean`) slashed the transitive import closures
  measured by `python3 -B scripts/audit_surface_report.py`:

| Layer | Before (`f89b412`) Mods / Non-Thm / Code / Total LOC | After (`#124` Trim) Mods / Non-Thm / Code / Total LOC | Delta |
|---|---:|---:|---:|
| `Svm/Spec` | 1 / 173 / 287 / 373 | 1 / 173 / 287 / 373 | 0 (zero imports) |
| `Svm/Decl` (until `#210`, now `LeanSVM.Program`) | 281 / 60,998 / 240,589 / 273,167 | **156 / 24,506 / 116,139 / 134,967** | **-125 mods / -36,492 non-thm (-59.8%) / -138,200 total (-50.6%), 0 `Compiler.*`** |
| `Svm/Chain` | 45 / 18,205 / 48,362 / 56,596 | **31 / 5,613 / 21,865 / 26,145** | **-14 mods / -12,592 non-thm (-69.2%) / -30,451 total (-53.8%), 0 `Lower`/`Proofs`/`Optimize`/`Validate`/`Hygiene`** |
| `Svm/Checker` | 1 / 1,215 / 1,215 / 1,385 | 1 / 1,215 / 1,215 / 1,385 | 0 (`import Lean` only) |
| `Svm/{Spec,Decl,Chain}` | 281 / 60,998 / 240,589 / 273,167 | **170 / 26,417 / 121,303 / 141,041** | **-111 mods / -34,581 non-thm (-56.7%) / -132,126 total (-48.4%)** |

  Reproduce this table anytime (and check for unreachable `.lean` files under `LeanSVM/`):
  ```bash
  python3 -B scripts/audit_surface_report.py
  # With external consumer root & target program Audit/ directory:
  python3 -B scripts/audit_surface_report.py --consumer <consumer-dir> --audit-dir <Prog/Audit> --check-dead
  ```
- Dead-code purge (`#124` Part B): removed **-57,702 net lines** in `7ca3081` + `3f43b6c` (76 dead files, `iris`
  dep, `equiv-asymmetric-svm/`, loader models, dead `SolanaProg` front end) and **-9,706 net lines** across 18
  unused `Verify/` tactic/experiment modules + `Shake256` + `RodataProofs` (**-67,408 total lines purged**;
  `scripts/audit_surface_report.py --check-dead` confirms **0** unreachable `.lean` files remain under `LeanSVM/`).

### 1.3 The One Top Theorem (`LeanSVM.Svm.ChainRefines`)

Every deployed program's compilation-chain theorem has the exact minimal shape in
[`LeanSVM/Svm/Chain.lean`](LeanSVM/Svm/Chain.lean) (matching `SURFACE.md` §2):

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

Where:
- `elfValid`: the literal ELF64 `.so` bytes decode to exact `.text` (`textBytes`) and `.rodata` (`rodataBytes`)
  segments under the strict sBPF v3 profile (`e_entry = 0x100000000`, `e_flags = 3`).
- `ChainExecSpec`: `s` is an Agave-serialized transaction with `.rodata` overlaid at `rodataBase`, `x` satisfies
  `RuntimeInputContract x s` and `RodataMirror x.initMem rodataBase rodataBytes` at `sbpfInitStackSp`, and the
  CPI handler satisfies the explicit callee assumption `cpiTcb`.
- `RawOutcome textBytes rodataBytes x rc post`: running the raw bytecode interpreter (`RawMachineHalts`) on
  `(textBytes, rodataBytes)` from `initState x` halts deterministically with return code `rc`, agrees byte-for-byte
  with `post` on all account memory (`AccMemEq`, addresses `≥ ACC_MEM_LO`), and never traps at any step prefix.
- **Non-vacuity requirement:** `ChainRefines` is vacuously satisfied whenever `cpiTcb` (or `ChainExecSpec`) is
  uninhabited (e.g., `cpiTcb := fun _ => False`). Every audited program must pair `ChainRefines` with a concrete
  non-vacuity witness showing `ChainExecSpec` and `RawOutcome` are genuinely inhabited (as in
  `chainRefines_nonvacuous_witness` and `chainRefines_nonzero_rodata_witness` in `LeanSVM/Svm/Chain.lean`, and
  enforced per-promise by `LeanSVM/Svm/Checker.lean`).
- **Proof-side discharge (`FullCursorReplayCertificate.toChainRefines`):**
  [`FullCursorReplayCertificate.toChainRefines`](LeanSVM/Compiler/StrictElfDischargeCursor.lean) discharges
  `ChainRefines` from a closed `FullCursorReplayCertificate` + `assemble_sound`, keeping
  `FullCursorReplayCertificate`, `CheckedArtifact`, and `CursorRuntimeInput` inside proof bodies. Its exact
  proof-side hypotheses are:
  1. four decidable assembly well-formedness checks (`uniqueLabels`, `insnRegsFit4`, `callOffsetsFitInt32`,
     `noSyscallCollision`),
  2. static `.rodata` bound (`roBase + rodata.size ≤ STACK_MEM_LO`),
  3. CPI privacy (`∀ cpi, cpiTcb cpi → HostRespectsPrivate (cursorSpillPriv ...) cpi (fun _ _ => none)`),
  4. `SourceCorrespondenceOn RuntimeInputContract` (connecting `dispatch` to `MonoProgram`),
  5. `hSrcObs : ∀ x s, RuntimeInputContract x s → x.initStackSp = sbpfInitStackSp → CursorSourceObligations ... x`
     (quantifier restricted to `RuntimeInputContract` in `#129`, demonstrated on input-reading `readInputEntry` by
     `witness_readInput_chainRefines` in [`ChainWitnessTest.lean`](LeanSVM/Svm/ChainWitnessTest.lean)), and
  6. nonzero dispatch error codes (`hErrNz : ∀ x s errCode post, RuntimeInputContract x s →`
     `dispatch ACC_MEM_LO s = .err errCode post → errCode ≠ 0`).
  *(Note: `witness_allocOk_chainRefines` and `witness_readInput_chainRefines` currently name ELF/text arrays computed
  via `Compiler.ElfReplay`, whereas a deployed program's `Audit/` statement should bind literal `ByteArray` constants
  so `Compiler.ElfReplay` never enters the statement.)*

### 1.4 Rust → Lean Reading Primer (for Solana Engineers)

You do **not** need to read proof tactics (`by ...`) to audit a `lean-svm` specification. Read only `structure`,
`inductive`, `def`, and the *type* (before `:=`) of each `theorem`:

| Lean 4 syntax | Rust / Solana mental model | What an auditor checks |
|---|---|---|
| `structure S where f : T` | `struct S { f: T }` | Field types, units (`UInt64` lamports/atoms vs unbounded `Nat`), and omitted fields |
| `inductive E \| a (x : T) \| b` | `enum E { A(T), B }` | Exhaustive variants (e.g., `SBPF.Insn`, `SvmStep`) |
| `def f (x : T) : U := body` | Pure `fn f(x: T) -> U` | Executable specification — check exact offsets, little-endian width, overflow/wrapping |
| `SolanaM α` (`SvmState → SvmStep α`) | `Result<T, u64>` carrying post-state `SvmState` | `.ok a s'` = success with `s'`; `.err code s'` = abort with `s'` (`runEntry` maps `0 → Err.customBase`) |
| `Prop` / `∀ x, P x → Q x` | Boolean assertion quantified over all inputs | Check **preconditions** (`P x`): overly strong `P` makes `∀` vacuous! |
| `∃ w, P w` | Witness existence | Must be paired with a concrete witness (e.g., `Witnessed` / `#audit_check`) proving `P` is satisfiable |
| `theorem t : Statement := by ...` | Kernel-checked proof of `Statement` | **Read `Statement` only** — skip everything after `:=` (Lean's kernel verifies it under standard axioms) |
| `UInt64` vs `Nat` / `Int` | `u64` (mod $2^{64}$ wrap!) vs `BigUint` / `BigInt` | Watch `a + b` on `UInt64` (wraps!) vs `a.toNat + b.toNat < 2^64` (checked no-overflow) |
| `a && b` / `p ∧ q` | `&&` (`Bool`) vs logical AND (`Prop`) | Both mean conjunction (`a == b` is `Bool`, `a = b` is propositional equality) |

---

## 2. The Trusted Computing Base (TCB), Explicitly

Everything outside the Lean 4 proofs reduces to three explicit components, validated by differential testing
rather than formal proof:

1. **Solana sBPF v3 loader (`#124` TCB boundary):** the on-chain loader that parses ELF64 `.so` files, maps
   `.text` at `0x100000000` and `.rodata` at `rodataBase`, initializes `r1 = ACC_MEM_LO` and
   `r10 = sbpfInitStackSp`, and enforces sBPF v3 bytecode verification.
2. **Mainnet runtime behaviour (Agave / Firedancer):**
   - On-chain syscall execution, compute-unit metering, region-fault enforcement (SIMD-0460), and account commit /
     atomic rollback rules.
   - Hand-written Lean specifications for SPL Token v1 (`defaultCpiHandler` in [`LeanSVM/Runtime.lean`](LeanSVM/Runtime.lean))
     and Token-2022 (`token2022CpiHandler` in [`LeanSVM/Verify/Token2022Cpi.lean`](LeanSVM/Verify/Token2022Cpi.lean))
     versus the deployed mainnet SPL bytecode (`#109`). `Token2022Cpi.lean` models Token-2022 `TransferFeeConfig` /
     `TransferFeeAmount` fee withholding and `InitializeAccount3` extension initialization (lines 1468+); other
     Token-2022 extensions (e.g., `TransferHook`, confidential transfers) and SPL multisig authorities remain
     unmodeled.
   - What a called program that nobody has described may do
     ([`CpiPolicyNested`](LeanSVM/Verify/CpiPolicyNested.lean), assumed of the handler in every `EntryStep`): it
     changes only accounts passed as writable, takes no lamports from an account of the calling program, and an
     account that it (or a program it calls) hands over to the calling program arrives with zeroed data. The last
     rule is `set_owner` in Agave 4.4.1; the docstring names the source lines.
   - `TokenProgramRule` ([`TokenRule`](LeanSVM/Verify/TokenRule.lean)): the one rule about classic SPL Token. A token
     account changes only as the token program changes it: without the signature of its owner, delegate or close
     authority no token leaves it and its authorities and mint stay. It allows what the program does without them: an
     account can be credited, a mint with a freeze authority can freeze and thaw it (not wrapped SOL), the balance of
     wrapped SOL falls with a higher rent minimum, a multisig signs through its members, and anybody can empty an
     account of the System program or the incinerator. A live mint stays a mint, and one without a freeze authority
     never gets one. Read from `p-token@v1.0.0` (commit `a94dd19`), not proved from its bytecode.
     - `AgaveExternalIxStep.splTokenRule` assumes it of an instruction of the token program, and
       `AgaveExternalIxStep.assignSigned` that a PDA of the program that is the System program's does not come to
       another program (SHA-256, and the System program refuses owners that end in the PDA marker).
     - `CalleeKeepsTokenRule d rent cpi` ([`CallTokens`](LeanSVM/Verify/CallTokens.lean), a premise of
       `Handler.ran_signed_tokens`; a handler theorem assumes it only where it names it) assumes it of a called program
       that nobody has described, with all that it calls, on the accounts it may write. A multisig that
       it makes during the call counts as signed, unless it is at a PDA of ours.
     - The older relations over chains (`PlainExternalIxStep`, used by `ChainStep`, `InTxStep` and `ProgramAgaveStep`)
       speak only of chains whose token accounts are plain (`TokensPlain`): ordinary owner, no multisig, no freeze
       authority, wrapped SOL covering its rent minimum.
   - `AnswersIfRuns` ([`CalleeAnswers`](LeanSVM/Verify/CalleeAnswers.lean), only where a theorem names it): if the
     deployed program, run as an instruction on the accounts as they are at the call, would succeed and obey the
     account rules, then the call succeeds. The compute budget and the depth of calls are not checked; both are assumed
     to suffice.
   - Compiled-IR read-bounds VC (`lean-svm#136`): `checkDataLenBounds` runs in `certify` / `--certify`
     (status line; `--require-read-bounds` makes rejection fatal) and is emitted by `--dump-cert`.
     [`LeanSVM/Svm/ChainExt.lean`](LeanSVM/Svm/ChainExt.lean) pairs it with `ChainRefines`. It is an IR-level
     account-data fact for transactions without duplicate accounts: the duplicate-marker branch of the
     account walk is pruned because every slot's marker byte is `0xff` in that case. Behind the
     runtime-count `skipAccounts` loop of `Input.parse1`, `parse2` and `parse3`, instruction-data and
     `program_id` reads are checked against a guarded `ix_len`. Helper contracts are inferred from call
     sites, one per kind of call site
     ([`Examples/CounterReadBounds.lean`](Examples/CounterReadBounds.lean),
     [`Examples/TwoAccountReadBounds.lean`](Examples/TwoAccountReadBounds.lean)). Reported `NOT CERTIFIED`:
     handlers that reach `ix` through `Input.parse0`, that index data at a loop-variable offset, that
     call a helper containing CPI, or that step to later accounts through the outlined
     `AccountView.nextCursor` helper (as `Examples.CpiKeyResolution` does).
   - SIMD-0460 `data_len` read-bounds model (`percolator-lean#235`): base `Runtime.rawLoadU64` and
     `World.slotByte` remain total in the raw memory map for backward compatibility, while
     [`LeanSVM/Verify/Simd0460.lean`](LeanSVM/Verify/Simd0460.lean) and
     [`LeanSVM/Verify/Simd0460Bridge.lean`](LeanSVM/Verify/Simd0460Bridge.lean) provide the explicit Agave
     SIMD-0460 direct-mapping model (`StrictState` with shared tx-wide `txDelta`, `StrictM`,
     `StrictError.accessViolation`, `StrictDataReadSafe`, `StrictQuery`, `GrowthReserveIndependent`) where reads in
     `[data_len, data_len + 10240)` fault with `.accessViolation` unless grown via a writable program-owned store
     (`AccountRegion.store` within the shared 20 MiB transaction resize budget). Every `VerifiedHandlerN`
     whose `AccountSpec`s are `WellFormed` and whose `read` is bounded satisfies `Bounded` and
     `GrowthReserveIndependent` (`simd0460_read_safe`); any `VerifiedHandlerN` whose read is
     built via `StrictQuery` additionally satisfies `StrictDataReadSafe` (`strictDataReadSafe_of_strictQuery`).
     [`LeanSVM/Verify/HandlerReads.lean`](LeanSVM/Verify/HandlerReads.lean) (`Handler.behind_ignored`) proves for
     every `Handler` and `VerifiedHandlerN` with a `Bounded` theorem that the bytes behind an account's data never
     change what it decides, refusals included. It does not say that no such byte is read (`#136`).
     [`LeanSVM/Verify/Simd0460Test.lean`](LeanSVM/Verify/Simd0460Test.lean) proves the concrete distinguishing
     witness (an unguarded offset-8 read on an 8-byte account faults with `.accessViolation`, whereas a
     `dataLen >= 16` guarded handler cleanly returns `Err.accountDataTooSmall` and never faults) and a 2-account
     shared-budget exhaustion witness. Note that `Bounded` covers only the
     declared `read`; reads inside `after` lie outside it (negative contrast: `careless_not_bounded` in
     [`LeanSVM/Verify/HandlerReadsTest.lean`](LeanSVM/Verify/HandlerReadsTest.lean)).
3. **Lean 4 kernel & standard axioms:**
   - The Lean 4 type-checking kernel pinned in [`lean-toolchain`](lean-toolchain) (`leanprover/lean4:v4.36.0`) and
     the three standard axioms `[propext, Classical.choice, Quot.sound]` (`0` `sorry`, `0` `native_decide`,
     `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler` across audited namespaces; note that
     [`LeanSVM/Verify/CpiHeader.lean`](LeanSVM/Verify/CpiHeader.lean) line 51 uses `bv_decide` on a bitvector
     lemma and is imported by `LeanSVM/Verify.lean`).
   - Off-chain binary comparison (`cmp -s` is exact with no cryptographic assumption; `sha256sum` adds standard
     SHA-256 collision resistance).

**Differential testing covering the TCB:**
- `./scripts/build-and-test.sh` & [`svm-runner/`](svm-runner/): compiles example programs, checks reproducible
  `.so` output (`cmp -s` / `sha256sum`), and runs happy-path and rejection/fault transactions on real
  **LiteSVM `0.18.2` / Agave `4.x` (sBPF v3)**.
- `./scripts/check-replay.sh`: tests positive and negative replay/fault cases across stack allocation, sysvars,
  helper walks, dynamic account offsets, mutated ELF bytes, and insufficient fuel.

---

## 3. What Is NOT Audited

Because Lean 4's kernel checks every proof term and translation-validation soundness theorem, **none of the
following needs human audit** (0 audit LOC once a program's top statement is `ChainRefines`):

- **The compiler & every pass:** `Lower.lean` (LCNF Mono extraction & lowering), `Optimize.lean` (all 5 SSA
  optimization passes + dead-helper pruning), `RegAlloc.lean`, `CodeGen.lean`, `SBPF/ELF.lean` (`assemble`,
  `emitElf`, `encodeInsn`), and `SBPF/Peephole.lean` (bypassed by `--certify`).
- **All translation validators & replay certificates:** `validateLowerProgramABI*`, `validateOptProgram`,
  `validateMachineProgram`, `checkSpillProgFrame`, `SpillSafe`/`SpillTransfer`/`SpillReachability`/`SpillCertSynth`,
  `LowerRegFacts`, `LowerNarrowMask`, `LowerHelperABI`, `LowerProgramReplay`, `OptimizeReplay`, `MachineReplay`,
  `ElfReplay`, `CertificateSHA256*`, `FullCursorReplayCertificate`, `CheckedArtifact`, `CursorRuntimeInput`,
  `CursorSourceObligations`, `CheckedCursorRuntimeObligations`, `RuntimeAdmissibility`, and `ArtifactBinding`.
- **All proof bodies:** every `theorem` body in `LeanSVM/Compiler/*`, `LeanSVM/SBPF/*`, `LeanSVM/Verify/*`,
  `LeanSVM/Svm/*`, and every program's `Proofs/` directory.

The ideal architecture (demonstrated for `allocOkEntry` by `FullCursorReplayCertificate.toChainRefines` and
`witness_allocOk_chainRefines`, modulo replacing computed `ElfReplay` terms with literal `ByteArray` constants
and eliminating the remaining 26–35 LOC of compiler-module helper dependencies listed in §1.2) keeps compiler
passes and validators strictly inside kernel-checked proof terms.

---

## 4. How to Check

### 4.1 Build & Automated Hygiene / Audit-Checker Gates

```bash
# 1. Full zero-warning, panic-aborting Lean 4 kernel build
LEAN_ABORT_ON_PANIC=1 lake build --wfail

# 2. Exhaustive axiom & statement-hygiene audit (strictly [propext, Classical.choice, Quot.sound])
LEAN_ABORT_ON_PANIC=1 lake build --wfail LeanSVM.Verify.HygieneCheck LeanSVM.Svm.CheckerTest

# 3. Direct strict check of CheckerTest (#audit_check positive/negative suites + Svm.* axiom audit)
lake env lean -DwarningAsError=true LeanSVM/Svm/CheckerTest.lean

# 4. Mandatory independent Lean 4 kernel replay over full transitive `.olean` closures (`lean-svm#130`)
#    (catches any upstream `.olean` forged with `debug.skipKernelTC`, which `lake build` does not re-check on import)
./scripts/check-kernel.sh LeanSVM.Svm.CheckerDeclTest LeanSVM.Svm.CheckerTest \
  LeanSVM.Verify.DslCheckedResultTest

# 5. Replay & differential suites (positive/negative ELF & LiteSVM execution)
./scripts/check-replay.sh
./scripts/build-and-test.sh
```

### 4.2 Manual Axiom Cross-Check (Without Trusting `Checker.lean`)

In any Lean file importing `LeanSVM.Compiler.StrictElfDischargeCursor` (or a program's `<Prog>.Proofs.Main`):

```lean
#check @LeanSVM.Svm.ChainRefines.of_assembledMachine
#print axioms LeanSVM.Svm.ChainRefines.of_assembledMachine

#check @LeanSVM.Compiler.StrictElfDischargeCursor.FullCursorReplayCertificate.toChainRefines
#print axioms LeanSVM.Compiler.StrictElfDischargeCursor.FullCursorReplayCertificate.toChainRefines

#check @LeanSVM.Compiler.StrictElfDischargeCursor.witness_allocOk_chainRefines
#print axioms LeanSVM.Compiler.StrictElfDischargeCursor.witness_allocOk_chainRefines

-- For any verified program <Prog>:
-- #check @<Prog>.Proofs.audit_complete        -- : <Prog>.Audit.AllPromises
-- #print axioms <Prog>.Proofs.audit_complete  -- strictly [propext, Classical.choice, Quot.sound]
```

Every output must list at most `[propext, Classical.choice, Quot.sound]` (no `sorryAx`, no `Lean.ofReduceBool`,
no `Lean.trustCompiler`).

### 4.3 Reproducible ELF Build vs. On-Chain Mainnet Dump

```bash
# 1. Build the certified sBPF v3 ELF (skips unverified whole-pass peephole optimization)
lake exe lean-svm build <Module.Name> <Module.Name.entrypoint> -o build/program.cert.so --certify

# 2. Check reproducibility across repeated builds
lake exe lean-svm build <Module.Name> <Module.Name.entrypoint> -o build/program.cert2.so --certify
cmp -s build/program.cert.so build/program.cert2.so && echo "REPRODUCIBLE"

# 3. Dump the deployed program from Solana mainnet and compare exact bytes + SHA-256
solana program dump -u mainnet-beta <PROGRAM_ID> mainnet.so
sha256sum build/program.cert.so mainnet.so
cmp -s build/program.cert.so mainnet.so && echo "EXACT BYTE-FOR-BYTE MATCH"
```

When `cmp -s` succeeds (and the literal `elfBytes` in the program's `ChainRefines` theorem equals
`build/program.cert.so`), the deployed mainnet binary is bound directly to the verified theorem.

---

## 5. Exact Current Gap List

Read this list honestly before relying on any end-to-end claim:

1. **Per-program `ChainRefines` residuals R1–R5 (`#124` / `#127`):**
   - `FullCursorReplayCertificate.toChainRefines`
     ([`StrictElfDischargeCursor.lean`](LeanSVM/Compiler/StrictElfDischargeCursor.lean))
     discharges `ChainRefines` without `hOk`/`hErr` refinement premises or `CheckedArtifact` in the statement, and
     `#129` restricted `hSrcObs`/`hErrNz` to `RuntimeInputContract` (witnessed on both `allocOkEntry` and
     input-reading `readInputEntry` via `witness_readInput_chainRefines`).
   - Open residuals before real Percolator ELFs discharge `ChainRefines` end-to-end:
     - **R1 (closed in-Lean cert + facts-as-data):** only toy witnesses (`allocOkEntry`, `readInputEntry`) have
       closed kernel-checked `FullCursorReplayCertificate` terms today (and still name `Compiler.ElfReplay` terms
       rather than literal `ByteArray` constants). Passing register/narrow facts and ABI tables as data makes
       chunked lowering node checks and `.text` encoding feasible, while per-block `checkNarrowFacts` and the
       optimizer, machine, spill, and cursor-bundle validators remain open (`#127`).
     - **R3 (`HostSafePriv` beyond toys):** discharging `HostRespectsPrivate` for real syscall-heavy handlers
       (`invoke_signed_c`, `sol_sha256`, `try_find_pda`).
     - **R4 (`CursorSourceObligations`):** quantifier fixed (`#129`), but per-program source scratch/bump/load-bound
       proofs remain open beyond the two witnesses.
     - **R5 (`SourceCorrespondenceOn`):** proving `MetaM` `Lower.lean` LCNF extraction matches `MonoProgram` per
       program.
2. **Native `--certify` execution & unverified peephole pass (`#124` / `#127`):**
   - Production Percolator builds currently run `lake exe lean-svm certify ...` as native compiled code (a trust
     level comparable to `native_decide`), rather than kernel-checking a closed `FullCursorReplayCertificate` term
     with `decide` inside Lean.
   - `--certify` currently skips the peephole pass — restoring and composing `verifiedPeepholeOptimize_sound`
     through `of_assembledMachine` (and dropping or proving `bbValueTrackPass`) is tracked in `#127`.
3. **Declarative `Dsl*` kits & Checker boundary (`#130`, `#132`, `#133`):**
   - `LeanSVM/Program.lean` imports what a program is declared with (`#210`), while `LeanSVM/Svm/Checker.lean` enforces Rule 2 over
     that surface (`#133`), and `scripts/check-kernel.sh` replays `.olean` closures independently with `leanchecker`
     (`#130`). Downstream programs still need to migrate all remaining manual entrypoints onto certified `dsl_entry`.
4. **Remaining Percolator ELFs on `--check-spill` (`#110`):**
   - **4 / 12** real Percolator ELFs currently pass `--check-spill` with 0 errors: `EvilMatcher`, `LimitMatcher`,
     `GovernanceModule`, and `InsuranceModule`.
   - Exact remaining blockers on the next ELFs:
     - `EwmaOracle`: **3** access errors (dynamic ring-buffer offset `dataPtr + idx * 48 + 200` in
       `fn_2_:bb125`, `fn_2_:bb277`, `fn_9_:bb161`).
     - `RewardModule`: **4** access errors (`fn_5_` `callerBox 28` + `fn_29_` 3 dynamic TLV `dataPtr + cursor`
       reads; 31 / 33 helpers clean).
     - `IncentivesModule` & `OracleAdapter`: `fn_2_` (`skipOneAccount`) dirty-caller `entryClean = false`
       convergence.
     - Remaining ELFs (e.g. updated PropAmm `Matcher`, `Core`): dynamic loop/offset bounds and multi-helper
       synthesis.
5. **Uncomposed stage theorems & spec-surface refactors (`#124` / `#127`):**
   - ~505 standalone stage-soundness theorems remain in `LeanSVM/Compiler/*` (beyond `assemble_sound` and the
     `FullCursorReplayCertificate.toChainRefines` chain); they should be either composed into the single end-to-end
     path or pruned.
   - `LeanSVM/Svm/Spec.lean` is a clean-room account-DB DSL not yet unified with Percolator's `Verify/World` +
     `Query` stack (the planned 8-file `Svm/Spec` split is tracked in `#127` / `PLAN.md` §4).
   - Spec-surface refactors (`SURFACE.md` §4 / `PLAN.md`) remain open to shrink MIN-A from `2,388` toward `1,394`
     LOC: narrowing `solanaSyscallSem` to the 5 shipped syscalls (`-536`), decoupling `defaultCpiHandler` from
     `SvmMeta`/`serializeTx` defaults (`-412`), aliasing `CryptoPda.sha256 := Sha256.hash` (`-118`), and replacing
     string-label jumps in `RawDecoder` with raw offsets (`-18`).
