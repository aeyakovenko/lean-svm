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
| [`LeanSVM/Svm/Decl.lean`](LeanSVM/Svm/Decl.lean) | 84 / 40 | Declarative handler & query boundary (`Query`, `VerifiedHandler`, `VerifiedHandler2`, `VerifiedCpiHandler2`, `VerifiedCloseHandler`, `Witnessed`, `WitnessKit`) | Statements once |
| [`LeanSVM/Svm/WitnessKit.lean`](LeanSVM/Svm/WitnessKit.lean) | 285 / 205 | Concrete byte-buffer and `Chain` constructors (`mkZeroBytes`, `patchFieldList`, `mkChain`) | Definitions once |
| [`LeanSVM/Svm/Checker.lean`](LeanSVM/Svm/Checker.lean) | 1,313 / 1,158 | CI audit-boundary checker (`#audit_check`, `#audit_report`) | Once (or cross-check manually via §4.2) |

### 1.2 Full Bytes-Chain Semantic Files (Read Once for `ChainRefines`)

In each file below, **only definitions and statement types** enter the audit surface; theorem proof bodies
are kernel-checked and contribute **0 audit LOC** (exact declaration-level keep/move classification in
`percolator-cli` `proof-ledger/lean-svm-surface/SURFACE.md` §5):

| Subsystem | Files | Total / Code LOC | Audited Semantics (definitions only) |
|---|---|---:|---|
| **sBPF v3 ISA & raw bytecode machine** | [`SBPF/ISA.lean`](LeanSVM/SBPF/ISA.lean), [`SBPF/RawDecoder.lean`](LeanSVM/SBPF/RawDecoder.lean), [`SBPF/AssembleSound.lean`](LeanSVM/SBPF/AssembleSound.lean), [`Compiler/ProgramMachine.lean`](LeanSVM/Compiler/ProgramMachine.lean), `RodataMirror` in [`Compiler/ProgramRefinement.lean`](LeanSVM/Compiler/ProgramRefinement.lean), ISA block of [`Compiler/Proofs.lean`](LeanSVM/Compiler/Proofs.lean) | 1,965 / 1,679 (+ `RodataMirror` in `ProgramRefinement.lean` & ~149 ISA def LOC in `Proofs.lean`) | `Reg`/`Insn`/`AluOp`/`JmpCond`/`MemSize`, `decodeWordAt`/`decodeInsnAt`/`syscallOfHash` (looks up `knownSyscallHashes` directly without reaching `murmur3_32`), `execInsnChecked`, `MachineState`/`CallFrame`/`initState`, `RodataMirror` (`ProgramRefinement.lean:2093`), `rawStepAt`/`rawMachineRun`/`RawMachineHalts` |
| **ELF64 sBPF v3 readback** | [`SBPF/ElfReadback.lean`](LeanSVM/SBPF/ElfReadback.lean) | 1,303 / 63 audited defs (+ universal readback theorem) | `checkRodataTable`, `elfReadLE`, `verifyCertifiedElfBytes` (header magic, `e_machine = 247`, `e_flags = 3`, `e_entry = 0x100000000`, `PT_LOAD` `.text`/`.rodata` segments, `.text` section header; imports only `LeanSVM.Compiler.IR` for `RodataTable`). Also proves `verifyCertifiedElfBytes_assembled` once universally for `elfHeaderPrefix rodata text.size ++ text ++ elfSectionSuffix rodata text.size` (0 audited LOC added; eliminates the 29.7 GB per-program kernel OOM). |
| **Serialization ABI, account model & runtime contract** | [`Types.lean`](LeanSVM/Types.lean), [`Input.lean`](LeanSVM/Input.lean), [`Verify/Layout.lean`](LeanSVM/Verify/Layout.lean), [`Compiler/LowerObservation.lean`](LeanSVM/Compiler/LowerObservation.lean), [`Compiler/EntrypointSemantics.lean`](LeanSVM/Compiler/EntrypointSemantics.lean), [`Compiler/ExecutionContract.lean`](LeanSVM/Compiler/ExecutionContract.lean), [`Verify/World.lean`](LeanSVM/Verify/World.lean) | 5,862 / 4,793 | `Ptr`/`Pubkey`/`Err`, `ABI.*`/`ACC_MEM_LO`/`STACK_MEM_LO`/`STACK_MEM_HI`, `ValidSerializedInput` (`Layout.lean:143`), `Input`/`Output`/`observeHost`, `InputRep`/`RuntimeInputContract`/`sbpfInitStackSp`/`serializeTxWithCpiSp`/`AccMemEq`/`machineSvmState`/`CommitSlotsInAccMem`, `Chain`/`TxAccMeta`/`serializeTx`/`commitTx` |
| **Syscalls, cryptography & CPI specifications** | [`Runtime.lean`](LeanSVM/Runtime.lean), [`CPI.lean`](LeanSVM/CPI.lean), [`Verify/ChainExt.lean`](LeanSVM/Verify/ChainExt.lean), [`Compiler/CompileProofs.lean`](LeanSVM/Compiler/CompileProofs.lean), `IRSyscallSem` in [`Compiler/ProgramRefinement.lean`](LeanSVM/Compiler/ProgramRefinement.lean), [`Sha256.lean`](LeanSVM/Sha256.lean), [`Keccak256.lean`](LeanSVM/Keccak256.lean), [`Blake3.lean`](LeanSVM/Blake3.lean), [`Ed25519.lean`](LeanSVM/Ed25519.lean) | 7,916 / 6,325 (+ `IRSyscallSem` at `ProgramRefinement.lean:1214`) | `SvmState`/`SolanaM`/`SolanaM.runEntry`, `sys*` handlers, `defaultCpiHandler`, `CpiInvocation`/`decodeCpiInvocation`/`cpiWriteWindowOf`/`sysInvokeSignedC` (all in `Runtime.lean`), stack-allocated SPL/Token-2022/System CPI callers (`CPI.lean`), `VerifyCpiHandler` (`ChainExt.lean:46`), `SvmMeta`/`IRSyscallSem`/`solanaSyscallSem`, pure `Sha256`/`Keccak256`/`Blake3`/`Ed25519` |
| **Declarative handler DSL** *(only when promises are stated on handlers)* | [`Verify/Query.lean`](LeanSVM/Verify/Query.lean), [`Verify/VerifiedHandler.lean`](LeanSVM/Verify/VerifiedHandler.lean), [`Verify/VerifiedCpiHandler.lean`](LeanSVM/Verify/VerifiedCpiHandler.lean) | 2,742 / 2,311 | `Query`, `AccountSpec`, `VerifiedHandler`/`VerifiedHandler2`, `VerifiedCpiHandler2`/`VerifiedCloseHandler` |

**Measured declaration-level audit surface (`SURFACE.md` §3):**
- Legacy `CheckedArtifact` + `CheckedCursorRuntimeObligations` statements reach **18,107 LOC** (12,680 LOC compiler).
- Restating over `ChainRefines` (with literal `ByteArray` ELF/text/rodata constants) cuts the lean-svm statement
  closure to **5,039 LOC** (promises + link), **3,981 LOC** (chain vocabulary + 12 entrypoints), or **2,423 LOC**
  (MIN-A, promises over machine outcomes), with 26–35 LOC of remaining compiler-module helper dependencies
  (`IRSyscallSem`, `Proofs.writeByte`/`zeroExt32`, `RawDecoder` jump-label helpers, and `RodataTable` from
  `Compiler.IR` in `ElfReadback.lean`).
- Extracting `LeanSVM/SBPF/ElfReadback.lean` (importing only `LeanSVM.Compiler.IR`, zero `Compiler.Validate`) and
  moving `AccMemEq`/`machineSvmState`/`CommitSlotsInAccMem` to `ExecutionContract.lean` cut `LeanSVM/Svm/Chain.lean`'s
  transitive import closure from **118 modules (129,523 LOC) to 45 modules (55,016 LOC)** — removing **73
  compiler/certifier modules (-74,507 LOC, -57.5%)**, including `CertifyBase`, `Driver`, `SpillSafe`, `SpillTransfer`,
  `SpillReachability`, `SpillCertSynth`, `OptimizeEndToEnd`, `CheckedArtifact`, and `CertifiedProgramAuto`.
  (`LeanSVM/Svm/Chain.lean` still transitively imports `AssembleSound`, `ProgramRefinement`, and `ExecutionContract`
  for `RawMachineHalts`, `RodataMirror`, and `RuntimeInputContract`.)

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
  5. `hSrcObs : ∀ x, x.initStackSp = sbpfInitStackSp → CursorSourceObligations ... x`, and
  6. nonzero dispatch error codes (`hErrNz : ∀ s errCode post, dispatch ACC_MEM_LO s = .err errCode post → errCode ≠ 0`).
  *(Note: the concrete witness `witness_allocOk_chainRefines` currently names `cursorWitnessElf` and
  `cursorWitnessText.bytes`, which are computed via `Compiler.ElfReplay`; a deployed program's `Audit/`
  statement should bind literal `ByteArray` constants so `Compiler.ElfReplay` never enters the statement.)*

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
   - Known model divergence (`percolator-lean#235`): unguarded raw loads (`rawLoadU64`) read total zero-padded
     memory in the model whereas Agave faults on unmapped/out-of-bounds accesses. Verified handlers mitigate this
     via `Query.Close.Bounded`, `Query.Update2.Bounded`, and `Query.CpiUpdate2.Bounded`; note that
     `Query.CpiUpdate2.Bounded` ([`LeanSVM/Verify/QueryCpiUpdate.lean`](LeanSVM/Verify/QueryCpiUpdate.lean) lines
     32–36) covers only `u.read` and explicitly excludes continuation reads inside `u.after` (see the negative
     contrast `unguarded_not_bounded` in [`LeanSVM/Verify/QueryCpiUpdateWitness.lean`](LeanSVM/Verify/QueryCpiUpdateWitness.lean)).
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
  LeanSVM.Verify.DslCheckedResultTest LeanSVM.Verify.DslCheckedResultCpiTest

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

1. **Per-program `ChainRefines` premises & closed-certificate discharge:**
   - `FullCursorReplayCertificate.toChainRefines` and `witness_allocOk_chainRefines`
     ([`StrictElfDischargeCursor.lean`](LeanSVM/Compiler/StrictElfDischargeCursor.lean)) discharge `ChainRefines`
     from a closed `FullCursorReplayCertificate` without `hOk`/`hErr` machine-refinement premises or
     `CheckedArtifact` in the statement, and re-index `x.privateRegion` automatically via
     `checkedCursorRuntimeObligations_of_contract`.
   - `toChainRefines` still requires its six explicit proof-side hypotheses (§1.3: the four assembly checks,
     rodata bound, `HostRespectsPrivate` CPI privacy, `SourceCorrespondenceOn RuntimeInputContract`, `hSrcObs`
     `CursorSourceObligations` for stack-matching inputs, and nonzero error codes `hErrNz`), and callers must
     independently prove `ChainExecSpec` / `cpiTcb` non-vacuity.
   - Today, only the concrete `allocOkEntry` witness (`witnessFullCursorCert`, `stackAllocBytes = 16`) has a
     closed, kernel-checked `FullCursorReplayCertificate` + `SourceCorrespondenceOn` + `CursorSourceObligations`
     proof in Lean (and its statement still references `cursorWitnessElf`/`cursorWitnessText.bytes` defined via
     `Compiler.ElfReplay` rather than literal byte arrays). Discharging real Percolator programs through
     `toChainRefines` still requires (a) reifying a closed `FullCursorReplayCertificate` term with literal ELF
     bytes per program and (b) discharging `SourceCorrespondenceOn` (`MetaM` `Lower.lean` extraction ↔
     `MonoProgram`) and `CursorSourceObligations` (`MonoStepStar` scratch/bump/load bounds) per program.
2. **Native `--certify` execution (`#124`):**
   - Production Percolator builds currently run `lake exe lean-svm certify ...` as native compiled code (a trust
     level comparable to `native_decide`), rather than kernel-checking a closed `FullCursorReplayCertificate` term
     with `decide` inside Lean.
3. **Remaining Percolator ELFs on `--check-spill` (`#110`):**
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
4. **Uncomposed stage theorems & spec-surface refactors (`#124`):**
   - ~505 standalone stage-soundness theorems remain in `LeanSVM/Compiler/*` (beyond `assemble_sound` and the
     `FullCursorReplayCertificate.toChainRefines` chain); they should be either composed into the single end-to-end
     path or pruned.
   - `LeanSVM/Svm/Spec.lean` is a clean-room account-DB DSL not yet unified with Percolator's `Verify/World` +
     `Query` stack.
   - Three spec-surface refactors (`SURFACE.md` §4) remain open to shrink MIN-A from `2,423` to `1,526` LOC:
     decoupling `defaultCpiHandler` from `SvmMeta`/`serializeTx` defaults (`-412`), narrowing `solanaSyscallSem`
     to used syscalls (`-467`), and replacing string-label jumps in `RawDecoder` with raw offsets (`-18`).
