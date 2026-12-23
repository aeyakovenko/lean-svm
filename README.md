# `lean-svm` — Native Lean 4 → Solana sBPF v3 Optimizing Compiler Toolchain

> **⚠️ Educational & Research Purposes Only — Not Audited for Production Use**
>
> This software, compiler toolchain, formal proofs, and example programs are provided **strictly for educational and research purposes**. They have **not** undergone an independent third-party security audit and are **not** intended for production deployment or custody of real user funds. Formal proofs cover only the explicitly stated models and properties and do not guarantee the absence of bugs in unmodeled runtime boundaries, compiler passes, or downstream integrations. Use at your own risk — provided **"AS IS"** without warranty of any kind under the [Apache License 2.0](LICENSE).

`lean-svm` is a **native, zero-dependency Lean 4 to Solana SVM (sBPF) compiler toolchain** that compiles formally verified Lean 4 programs **directly from Lean's monomorphic LCNF IR into minimal Solana sBPF ELF64 (`.so`) bytecode** — with **zero heap allocations**, **no C runtime**, **no LLVM**, and **no external Lean dependencies**.

Write Solana on-chain programs in Lean 4, prove mathematical and state-model invariants (lamport conservation, constant-product $k' \ge k$, LTV solvency, monotonic Dutch price decay, overflow rejection) with **zero `sorry`** and strictly `[propext, Classical.choice, Quot.sound]` across all theorems in the pure-kernel `HygieneCheck` namespaces (see [Axiom Footprint & Trust Boundaries](#formal-proofs-axiom-footprint--trust-boundaries) below; note that [`LeanSVM/Verify/CpiHeader.lean`](LeanSVM/Verify/CpiHeader.lean) uses `bv_decide` on a bitvector lemma and is imported by [`LeanSVM/Verify.lean`](LeanSVM/Verify.lean)), and compile Lean 4 entrypoints directly to sBPF v3 binaries that **beat hand-rolled `#![no_std]` Rust (`rustc` + LLVM 22 `-O3`)** on `.so` object size and compete closely on Compute Units (CUs).

---

## Benchmarks (Verified on Real LiteSVM `0.18.2` / sBPF v3)

### Head-to-Head: `lean-svm` (Lean 4, sBPF v3) vs Hand-Rolled `#![no_std]` Rust (Solana `rustc 1.95` / LLVM 22 `-O3 -C lto=fat -C strip=symbols`)

All Rust baselines are zero-dependency `#![no_std]` raw-pointer programs (leaner than Anchor and Pinocchio), compiled with Solana platform-tools `v1.58`, and executed on identical transactions in `litesvm`.

| Program | LeanSVM `.so` | Rust `-O3` `.so` | Size Advantage | LeanSVM CUs | Rust `-O3` CUs | Heap |
|---|---:|---:|---:|---:|---:|---:|
| **Noop** | **352 B** | 1,136 B | **3.23× smaller** | **2 CU** | 2 CU | 0 B |
| **Counter** (init / inc / add, owner+size hardened) | **1,256 B** | 1,696 B | **1.35× smaller** | **45 / 50 / 52 CU** | 27 / 32 / 37 CU | 0 B |
| **Vault** (3 accs + owner+alias+32B eq + `sol_log_`) | **1,952 B** | 2,304 B | **1.18× smaller** | **195 CU** | 177 CU | 0 B |
| **DutchAuction** (Token-2022 NFT + Clock + CPI + pinned IDs) | **7,832 B** | 12,984 B | **1.66× smaller** | **3,367 / 4,743 CU** | 3,167 / 4,806 CU | 0 B |

### Full Formally Verified DeFi & NFT Protocol Suite (SPL Token + SPL Token-2022 on LiteSVM)

| Program | Instructions | `.text` | Stack | Heap | `.so` Size | LiteSVM CUs | Formal Lean 4 Proofs |
|---|---:|---:|---:|---:|---:|---|---|
| [`Examples.Noop`](Examples/Noop.lean) | 2 | 16 B | 0 B | 0 B | **352 B** | 2 | `noop_always_succeeds` |
| [`Examples.Counter`](Examples/Counter.lean) | 115 | 920 B | 0 B | 0 B | **1,256 B** | 45 / 50 / 52 | `counter_increment_adds_one`, `counter_increment_overflow_rejected`, `counter_rejects_wrong_owner` |
| [`Examples.Vault`](Examples/Vault.lean) | 181 | 1,448 B | 0 B | 0 B | **1,952 B** | 195 | `vault_transfer_conserves_lamports`, `vault_rejects_insufficient_funds` |
| [`Examples.HashCheck`](Examples/HashCheck.lean) | 100 | 800 B | 56 B | 0 B | **1,304 B** | 413 | — *(syscall demo; NIST SHA-256 vectors proved in [`LeanSVM/Sha256.lean`](LeanSVM/Sha256.lean))* |
| [`Examples.Amm`](Examples/Amm.lean) (SPL + Token-2022) | 1,350 | 10,800 B | 384 B | 0 B | **11,136 B** | init 292, addLiq 4,761, swap 4,761, remLiq 4,779 | `amm_swap_preserves_k`, `amm_swap_never_drains_reserve` |
| [`Examples.Lending`](Examples/Lending.lean) (SPL + Token-2022) | 1,414 | 11,312 B | 384 B | 0 B | **11,648 B** | init 463, dep 1,812, bor 3,569, liq 5,084, rep 3,443 | `lending_repay_monotone`, `lending_healthy_cannot_be_liquidated`, `lending_initObligation_zero_inits_dirty_mem` |
| [`Examples.DutchAuction`](Examples/DutchAuction.lean) (Token-2022 NFT) | 937 | 7,496 B | 384 B | 0 B | **7,832 B** | create 3,367, buyNow 4,743 | `dutchPrice_bounded`, `dutchPrice_monotone` |
| [`Examples.BondingCurve`](Examples/BondingCurve.lean) (Token-2022 Mint/Burn) | 991 | 7,928 B | 304 B | 0 B | **8,264 B** | init 227, buy 5,032, sell 3,837 | `curve_buy_preserves_k`, `curve_sell_bounded_by_reserve` |

*(Notes: (1) For CPI programs, ~1,200–4,200 CUs of the transaction total come from the SPL Token / Token-2022 / System Program CPI executions themselves; LeanSVM program compute overhead is typically ~100–400 CUs. (2) Most `Examples/*` theorems prove properties of standalone `Nat` math helpers or `SvmState` helper functions rather than end-to-end equivalence of the compiled `entrypoint` binary — see Trust Boundaries below.)*

---

## Compiler Architecture

```
Lean 4 Source (.lean) + Kernel-Checked Proofs (Prop)
   │
   ▼  Lean 4 Elaborator & Kernel (erases all proofs, types, universes)
Lean 4 Monomorphic LCNF (`Lean.Compiler.LCNF.monoExt`)
   │
   ▼  LeanSVM.Compiler.Lower
      • Zero-cost erasure of `SvmState` ghost tokens, `Unit`, `Prop`
      • Scalar Replacement of Aggregates (SROA) for structs & slices
      • Unboxed `SvmStep` / `Option` / `Bool` / enums (0 heap objects)
      • Join-point continuation inlining (O(N) code size)
      • Tail-recursive functions → zero-call CFG loops
      • Call-site-count smart auto-outlining into 1-CU sBPF `call` functions
      • Automatic stack argument-packing for `> 5`-arg outlined helpers (up to 12 scalar params)
      • Reusable per-function out-pointer & arg-pack stack slots + high-water-mark frame reuse
   │
   ▼  LeanSVM.Compiler.Optimize (fixed-point SSA pipeline)
      • Copy & constant block-parameter propagation
      • SSA unsigned interval range analysis (`VRange`: safe `ALU32 → ALU64` promotion, redundant low-bit mask elimination, range-proven comparison/branch folding)
      • Constant folding & power-of-2 strength reduction (`mul/div/mod` → `lsh/rsh/and`)
      • Immediate operand folding (`binImm`, `storeImm` → `stdw`/`stw`/`sth`/`stb`) and constant-length `sol_memset_` inline expansion (`≤ 5` stores / `≤ 40 B`)
      • Address-offset & direct `r10` stack load/store folding (`[r10 - off]`)
      • Compare-and-branch fusion & operand flipping (`1 <= r` → `r >= 1`)
      • Local pure-ALU CSE, load-CSE, store-to-load forwarding, DCE, and interprocedural dead-helper elimination (`removeDeadHelpers`)
      • Constant-return AND variable-return exit-block tail-merging (eliminates hot-path error spills!)
      • Balanced O(log2 N) binary-search switch dispatch (`switchDispatchPass`)
      • Formally verified constant-edge & dispatch jump threading (`jumpThreadPass`) with strict SSA unique-def & live-param safety guards
   │
   ▼  LeanSVM.Compiler.RegAlloc
      • Loop-aware RPO block ordering + natural loop 10× use weighting
      • SSA constant rematerialization (`Loc.imm`, zero register pressure / zero spills)
      • Exact iterative backward `liveIn`/`liveOut` CFG liveness
      • Coalescing linear-scan allocator over sBPF `r0..r9` (`r6..r9` callee-saved across calls)
      • Lifetime-verified spill-slot recycling (0 stack bytes when no spills or stack buffers)
   │
   ▼  LeanSVM.Compiler.Validate (formally verified Translation Validator)
      • Mandatory post-optimize strict-SSA unique-def + CFG/call-target/shift-immediate check (`checkProgramCFG`, `checkFuncSSA`)
      • Mandatory post-RegAlloc allocation & live-range interference certificate (`checkAllocCert`)
      • Mandatory post-Peephole sBPF v3 legality verifier (`checkSbpfProgram` — forbids `SUB64_IMM`/`SUB32_IMM`, verifies all jump/call/stack bounds)
      • Certifies frame bounds (`≤ 4096 B`), spill-slot disjointness from user `stackAlloc` buffers,
        `r5` scratch safety, callee-saved call preservation, and pairwise live-range non-interference
   │
   ▼  LeanSVM.Compiler.CodeGen + LeanSVM.SBPF.Peephole
      • Commutative 2-address operand swapping (1 insn instead of 3)
      • Cycle-safe parallel register/stack edge moves + zero-cost no-op edge elision
      • Basic-block register value tracking (`bbValueTrackPass` across constants & stack slots)
      • Branch-over-jump inversion, jump-to-exit forwarding, `mov+ldx` folding, `lddw` shrinking
   │
   ▼  LeanSVM.SBPF.ELF
      • Direct sBPF v3 ELF64 `.so` linker & serializer (`e_flags = 3`, static syscalls, 0 relocations)
      • Zero-copy contiguous RO sections (`Section::Borrowed`); dynamic tables omitted when unused
      • Pure, timestamp-free, bit-for-bit reproducible ELF emission (`compileEntrypointCertified_deterministic` / `compileEntrypoint_deterministic` + CI `cmp -s`/`sha256sum` verification)
```

---

## Project Layout

- [`LeanSVM/Types.lean`](LeanSVM/Types.lean) — Zero-copy `Ptr`, `AccountView`, `ByteSlice`, `Err`, and Solana ABI v1 offsets
- [`LeanSVM/Sha256.lean`](LeanSVM/Sha256.lean) — Pure, zero-dependency FIPS 180-4 SHA-256 with kernel-checked NIST test vectors (`""`, `"abc"`, 56B multi-block)
- [`LeanSVM/Runtime.lean`](LeanSVM/Runtime.lean) — Pure functional `SvmState` verification model + `@[noinline]` hardware/syscall intrinsics (exact `sol_memcmp_`, full 40B `sol_get_clock_sysvar`, byte-exact `sol_sha256`, and Agave write-protected `sol_invoke_signed_c` with built-in SPL Token / Token-2022 / System Program CPI handler + universal frame & mutation proofs)
- [`LeanSVM/Input.lean`](LeanSVM/Input.lean) — Demand-driven zero-copy account cursor, inline/auto-outlined 32-byte `pubkeyEq`/`pubkeyCopy`, checked arithmetic
- [`LeanSVM/Math.lean`](LeanSVM/Math.lean) — Overflow-safe 128-bit `mulDiv64` / `mulDiv64Ceil` (fast 64-bit path + loop-free Knuth Algorithm D `div128` shared 128-bit fallback) & Newton `isqrt64`, with kernel-checked exact 128-bit arithmetic + memory-frame specs (`mul128_split_exact`, `div128_exact`, `mulDiv64_ok_spec`, `mulDiv64Ceil_ok_spec`)
- [`LeanSVM/CPI.lean`](LeanSVM/CPI.lean) — Zero-heap stack-allocated `sol_invoke_signed_c` CPIs for **SPL Token**, **SPL Token-2022** (`TransferChecked`, `MintTo`, `Burn`, `InitializeAccount3`), PDA signing, and `SystemProgram` (`Transfer`, PDA-signed `Allocate`, PDA-signed `Assign`), plus formally verified canonical program-ID pinning (`checkSystemProg`, `checkTokenProg`, `checkTokenOr2022Prog`) and dirty-memory zero-initialization (`zeroWords`, `zeroWords_exact`)
- [`LeanSVM/Verify/`](LeanSVM/Verify.lean) — Reusable pure-kernel formal verification library (`Memory`, `Pure`, `Specs` with `Std.Do`/`mvcgen` `@[spec]` Hoare triples, `Footprint` with `WritesWithin`/`ReadsWithin` non-interference & bounded loops, `Layout` with `ValidSerializedInput`/`parse1..8_valid` & `FieldSpan` `decide` disjointness, `Cpi` with enforced Agave ownership/caller-frame isolation + `defaultCpiHandler` safety/liveness specs incl. `TransferChecked` & `InitializeAccount3` + satisfiable `PdaListDistinct`/`PdaTargetSeedUnique`/`IsOffCurvePda` + pigeonhole refutation `not_global_pda_injective`, and `World` with unforgeable Account-Database `Chain`/`serializeTx`/`commitTx`/`ChainTrace` + `VaultLedgerTrace` CPI bridge)
- [`LeanSVM/Svm/AccountsMacro.lean`](LeanSVM/Svm/AccountsMacro.lean) — Declarative `accounts` command
  (`import LeanSVM.Svm.AccountsMacro` or `LeanSVM.Svm.DeclExt`) generating `count : Nat` and `@[reducible]`
  `Fin n` account-index constants that compile byte-for-byte identically to numeric indices in `dsl_entry` handlers:

  ```lean
  accounts CloseEscrow := escrow, owner, dest

  def closeEscrow : VerifiedCloseHandler (Fin CloseEscrow.count) 0 UInt64 Unit where
    target   := CloseEscrow.escrow
    dest     := CloseEscrow.dest
    specs    := [(CloseEscrow.escrow, escrowSpec), (CloseEscrow.owner, authSpec),
                 (CloseEscrow.dest, wrSpec)]
    distinct := [(CloseEscrow.escrow, CloseEscrow.dest)]
    read     := Query.word CloseEscrow.escrow 8
    compute  := fun bal _slot => requireEq bal 0 ERR_NONZERO
    event    := fun _ slot _ lam => ⟨7, lam, slot, 0, 0⟩

  def closeEscrowEntry (input : Ptr) : SolanaM Unit :=
    dsl_entry closeEscrow getClockSlot Err.invalidAccountData input
  ```

  A close leaves nothing at the address: no lamports, no data, and the System program owns it again. Lamports sent
  there later in the same transaction do not bring the old record back (`lean-svm#199`). The address is free
  afterwards. A record that must be unique for good must not be closed, and at an ordinary address (not a PDA) the
  holder of its key can use it again, starting without data.
- [`LeanSVM/SBPF/`](LeanSVM/SBPF/) — Native sBPF v3 ISA encoder, Murmur3-32 hasher, disassembler, peephole & value-tracking optimizer, and ELF64 `.so` linker
- [`LeanSVM/Compiler/`](LeanSVM/Compiler/) — `IR`, `Lower`, `Optimize`, `RegAlloc`, **`Validate`**, `CodeGen`, `Driver`, **`Certify`**, **`Proofs`**, **`LowerProofs`**, **`OptimizeProofs`**, **`OptimizeForwardProofs`**, **`OptimizeEndToEnd`**, **`ProgramRefinement`**, and **`CompileProofs`** (0 `sorry`, 0 `bv_decide`, strictly `[propext, Classical.choice, Quot.sound]`)
  - **Large fact tables (`CheckedRegFacts` / `CheckedNarrowFacts`)**: certify them block by block with
    [`LowerFactsChunks.lean`](LeanSVM/Compiler/LowerFactsChunks.lean) (`certify_block_chunks K`,
    `certify_reg_func K`, `certify_narrow_func K`, `certify_out_summary K`). Tables, out-slot summaries
    and call-site lists are untrusted literals, and each `K`-block chunk is its own kernel-checked
    `decide +kernel` goal feeding `LowerProgramReplay.cursor_sound_checked`.
- [`.agents/skills/lean-svm-verification/SKILL.md`](.agents/skills/lean-svm-verification/SKILL.md) — Reusable agent & developer formal verification skill covering the 13-step ROI-ordered Solana verification methodology, anti-circularity & proof-hygiene rules, K=4 adversarial minority-leader bounds, the `svm_struct`/`svm_accounts`/Typed DSL howto (`references/`), and Section 5's modular proof architecture & build-reuse guide for proving fast at scale
- [`.agents/skills/svm-security-testing/SKILL.md`](.agents/skills/svm-security-testing/SKILL.md) — Reusable agent & developer security skill covering common SVM vulnerabilities (same-tx account revival, dirty-buffer init, owner/size/discriminator checks, spoofed `noop.so` CPIs, SPL/lamport self-transfer aliasing, share-pool inflation, and LiteSVM + `SvmState.mem` proof patterns)

---

## The Proof Chain (Lean Source → Shipped sBPF ELF)

Certified builds (`lake exe lean-svm build ... --certify`) emit and check the lowering, optimization, machine-refinement, and strict ELF image certificates for the shipped `.so` binary. A per-program `CheckedArtifact` connects a handler's Lean `SolanaM.runEntry` semantics to those exact ELF bytes (given explicit `SourceCorrespondence`, lowering refinement conditions, `RuntimeAdmissibility`, and `InputRep` premises), so a user can rebuild the ELF deterministically from a pinned commit, compare it byte-for-byte with `solana program dump -u mainnet-beta <PROGRAM_ID> mainnet.so`, and check the pinned SHA-256 digest and theorems covering those bytes.

### 1. Link-by-Link Chain

| Link | What It Establishes | Exact Theorem(s) & File(s) | Proved Once vs. Per Binary |
|---|---|---|---|
| **Source → Lowered IR** | Given `SourceCorrespondence` and lowering refinement conditions (or cursor-scratch reachability/boundary/frontier/clock hypotheses), the extracted `MonoProgram` + rodata refines the lowered `SbfIR` program (direct ABI preserving exact host state, or cursor-scratch ABI preserving `observeHost` and account memory); post-lowering CFG/SSA/stack/ABI well-formedness. | `validateLowerProgramABI_sound`, `validateLowerProgramABI_sound_at`, `validateLowerProgramABICursorScratch_sound_at`, `validateLowerProgramABICursorScratch_sound_replay` ([`LowerABIEndToEnd.lean`](LeanSVM/Compiler/LowerABIEndToEnd.lean)); `LowerProgramReplay.cursor_sound`, `LowerProgramReplay.cursor_sound_checked` ([`LowerProgramReplay.lean`](LeanSVM/Compiler/LowerProgramReplay.lean)); `certifyLoweredProg_sound` ([`OptimizeProofs.lean`](LeanSVM/Compiler/OptimizeProofs.lean)) | Soundness theorems proved **once** universally; validator/replay certificate (`validateLowerProgramABI*` / `LowerProgramReplay`) checked **per binary** (`SourceCorrespondence` & lowering conditions proved per handler). |
| **Lowered IR → Optimized IR** | Whole-program SSA optimization trace (all forward passes, constant/copy/range/CSE/store-to-load/jump-threading, `removeDeadHelpers`, plus exact `.rodata` and `stackAllocBytes`) preserves IR semantics. | `validateOptProgram_sound`, `validateOptProgram_solana_sound`, `validateFuncOptTrace_sound`, `checkForwardOptStep_sound` ([`OptimizeEndToEnd.lean`](LeanSVM/Compiler/OptimizeEndToEnd.lean)) | Soundness proved **once** universally; `validateOptProgram` trace checked **per binary**. |
| **Optimized IR → Machine Instructions** | Given `RuntimeAdmissibility`, register allocation, parallel edge moves, calling convention, and sBPF v3 codegen refine the optimized IR onto `ProgramMachine` (`certifiedInsns`), and all memory accesses stay disjoint from live/ancestor spill slots and within valid sBPF stack frames. | `validateMachineProgram_sound` ([`ProgramEndToEnd.lean`](LeanSVM/Compiler/ProgramEndToEnd.lean)); `evalIRStmt_refines_emitStmt_spill`, `emitParallelLocMoves_refines_bindBlockParams`, `emitParallelLocMoves_refines_callArgs` ([`ProgramRefinement.lean`](LeanSVM/Compiler/ProgramRefinement.lean)); `MachineReplay.sound`, `MachineReplay.emission_eq` ([`MachineReplay.lean`](LeanSVM/Compiler/MachineReplay.lean)); `reach_access_disjoint_frameSpills`, `reach_access_disjoint_frameSpills_walk`, `frameSafe_of_frameSpill` ([`SpillReachability.lean`](LeanSVM/Compiler/SpillReachability.lean)); `ReplaySpills.replay_sound` ([`ReplaySpills.lean`](LeanSVM/Compiler/ReplaySpills.lean)) | Refinement & spill-safety theorems proved **once** universally; `validateMachineProgram`, `MachineReplay`, and spill certificates checked **per binary**. |
| **Instructions → ELF Bytes (Writer & Decode Link)** | (a) **Per-binary ELF readback & byte equality:** `SBPF.assemble` encodes `insns` to `asm.bytes`, `verifyCertifiedElfBytes` checks the strict sBPF v3 header (`e_flags = 3`, `e_entry = 0x100000000`), PHDRs, rodata at `elfRodataBase` (VA `8` when nonempty, zero-padded), and named `.text` = `asm.bytes`, and `SBPF.emitElf` matches `elfBytes` byte-for-byte.<br>(b) **Universal `.text` decode & execution round-trip:** for every assembled instruction stream with 4-bit registers, decoding every non-label slot of `asm.bytes` recovers `expectedDecodedInsn` (with resolved labels & rodata addresses); under unique labels, register bounds, Int32 call-offset bounds, syscall collision freedom, and matching rodata base, raw word execution `RawMachineHalts` is weakly bisimilar to `MachineHalts`. | (a) `checkElfImage_sound`, `checkCertifiedImage_sound`, `CertifiedImage` ([`CertifiedImage.lean`](LeanSVM/Compiler/CertifiedImage.lean)); `verifyCertifiedElfBytes` ([`CertifyBase.lean`](LeanSVM/Compiler/CertifyBase.lean)); `CheckedArtifact.insnsEq`, `CheckedArtifact.certifiedImage`, `CheckedArtifact.loadedArtifact` ([`CheckedArtifact.lean`](LeanSVM/Compiler/CheckedArtifact.lean)); `artifact_of_certifiedImage`, `ArtifactBinding` ([`CertifiedAdmissibility.lean`](LeanSVM/Compiler/CertifiedAdmissibility.lean)); `ElfReplay.certifiedImage`, `ElfReplay.artifactBinding` ([`ElfReplay.lean`](LeanSVM/Compiler/ElfReplay.lean)).<br>(b) `decode_at_assemble` ([`AssembleBridge.lean`](LeanSVM/SBPF/AssembleBridge.lean)); `assemble_sound` ([`AssembleSound.lean`](LeanSVM/SBPF/AssembleSound.lean)) | **(a)** `checkElfImage_sound` / `artifact_of_certifiedImage` proved **once**, while `checkCertifiedImage` / `ElfReplay` is checked **per binary**.<br>**(b)** `decode_at_assemble` and `assemble_sound` (`MachineHalts ↔ RawMachineHalts`) proved **once universally** under the stated assembly well-formedness premises. |
| **Composed Per-Program Theorem** | Given `SourceCorrespondence`, lowering refinement conditions (or cursor-scratch hypotheses), `RuntimeAdmissibility`, and `InputRep`, binds a handler's `SolanaM.runEntry` semantics directly to an environment-independent `CheckedArtifact` (exact ELF bytes, byte size, and pure FIPS 180-4 SHA-256 hex digest), proving fault-freedom, determinism, and return-code/account-memory equality (exact `finalHost` for direct ABI; `observeHost` equality for cursor-scratch ABI). | `CheckedArtifact.checked_runtime_outcome`, `CheckedArtifact.checked_runtime_outcome_cursor` ([`CheckedArtifact.lean`](LeanSVM/Compiler/CheckedArtifact.lean)); `strict_runtime_outcome`, `strict_runtime_outcome_cursor`, `strict_runtime_outcome_of_checked` ([`CertifiedAdmissibility.lean`](LeanSVM/Compiler/CertifiedAdmissibility.lean)); `fullCursorReplay_to_checkedArtifact`, `fullCursorReplay_to_checkedArtifact_on` ([`StrictElfDischargeCursor.lean`](LeanSVM/Compiler/StrictElfDischargeCursor.lean)); `validated_cursorScratch_refines_machine_obs` ([`CertifiedEndToEnd.lean`](LeanSVM/Compiler/CertifiedEndToEnd.lean)). Downstream example: Percolator's `certified_insuranceModule_withdraw_sound` (via `CheckedArtifact` + `StrictElfDischarge*`). | Composition theorems proved **once** universally; instantiated **per program** against the handler's concrete `CheckedArtifact` (e.g. `CheckedCounter`, `witness_cursor_strict_discharge`, or downstream protocol handlers). |

*(Note: `CheckedArtifact` binds exact byte equality `a.elfBytes = art.result.elfBytes` alongside `sha256Hex` — hash equality is never used to deduce byte equality, so the chain needs no cryptographic collision-resistance assumption.)*

### 2. Reproducible Build & Mainnet Byte-for-Byte Comparison

Certified compilation is pure and timestamp-free (`compileEntrypointCertified_deterministic` in [`LeanSVM/Compiler/CertificateArtifact.lean`](LeanSVM/Compiler/CertificateArtifact.lean), for a fixed environment, entry, and certification mode). To rebuild byte-identical ELFs from a pinned commit and verify them against an on-chain Solana mainnet program:

```bash
# 1. Check out the pinned repository commit (toolchain pinned in lean-toolchain & lake-manifest.json)
git checkout <PINNED_COMMIT>
cat lean-toolchain          # leanprover/lean4:v4.36.0

# 2. Build the compiler and check all Lean proofs & hygiene gates
lake build
lake build LeanSVM.Verify.HygieneCheck

# 3. Rebuild the certified ELF deterministically (--certify skips unverified whole-pass peephole)
lake exe lean-svm build <Module.Name> <Module.Name.entrypoint> -o build/program.cert.so --certify

# Optional: verify the built ELF against a fresh certified compile & certificate checks
lake exe lean-svm certify <Module.Name> <Module.Name.entrypoint> --check-frame-layout build/program.cert.so

# 4. Dump the deployed program from Solana mainnet and compare byte-for-byte + against the pinned CheckedArtifact digest
solana program dump -u mainnet-beta <PROGRAM_ID> mainnet.so
sha256sum build/program.cert.so mainnet.so   # must match CheckedArtifact.digest_eq (<PINNED_SHA256_HEX>)
cmp -s build/program.cert.so mainnet.so && echo "EXACT BYTE-FOR-BYTE MATCH"
```

When `cmp -s` succeeds and the rebuilt ELF matches `CheckedArtifact.digest_eq` and `CheckedArtifact.size_eq` (binding `mainnet.so` to `art.result.elfBytes` up to SHA-256 collision resistance, or directly via byte-for-byte comparison against `art.result.elfBytes`), `mainnet.so` is covered by the program's `CheckedArtifact` theorem.

### 3. The Trusted Base

Everything outside the Lean proofs above reduces to three explicit items:

1. **Lean 4 kernel & allowed axioms:** the Lean 4 trusted kernel (`lean-toolchain` = `leanprover/lean4:v4.36.0`) and the standard axioms `[propext, Classical.choice, Quot.sound]` across all namespaces audited by `LeanSVM.Verify.Hygiene.auditNamespace` ([`LeanSVM/Verify/Hygiene.lean`](LeanSVM/Verify/Hygiene.lean)) and `LeanSVM.Verify.HygieneCheck` (note: [`LeanSVM/Verify/CpiHeader.lean`](LeanSVM/Verify/CpiHeader.lean) line 51 uses `bv_decide` on a bitvector lemma and is imported by [`LeanSVM/Verify.lean`](LeanSVM/Verify.lean) line 152).
2. **sBPF / runtime semantics model:** the formal machine and host models (`V3Machine` / `RawSbpfStep`, `ProgramMachine`, `SvmState`, `SolanaM`, and the hand-written SPL Token / Token-2022 / System Program CPI handlers in [`LeanSVM/Runtime.lean`](LeanSVM/Runtime.lean) and [`LeanSVM/Verify/Token2022Cpi.lean`](LeanSVM/Verify/Token2022Cpi.lean), `#109`).
3. **Solana sBPF v3 loader, mainnet runtime & SHA-256 (`#124` TCB boundary):** the verification chain covers **source → compiler validators → sBPF → ELF writer** per program (`CheckedArtifact`, `CertifiedImage`, `assemble_sound`). The external Solana sBPF v3 loader (mapping `.text` at `e_entry = 0x100000000` and `.rodata` at `elfRodataBase`), mainnet Agave/Firedancer execution, and off-chain SHA-256 digest tooling are trusted implementations validated by differential testing (`scripts/build-and-test.sh`, `scripts/check-replay.sh`, `svm-runner` on LiteSVM / Agave 4.x). Cryptographic SHA-256 collision resistance for off-chain digest comparison is a separate standard cryptographic assumption (avoidable via direct byte-for-byte comparison).

#### Differential Validation & Known Divergences

The runtime semantics model and loader rule are validated by the repository's differential and negative/fault test suites:
- **`./scripts/build-and-test.sh` & [`svm-runner/`](svm-runner/):** compiles example and regression programs, checks deterministic `.so` reproducibility (`cmp -s` / `sha256sum`), and executes both happy-path and rejection/fault transactions on real **LiteSVM `0.18.2` / Agave `4.x` (sBPF v3)**.
- **`./scripts/check-replay.sh`:** exercises end-to-end replay certification on both positive runs (Counter, stack allocation, rent/clock sysvars, helper walks, dynamic account offsets) and negative/fault cases (overflow, truncated input, altered ELF bytes, insufficient step fuel, mismatched helper/walk checks).

| Known Divergence | Model Behavior vs. Mainnet Agave / sBPF v3 | Direction & Mitigation |
|---|---|---|
| **Out-of-bounds raw account/slot reads (`percolator-lean#235`)** | `rawLoadU64` ([`LeanSVM/Runtime.lean`](LeanSVM/Runtime.lean)) reads total memory (where unmapped / past-`data_len` account bytes are zero-padded via `slotByte`), whereas mainnet Agave (SIMD-0460) faults on out-of-bounds / unmapped memory accesses. | **"Model allows more"** on unguarded raw loads. Mitigated in verified handlers by proving read bounds via `Query.Close.Bounded` ([`QueryClose.lean`](LeanSVM/Verify/QueryClose.lean)), `Query.Update2.Bounded` ([`QueryMultiUpdate.lean`](LeanSVM/Verify/QueryMultiUpdate.lean)), and `Query.CpiUpdate2.Bounded` ([`QueryCpiUpdate.lean`](LeanSVM/Verify/QueryCpiUpdate.lean), covering `u.read` only — reads inside `after` lie outside `Bounded`; see negative contrast `unguarded_not_bounded` in [`QueryCpiUpdateWitness.lean`](LeanSVM/Verify/QueryCpiUpdateWitness.lean)). |
| **Hand-written SPL Token / Token-2022 CPI models (`#109`)** | `defaultCpiHandler` ([`Runtime.lean`](LeanSVM/Runtime.lean)) and `token2022CpiHandler` ([`Token2022Cpi.lean`](LeanSVM/Verify/Token2022Cpi.lean)) are hand-written Lean specifications rather than proofs derived from the deployed mainnet SPL bytecode; Token-2022 extensions (`TransferFee`, `TransferHook`, confidential transfers) and SPL multisig are not modeled. | Covered by differential LiteSVM tests (`Examples/Amm`, `Lending`, `DutchAuction`, `BondingCurve`); handlers pin canonical program IDs (`checkTokenProg` / `checkTokenOr2022Prog`) and validate account owner/size/mint/state explicitly. |

---

## Proving a DSL Handler

`LeanSVM.Verify.DslAuto` holds the steps every handler needs. The handler's name is an argument.

```lean
theorem cast_safe : cast.toUpdate2.Safe := by dsl_safe cast           -- writes are allowed and fit
theorem cast_bounded : cast.toUpdate2.Bounded := by dsl_bounded cast  -- no read leaves an account
```

In the proof of a promise, `dsl_unpack` turns a successful `read` and `compute` into the conditions they checked,
stated on the accounts, and `dsl_read_back` reads back a word or an address that was just written:

```lean
dsl_unpack cast at read compute
dsl_read_back
```

`LeanSVM/Verify/TransactionBallotTest.lean` uses all four.

A promise about a history reaches one successful instruction through `LeanSVM/Verify/TransactionStepFacts.lean`:

```lean
obtain ⟨bounds, run⟩ := step.ran                 -- step : EntryStep deployment c (.ours ms sg ix calls) c'
obtain ⟨_, handler, member, done⟩ := run.row bounds  -- the row of the dispatch table with the first data byte
-- after picking the row and rewriting `handler` to `cast.entry getClockSlot`:
obtain ⟨x, v, new, saw, sat, read, compute, distinct, wrote⟩ := cast.did cast_safe cast_bounded bounds done
dsl_unpack cast at read compute
```

`saw` says what the accounts were on `c` (`Saw.account`, `signed`, `passedWritable`, `held`), `wrote` what `c'` holds
(`written`, `kept`, `others`). `did` covers the handlers without calls that run as `h.entry`; closing handlers are not
covered. A handler with one call starts from `step.ranCalling` and `ran.row`; its `did`
(`LeanSVM/Verify/TransactionStepCpi.lean`) also gives the recorded call, and says nothing about the accounts that were
passed writable to the call. `TransactionVaultTest` uses it. `cast_step` in the ballot example is a proof of the first
kind.
If the call is a declared `SplTransferCall`,
`h.transferred` (`LeanSVM/Verify/TransactionTransfer.lean`) gives the balances: exactly the amount leaves the source and
arrives at the destination, and both accounts are otherwise as before. This holds for SPL Token. With Token-2022 nothing
is promised, not even balances, so a promise about amounts takes `programs := .classic`. `TransactionTransferTest` has a
payment in and one out. The ballot example also shows
`KeepsForeign`: its instructions leave the accounts of other programs as they are, which is what
`KeptKeeping.foreign_record` needs.

Which handler form:

- `VerifiedHandler`, `VerifiedHandler2`, `VerifiedHandlerN`: writes to declared accounts, no call.
- `VerifiedCpiHandler2`: two written accounts and one call.
- `Handler` (`LeanSVM/Verify/TransactionHandler.lean`): any number of written accounts, accounts after the declared
  ones that are only read, the clock read before the checks, and one step after the writes. Reads and checks run first,
  then the writes, then `after`, then the log, so a call sees the new values. Declare the entry with `dsl_entry`.
  `Handler.ran_call` says what a successful instruction did when the step is one declared call or nothing;
  `Handler.ran` is for proving another kind of step. `TransactionHandlerTest` has an example.
  If a check needs the unix time (such as the age of a price), the handler takes `Handler.ClockNow` instead of the
  slot and is declared with `dsl_entry h Handler.getClockNow dupErr input`; `Handler.untimed` then gives the same theorems, for
  the handler at `c.unixTimestamp`.

An instruction that creates an account of the program declares it as a `CreateCall` (address, payer, size, first
contents) and its entry as `Handler.createEntry`, which also checks the address. It uses the lamports that somebody
sent there first, and the payer adds what is missing. `Attempt.created` gives `New` and `Paid`, `Attempt.create_ok`
says when it succeeds. `LeanSVM/Svm/CheckerCreateFixtures` is a full example.
A number that the same instruction changes cannot be a seed of the address: the address is checked with the old
number, the creation signs with the new one, and every creation fails.

A handler accepts more accounts than it declares and ignores the rest. To refuse them, write
`dsl_entry exactly h clock dupErr input`. The error is `invalidArgument`, before anything but the number of accounts is
read. `exactly_ok` (`LeanSVM/Verify/ExactAccounts.lean`) then gives `ms.length = n` for every instruction that succeeds,
and the success of the entry without `exactly`, on which the other theorems work.
Do not use it for a handler that reads trailing accounts, such as one market for each open position. An account that is
passed twice counts twice.

---

## Promises About Any Sequence of Transactions

State them with `Transactions gov c c' history` (`LeanSVM/Verify/Transaction.lean`, exported by
`LeanSVM.Svm.DeclExt`), where `gov` is a `Deployment`: the program, and who can sign. A transaction holds several
instructions, succeeds or fails as a whole, and removes accounts with 0 lamports only at its end. The older
relations (`ChainTrace`, `DslChainReach` and others) take one instruction per transaction: do not use them for
new promises.

A promise that relies on a record of one other program (a governance proposal, a price) assumes so in
`TransactionsKeeping d other keeps` (`LeanSVM/Verify/TransactionKeeping.lean`): you trust that program and whoever
can upgrade it.

NOT covered by `Transactions`, so a promise says nothing about these:

- The program calling itself does not run its code again. Such a call is unconstrained and may change anything
  the runtime lets the program change. A promise that needs records unchanged by a call has to show that the
  called program is not itself.
- An upgrade of the program: the same code always runs.
- SPL Token `FreezeAccount`.
- A call inside a called program that moves a non-empty account to a new owner when the program that yours
  called is neither the old nor the new owner (such as closing a token account one level down).
- A called program that calls back into yours.
- The rent check at the end of a transaction, which is not applied.

Also not covered (`lean-svm#197`): programs that make the same call twice with identical memory (here they get the
same answer twice), SPL Token multisig transfers, programs that read the Instructions sysvar, calls that pass a
writable executable account, programs that use secp256k1 recovery, and programs that read an account's rent-epoch
bytes.

Of the DSL handlers, only `VerifiedHandler`, `VerifiedHandlerEv`, `VerifiedHandler2`, `VerifiedHandlerN`,
`VerifiedHandlerNEv` and `VerifiedCloseHandler` are connected to `Transactions` so far, and `VerifiedCpiHandler2`
as far as what it read, that its continuation ran and, for one call made with `toAfter`, which call that was, not
what the call did (`holds_of_entry` and `call_of_entry` in `LeanSVM/Verify/TransactionDsl.lean`, `lean-svm#196`).
The theorems that carry older histories into `Transactions`
(`TransactionOld.lean`) assume one call handler satisfying `CpiPolicyNested`, sizes a real transaction can have,
and, for other programs, the Solana runtime rules.

For a call made with `invokeBoundExt`, `call_recorded` (`LeanSVM/Verify/CallRecord.lean`) gives the recorded call: its
program, its accounts with their flags, and its data. `call_keeps` says which memory the call left alone, and
`call_accepted` (`LeanSVM/Verify/CallAccepted.lean`) shows that an unsigned call succeeds if the called program
accepts it. `call_of_after` is `call_recorded` for the `after` of a DSL handler. `stages`
(`LeanSVM/Verify/CallStages.lean`) gives the states inside an unsigned call.

## Words for Promises About One Instruction

Write them with `svm_call` (`LeanSVM/Verify/PromiseSyntax.lean`): from an `accounts` declaration it gives the type
of one attempted call, one reader for each account, and the sentences `AtLeastThisManyAccounts` and
`ExactlyThisManyAccounts`. `d.ok`, `d.after`, `d.committed`, `d.calls`, `d.OnlyChanges`, `d.record.Closed` and the
others are defined and documented in `LeanSVM/Verify/PromiseWords.lean`, which also says what is not covered.
Creating a record is said with `Unused`, `CanPay`, `New`, `Paid`, `IsRecord` and `AtCanonical`, histories with
`Reached`, `Later` and `InRow` (`LeanSVM/Verify/PromiseHistory.lean`).
`d.passed` (or a name given with `passed markets : Market`) lists the accounts after the declared ones.
`LeanSVM/Verify/PromiseHandler.lean` proves them from the theorems about a `Handler`;
`LeanSVM/Svm/CheckerPromiseFixtures` is a full example.

A promise with premises can be true because they never hold together. So the `NV` sentence of a promise contains
EVERY premise of it, as well as `d.ok`.

`#audit_check` does not count the lines of the SDK modules below. They are the fixed part that every auditor reads
once:

| module | lines | what it holds |
|---|---|---|
| `Verify/PromiseWords.lean` | 246 | the words |
| `Verify/PromiseHistory.lean` | 46 | the words over a history |
| `Verify/PromiseSyntax.lean` | 100 | the macro `svm_call`; its header shows what it writes |
| `Verify/TokenWords.lean` | 93 | what a token transfer, burn or mint did |
| `Verify/HandlerForm.lean` | 67 | what a program written with `Handler` runs |
| `Verify/HandlerClosesForm.lean` | 35 | what `Handler.closes` adds: closing a record |
| `Verify/SignedClosesForm.lean` | 31 | `signedEntry`, then the close of a record |
| `Verify/CreateHandlerForm.lean` | 25 | what `Handler.createEntry` adds: creating a record |
| `Verify/DslCreateStep.lean` | 76 | the declaration of the record it creates |

## Formal Proofs, Axiom Footprint & Trust Boundaries

### Axiom Footprint (`Lean.collectAxioms` Exhaustive Audit)

All theorems audited by `LeanSVM.Verify.HygieneCheck` have **0 `sorry`**, **0 `Lean.ofReduceBool`**, **0 `Lean.trustCompiler`**, and **0 custom axioms** — pure Lean 4 kernel proofs depending strictly on `[propext, Classical.choice, Quot.sound]` (note: [`LeanSVM/Verify/CpiHeader.lean`](LeanSVM/Verify/CpiHeader.lean) line 51 uses `bv_decide` on a bitvector lemma and is imported by [`LeanSVM/Verify.lean`](LeanSVM/Verify.lean)):

- Run `lake build LeanSVM.Verify.HygieneCheck` to exhaustively audit `LeanSVM.Verify.*`, `LeanSVM.Verify.ConstructiveCpiFwd.*`, `LeanSVM.Compiler.SpillSafeProofs.*`, and `LeanSVM.Svm.*` via `Lean.collectAxioms`.
- Run `./scripts/check-kernel.sh <CheckModule ...>` (`lake env leanchecker --fresh`) after `lake build` to independently replay the entire transitive `.olean` dependency closure through a fresh Lean 4 kernel (`lean-svm#130`, closing `debug.skipKernelTC` forgery gaps in imported `.olean`s).

### What Is Proved vs. What Remains in the TCB

Under the `#124` TCB boundary, the formal chain is **source → compiler validators → sBPF → ELF writer** per program; the Solana sBPF v3 loader, mainnet runtime, and SHA-256 are trusted and validated by differential testing.

| Pipeline Stage | Verification Status | Evidence / Entry Points |
|---|---|---|
| **Post-Lowering Structural & ABI Gate** | **PROVED & ENFORCED (`--certify`)** | `certifyLoweredProg` + `certifyLoweredProg_sound` ([`OptimizeProofs.lean`](LeanSVM/Compiler/OptimizeProofs.lean)), `validateLowerProgramABI*` ([`LowerABIEndToEnd.lean`](LeanSVM/Compiler/LowerABIEndToEnd.lean)), `LowerProgramReplay` ([`LowerProgramReplay.lean`](LeanSVM/Compiler/LowerProgramReplay.lean)) |
| **Whole-Program SSA Optimizer (`Optimize.lean`)** | **PROVED & ENFORCED (`--certify`)** — removed from TCB! | `validateOptProgram` + `validateOptProgram_sound` ([`OptimizeEndToEnd.lean`](LeanSVM/Compiler/OptimizeEndToEnd.lean)) covering all 5 optimizer passes + `removeDeadHelpers` + exact `.rodata` and `stackAllocBytes` equality |
| **RegAlloc + CodeGen (`RegAlloc.lean`, `CodeGen.lean`)** | **PROVED & ENFORCED (`--certify`)** — removed from TCB! | `validateMachineProgram_sound` ([`ProgramEndToEnd.lean`](LeanSVM/Compiler/ProgramEndToEnd.lean)), `validateProgramRefinement` ([`ProgramRefinement.lean`](LeanSVM/Compiler/ProgramRefinement.lean)), `SpillReachability` ([`SpillReachability.lean`](LeanSVM/Compiler/SpillReachability.lean)), `ReplaySpills.replay_sound` ([`ReplaySpills.lean`](LeanSVM/Compiler/ReplaySpills.lean)) |
| **sBPF v3 Encoder, Decode Round-Trip & ELF Writer** | **PROVED & ENFORCED (`--certify`)** | `decode_at_assemble` ([`AssembleBridge.lean`](LeanSVM/SBPF/AssembleBridge.lean)), `assemble_sound` (`MachineHalts ↔ RawMachineHalts`, [`AssembleSound.lean`](LeanSVM/SBPF/AssembleSound.lean)), `checkElfImage_sound` ([`CertifiedImage.lean`](LeanSVM/Compiler/CertifiedImage.lean)), `CheckedArtifact` ([`CheckedArtifact.lean`](LeanSVM/Compiler/CheckedArtifact.lean)) |
| **SPL Token v1 / Token-2022 CPI Models & `MessageLayer` Authority Rules** | **HAND-WRITTEN MODEL** (model properties proved; TCB vs. mainnet bytecode, `#109`) | `defaultCpiHandler` (`Runtime.lean`), `MessageLayer` SPL Token v1 authority rules (`MessageLayer.lean`), and Token-2022 CPI/authority rules (`Token2022Cpi.lean`) model classic `spl_token` and `spl_token_2022` as hand-written Lean specifications validated by LiteSVM differential tests |
| **Meta-Level `Lean.Expr` Extraction (`Lower.lean`)** | **Remaining TCB** (discharged per program via `SourceCorrespondence`) | `Lower.lean` runs in Lean's `MetaM` monad; post-lowering ABI/CFG/SSA discipline is kernel-checked on every certified build, and verified handlers discharge `SourceCorrespondence` directly against `MonoProgram` |
| **Whole-Pass `SBPF.peepholeOptimize`** | **Bypassed by `--certify`** (TCB in default builds) | Default `lean-svm build` runs `peepholeOptimize` for smaller/faster binaries; `--certify` skips it so shipped `.so` == certified pre-peephole ELF |
| **External Solana Loader, Mainnet Runtime & SHA-256** | **Trusted TCB** (`#124`, differential-tested) | Validated via `scripts/build-and-test.sh`, `scripts/check-replay.sh`, and `svm-runner` on LiteSVM `0.18.2` / Agave `4.x` |

### Detailed Verification Notes

1. **Certified Full-Pipeline Compilation (`CertificateArtifact.lean`, `Certify.lean`, `OptimizeProofs.lean`, `OptimizeEndToEnd.lean`, `ProgramRefinement.lean`):**
   - `compileEntrypointCertified` (strict CLI `lake exe lean-svm build ... --certify` and `lake exe lean-svm certify`, verified **10/10** across all `Examples.*`) runs and enforces:
     1. `certifyLoweredProg rawProg = true` (post-lowering CFG/SSA/stack/ABI discipline),
     2. `validateOptProgram rawProg optProg optCert = true` (kernel-sound per-pass translation validation across all 5 optimizer passes + `removeDeadHelpers`),
     3. `validateProgramRefinement optProg entryCert helperCerts = true` (register allocation & sBPF v3 codegen refinement), and
     4. Skips unverified whole-pass `SBPF.peepholeOptimize` so the shipped `.so` is bit-for-bit identical to the certified pre-peephole ELF.
   - *(Reproducibility: `compileEntrypointCertified_deterministic` in [`LeanSVM/Compiler/CertificateArtifact.lean`](LeanSVM/Compiler/CertificateArtifact.lean) line 341 proves deterministic certified emission for the strict certified API, alongside the compatibility API lemma `compileEntrypoint_deterministic` in [`LeanSVM/Compiler/CertifyBase.lean`](LeanSVM/Compiler/CertifyBase.lean) line 426; cross-checked via `cmp -s` + `sha256sum` in [`scripts/build-and-test.sh`](scripts/build-and-test.sh).)*

2. **Local IR, ISA, CodeGen, and Optimizer Proofs ([`LeanSVM/Compiler/Proofs.lean`](LeanSVM/Compiler/Proofs.lean), [`OptimizeProofs.lean`](LeanSVM/Compiler/OptimizeProofs.lean)):**
   - **sBPF v3 ISA & Trap Semantics**: `pushEhdr_sbpf_v3_header_exact` (`e_flags = 3`), `pushRawInsn_roundtrip`, `sbpf_opcodes_disjoint`, `neg64_v3_sound`, `subImm_to_addImm_sound` & `subImm_minInt32_sound`, `execInsnChecked_divMod_zero_traps` & `execInsnChecked_ok_eq_execInsn`, `evalAlu32SBPF_fixup`, `checkSbpfProgram_forbids_subImm`, `checkProgramCFG_sound`, `checkFuncSSA_sound`, `checkAllocCert_stack_frame_sound`, `emitParallelLocMoves_sound`, `emitStmt_*_sound`, `VRange.*_sound`, `planMemsetStores_sound`, `removeDeadHelpers_sound`, and local peephole lemmas.

3. **Runtime Model & SPL Token v1 CPIs ([`LeanSVM/Runtime.lean`](LeanSVM/Runtime.lean), [`LeanSVM/CPI.lean`](LeanSVM/CPI.lean), [`LeanSVM/Math.lean`](LeanSVM/Math.lean)):**
   - `sysMemcpy` traps on overlapping `[dst, dst+len)` / `[src, src+len)` (`sysMemcpy_overlap_traps`, matching Agave `sol_memcpy_` `CopyOverlapping`).
   - `defaultCpiHandler` enforces real SPL Token v1 validation (`owner == TOKEN_PROGRAM_ID`, `data.size == 165`, `src.mint == dst.mint`, `state == 1` initialized & not frozen `state == 2`, owner OR valid delegate with `delegateOption == 1`, `delegate == authority`, `delegatedAmount ≥ amount` and exact delegated-amount decrement) alongside System Program (`Transfer`, `Allocate`, `Assign`) and legacy compatibility wrappers (`cpiTransferSplTokenLegacy`).
   - **Remaining CPI model abstractions**: Token-2022 extensions (`TransferFee`, `TransferHook`, etc.) and SPL multisig authorities (PDA derivation in [`LeanSVM/Runtime.lean`](LeanSVM/Runtime.lean) line 708 explicitly checks ed25519 off-curve validity via `Ed25519.isOffCurveBytes`).

- [`Examples/`](Examples/) — 9 Solana example programs (`Noop`, `Counter`, `CertifiedCounter`, `Vault`, `HashCheck`, `Amm`, `Lending`, `DutchAuction`, `BondingCurve`) + `CompilerRegression`
- [`svm-runner/`](svm-runner/) — Minimal-dependency LiteSVM (`0.18.2` / Agave `4.x`, sBPF v3) end-to-end test & Rust comparison benchmark runner
- [`benchmarks/`](benchmarks/) — Zero-dep `#![no_std]` hand-rolled Rust baseline programs

---

## Quick Start

```bash
# 1. Build SDK, compiler, and verify all Lean 4 formal proofs
lake build

# 2. Compile any Lean 4 entrypoint directly to a Solana sBPF v3 .so binary
lake exe lean-svm build Examples.Amm Examples.Amm.entrypoint -o build/amm.so

# Certified build (skips unverified whole-pass peephole so shipped .so == certified pre-peephole ELF):
lake exe lean-svm build Examples.Counter Examples.Counter.entrypoint -o build/counter.cert.so --certify
lake exe lean-svm certify Examples.Counter Examples.Counter.entrypoint

# Match an existing ELF and check the common raw, optimized and allocated frame layout.
lake exe lean-svm certify Examples.Counter Examples.Counter.entrypoint --check-frame-layout build/counter.cert.so

# Also verify the static cursor bundle for a program without source stack allocations.
lake exe lean-svm certify Examples.Counter Examples.Counter.entrypoint --check-cursor build/counter.cert.so

# Optional flags:
#   --certify      Emit exact certified pre-peephole ELF (skips unverified peephole)
#   --dump-ir      Print raw and optimized SbfIR
#   --dump-asm     Print generated sBPF v3 assembly

# 3. Run full build + compile + LiteSVM verification & head-to-head Rust benchmarks
./scripts/build-and-test.sh
```

The optional frame check compares every ELF byte with a fresh strict compilation.
[`ReplayLayout.check_sound`](LeanSVM/Compiler/ReplayLayout.lean) proves ABI scratch containment and
frame safety at the initial sBPF stack pointer with only reachable spill slots private. A syscall-free
result also permits `noSyscalls_hostContract_priv` and `noSyscalls_preservesRodata`.
The optional cursor check includes the frame check. It rejects allocation and displaced clock sites
and verifies both `checkCursorReplayBundle` and `validateLowerProgramABICursorScratch`.
`ReplayLayout.checkCursorLowering_sound` gives source-to-IR cursor refinement for the initial
sBPF stack pointer once dynamic loads are proved to stay in account memory.
Full replay still requires source correspondence, spill-safe accesses,
machine and ELF replay evidence, and applicable syscall effects.

For one concrete execution, use
`--check-input <ELF> <serialized-input> <max-steps>` in place of `--check-cursor <ELF>`.
The checker maps the raw input image at the account base and the ELF's read-only data
at its assembled address. It rejects traps, unsupported syscalls, out-of-image account reads
or writes, and exhausted fuel. The limit bounds Mono transitions and IR traversal depth.
A nonzero program return code still counts as a completed run. Unexecuted branches
may contain syscalls and stack allocation. Replay supports `sol_log_64_` and aligned
stack outputs for `sol_get_rent_sysvar` and `sol_get_clock_sysvar`. The CLI uses the
default host values. Each sysvar write must avoid active and saved spills and makes
exactly its output bytes available for subsequent stack reads.

For each ordinary allocation the source cursor must agree with every possible
matching certificate node. When all matches are checked ABI allocations, replay can
exclude frames deeper than the source call stack. Repeated sites at compatible depths
can still cause rejection. A checked clock region may use different source and IR buffers.
The clock load can return the success pair directly or unpack it before continuing.
Replay predicts the reached buffers, checks every byte of both and requires
boundary loads to avoid these bytes and reserved ABI slots. Raw stack accesses must
stay between the current cursor and the initial stack pointer.

[`ReplayInput.replay_sound`](LeanSVM/Compiler/ReplayInput.lean) derives the dynamic load
bounds from the actual Mono steps and proves agreement with optimized IR.
[`ReplaySpills.replay_sound`](LeanSVM/Compiler/ReplaySpills.lean) checks every reached
spill interval, the machine certificate, label uniqueness, and the exact ELF. Acceptance
proves the extracted Mono program and the certified sBPF instructions both halt with
equal return codes, observable host state and account bytes for this input. Stores must
avoid the current and saved spill slots. Stack reads require a write to each byte,
including when a helper initializes its caller's buffer after another helper used
the same addresses for spills.

External ELF loading, source extraction, input serialization, permissions and transaction rollback are outside this check (trusted under the `#124` TCB boundary and covered by differential tests).
After `lake build`, run `./scripts/check-replay.sh` for successful Counter, stack allocation
and rent runs, clock helpers at two depths, repeated allocation sites, overflow,
truncated input, an altered ELF and an insufficient step limit.

---

### Explicit Remaining Trust Boundaries

1. **Meta-Level Lean 4 LCNF Extraction (`Lower.lean`) for Arbitrary Unverified Programs**: `Lower.lean` extracts `Lean.Expr` / LCNF in Lean's `MetaM` monad. Post-lowering structural/ABI discipline is kernel-checked on every certified build (`certifyLoweredProg`, `validateLowerProgramABI*`), and verified programs close the `SolanaM` ↔ `MonoProgram` boundary via `SourceCorrespondence`.
2. **Whole-Pass `SBPF.peepholeOptimize` in Default Builds**: Default optimizing `lean-svm build` runs `peepholeOptimize`; use `--certify` (`compileEntrypointCertified`) to bypass it completely and ship the exact certified pre-peephole ELF.
3. **External Solana Loader, Mainnet Runtime, Token-2022 Extensions & Consensus (`#124`)**: The real Agave/Firedancer sBPF v3 loader and runtime, off-chain SHA-256 digest tooling, Token-2022 extensions (`TransferFee`, `TransferHook`, confidential transfers), SPL multisig, and consensus rules are trusted components outside the Lean formal chain validated by differential testing (`svm-runner`, `scripts/check-replay.sh`). Cryptographic SHA-256 collision resistance for off-chain digest checks is a separate standard cryptographic assumption (avoidable via direct byte-for-byte comparison).
4. **Hand-Written SPL Token v1 / Token-2022 CPI & `MessageLayer` Authority Models (`#109`)**: `defaultCpiHandler` ([`LeanSVM/Runtime.lean`](LeanSVM/Runtime.lean), modeling mainnet `spl_token` `TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA`) and `MessageLayer` SPL Token v1 authority rules (`SplTokenV1AcctRule` / `SplTokenV1AcctRuleFull` in [`LeanSVM/Verify/MessageLayer.lean`](LeanSVM/Verify/MessageLayer.lean)) model classic `spl_token` (of an account that nobody signed for they assume that its tokens and lamports do not fall and that its wrapped SOL mark stays; they leave out a mint's freeze authority, accounts whose token owner is the System program or the incinerator, and that the balance of wrapped SOL can fall when the rent minimum rises), while Token-2022 CPI and authority rules live in [`LeanSVM/Verify/Token2022Cpi.lean`](LeanSVM/Verify/Token2022Cpi.lean) (`token2022CpiHandler` / `Token2022Cpi.execToken2022`, modeling mainnet `spl_token_2022` `TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb`) — all as hand-written Lean models of those deployed mainnet programs, not yet proved from the deployed bytecode (`#109`).

---

## License & Disclaimer

Licensed under the [Apache License, Version 2.0](LICENSE).

This repository is experimental and provided **for educational and research purposes only**. Do not deploy compiled binaries or example programs to mainnet with real funds without thorough independent auditing and end-to-end verification.
