# `lean-svm` — Native Lean 4 → Solana sBPF v3 Optimizing Compiler Toolchain

> **⚠️ Educational & Research Purposes Only — Not Audited for Production Use**
>
> This software, compiler toolchain, formal proofs, and example programs are provided **strictly for educational and research purposes**. They have **not** undergone an independent third-party security audit and are **not** intended for production deployment or custody of real user funds. Formal proofs cover only the explicitly stated models and properties and do not guarantee the absence of bugs in unmodeled runtime boundaries, compiler passes, or downstream integrations. Use at your own risk — provided **"AS IS"** without warranty of any kind under the [Apache License 2.0](LICENSE).

`lean-svm` is a **native, zero-dependency Lean 4 to Solana SVM (sBPF) compiler toolchain** that compiles formally verified Lean 4 programs **directly from Lean's monomorphic LCNF IR into minimal Solana sBPF ELF64 (`.so`) bytecode** — with **zero heap allocations**, **no C runtime**, **no LLVM**, and **no external Lean dependencies**.

Write Solana on-chain programs in Lean 4, prove mathematical and state-model invariants (lamport conservation, constant-product $k' \ge k$, LTV solvency, monotonic Dutch price decay, overflow rejection) with **zero `sorry`** and strictly `[propext, Classical.choice, Quot.sound]` across all theorems in the pure-kernel `HygieneCheck` namespaces (what is trusted and what is not covered: [`AUDIT.md`](AUDIT.md)), and compile Lean 4 entrypoints directly to sBPF v3 binaries that **beat hand-rolled `#![no_std]` Rust (`rustc` + LLVM 22 `-O3`)** on `.so` object size and compete closely on Compute Units (CUs).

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

*(Notes: (1) For CPI programs, ~1,200–4,200 CUs of the transaction total come from the SPL Token / Token-2022 / System Program CPI executions themselves; LeanSVM program compute overhead is typically ~100–400 CUs. (2) Most `Examples/*` theorems prove properties of standalone `Nat` math helpers or `SvmState` helper functions rather than end-to-end equivalence of the compiled `entrypoint` binary — see [`AUDIT.md`](AUDIT.md).)*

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
      • A call passes at most seven argument words: a helper with more is inlined, and a `@[noinline]`
        one is a compile error (pass a pointer to a stack buffer instead)
      • High-water-mark stack frame reuse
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
      • Pure, timestamp-free, bit-for-bit reproducible ELF emission (`compileEntrypoint_deterministic` + CI `cmp -s`/`sha256sum` verification)
```

---

## Project Layout

- [`LeanSVM/Types.lean`](LeanSVM/Types.lean) — Zero-copy `Ptr`, `AccountView`, `ByteSlice`, `Err`, and Solana ABI v1 offsets
- [`LeanSVM/Sha256.lean`](LeanSVM/Sha256.lean) — Pure, zero-dependency FIPS 180-4 SHA-256 with kernel-checked NIST test vectors (`""`, `"abc"`, 56B multi-block)
- [`LeanSVM/Runtime.lean`](LeanSVM/Runtime.lean) — Pure functional `SvmState` verification model + `@[noinline]` hardware/syscall intrinsics (exact `sol_memcmp_`, full 40B `sol_get_clock_sysvar`, byte-exact `sol_sha256`, and Agave write-protected `sol_invoke_signed_c` with built-in SPL Token / Token-2022 / System Program CPI handler + universal frame & mutation proofs)
- [`LeanSVM/Input.lean`](LeanSVM/Input.lean) — Demand-driven zero-copy account cursor, inline/auto-outlined 32-byte `pubkeyEq`/`pubkeyCopy`, checked arithmetic
- [`LeanSVM/Math.lean`](LeanSVM/Math.lean) — Overflow-safe 128-bit `mulDiv64` / `mulDiv64Ceil` (fast 64-bit path + loop-free Knuth Algorithm D `div128` shared 128-bit fallback) & Newton `isqrt64`, with kernel-checked exact 128-bit arithmetic + memory-frame specs (`mul128_split_exact`, `div128_exact`, `mulDiv64_ok_spec`, `mulDiv64Ceil_ok_spec`)
- [`LeanSVM/CPI.lean`](LeanSVM/CPI.lean) — Zero-heap stack-allocated `sol_invoke_signed_c` CPIs for **SPL Token**, **SPL Token-2022** (`TransferChecked`, `MintTo`, `Burn`, `InitializeAccount3`), PDA signing, and `SystemProgram` (`Transfer`, PDA-signed `Allocate`, PDA-signed `Assign`), plus formally verified canonical program-ID pinning (`checkSystemProg`, `checkTokenProg`, `checkTokenOr2022Prog`) and dirty-memory zero-initialization (`zeroWords`, `zeroWords_exact`)
- [`LeanSVM/Verify/`](LeanSVM/Verify.lean) — Reusable pure-kernel formal verification library (`Memory`, `Pure`, `Specs` with `Std.Do`/`mvcgen` `@[spec]` Hoare triples, `Footprint` with `WritesWithin`/`ReadsWithin` non-interference & bounded loops, `Layout` with `ValidSerializedInput`/`parse1..8_valid` & `FieldSpan` `decide` disjointness, `Cpi` with enforced Agave ownership/caller-frame isolation + `defaultCpiHandler` safety/liveness specs incl. `TransferChecked` & `InitializeAccount3` + satisfiable `PdaListDistinct`/`PdaTargetSeedUnique`/`IsOffCurvePda` + pigeonhole refutation `not_global_pda_injective`, and `World` with unforgeable Account-Database `Chain`/`serializeTx`/`commitTx` + `VaultLedgerTrace` CPI bridge)
- [`LeanSVM/Svm/AccountsMacro.lean`](LeanSVM/Svm/AccountsMacro.lean) — Declarative `accounts` command
  (`import LeanSVM.Program`) generating `count : Nat` and `@[reducible]`
  `Fin n` account-index constants that compile byte-for-byte identically to numeric indices in `dsl_entry` handlers:

  ```lean
  accounts CloseEscrow := escrow, owner, dest

  @[inline] def emptyEscrow (_ : UInt64) : Handler 1 (Fin CloseEscrow.count) 1 Unit Unit where
    targets  := fun _ => CloseEscrow.escrow
    specs    := [(CloseEscrow.escrow, escrowSpec), (CloseEscrow.owner, authSpec), (CloseEscrow.dest, wrSpec)]
    errAlias := Err.invalidAccountData
    read     := do check ((← Query.word CloseEscrow.escrow 8) == 0) ERR_NONZERO
    compute  := fun _ _ => Pure.pure ()
    fields   := fun _ _ _ _ => Writes.nil
    event    := fun _ slot _ => ⟨7, slot, 0, 0, 0⟩

  def closeEscrowEntry (input : Ptr) : SolanaM Unit :=
    dsl_entry (fun now => (emptyEscrow now).closes 0 CloseEscrow.dest) getClockSlot Err.invalidAccountData input
  ```

  A close leaves nothing at the address: no lamports, no data, and the System program owns it again. Lamports sent
  there later in the same transaction do not bring the old record back (`lean-svm#199`). The address is free
  afterwards. A record that must be unique for good must not be closed, and at an ordinary address (not a PDA) the
  holder of its key can use it again, starting without data.
- [`LeanSVM/SBPF/`](LeanSVM/SBPF/) — Native sBPF v3 ISA encoder, Murmur3-32 hasher, disassembler, peephole & value-tracking optimizer, and ELF64 `.so` linker
- [`LeanSVM/Compiler/`](LeanSVM/Compiler/) — `IR`, `Lower`, `Optimize`, `RegAlloc`, **`Validate`**, `CodeGen`, `Driver`, **`Certify`**, **`Proofs`**, **`LowerProofs`**, **`OptimizeProofs`**, **`OptimizeForwardProofs`**, **`OptimizeEndToEnd`**, **`ProgramRefinement`**, and **`CompileProofs`** (0 `sorry`, 0 `bv_decide`, strictly `[propext, Classical.choice, Quot.sound]`)
- [`.agents/skills/lean-svm-verification/SKILL.md`](.agents/skills/lean-svm-verification/SKILL.md) — Reusable agent & developer formal verification skill covering the 13-step ROI-ordered Solana verification methodology, anti-circularity & proof-hygiene rules, K=4 adversarial minority-leader bounds, the `svm_struct`/`svm_accounts`/Typed DSL howto (`references/`), and Section 5's modular proof architecture & build-reuse guide for proving fast at scale
- [`Examples/`](Examples/) — Solana example programs and compiler regressions
- [`svm-runner/`](svm-runner/) — Minimal-dependency LiteSVM (`0.18.5` / Agave `4.x`, sBPF v3) end-to-end test & Rust comparison benchmark runner
- [`benchmarks/`](benchmarks/) — Zero-dep `#![no_std]` hand-rolled Rust baseline programs

---

## The Proof Chain (Lean Source → Shipped sBPF ELF)

What is **proved** and what is only **checked** differ between the commands.

- `lake exe lean-svm build ... --certify` **runs the checks** of the lowering, the optimizer, the machine code and the
  ELF image when it compiles the program, and refuses to write the `.so` if one fails. Each of these has a soundness
  theorem, but `--certify` does not put them together into a theorem about the program, and the premises of these
  theorems stay open. One premise is that no load or store touches the private words that the compiler keeps on the
  stack: the stack cell and the saved registers. The source does not have these words, so a program that reads them
  can do something else than its source says. `--certify` refuses stores that may reach them, by a check without a
  theorem, and **does not check loads**.
- `lake exe lean-svm certify <Module> <entry> --check-spill <program.so>` checks this premise for loads and stores and
  names the first place that it refuses. A correct program can be refused too. Where an address is read from data,
  `inputAddr` checks it.
- `lake exe lean-svm certify <Module> <entry> --kernel-proof` **writes the theorem** that puts them together for one
  program, and the Lean kernel checks it: `CertifiedElf suppliedElf entry`
  ([`Svm/ElfStep.lean`](LeanSVM/Svm/ElfStep.lean)), about the bytes of the `.so`. It includes the check of
  `--check-spill`, and refuses a program that may show the private words to a program it calls. Programs with `.rodata`
  get the older `ChainRefines`. A program with stack buffers may call the log, clock, rent and compute-unit syscalls and,
  within the limits that [AUDIT.md](AUDIT.md) names under "Not covered", other programs. With `--write-only <folder>`
  it writes the modules of the certificate and stops with exit code 3: nothing is proved. The same command with
  `--written <folder>` instead proves them.

### 1. Link-by-Link Chain

| Link | What it establishes | Where |
|---|---|---|
| **Source → lowered IR** | The extracted `MonoProgram` runs as the lowered `SbfIR` program does, with the stack cell as the only private memory of a program with stack buffers. | `validateCell_sound`, `LowerProgramReplay.cell_sound` ([`LowerProgramReplay.lean`](LeanSVM/Compiler/LowerProgramReplay.lean)) |
| **Lowered IR → optimized IR** | The optimizer's trace preserves the IR's meaning. | `validateOptProgram_sound` ([`OptimizeEndToEnd.lean`](LeanSVM/Compiler/OptimizeEndToEnd.lean)) |
| **Optimized IR → instructions** | Register allocation and code generation refine the IR, if memory accesses stay off the live spill slots, which `--check-spill` and `--kernel-proof` check. | `validateMachineProgram_sound` ([`ProgramEndToEnd.lean`](LeanSVM/Compiler/ProgramEndToEnd.lean)), `MachineReplay.sound` ([`MachineReplay.lean`](LeanSVM/Compiler/MachineReplay.lean)) |
| **Instructions → ELF bytes** | The bytes decode to the instructions, and the raw machine on the words does what the instruction machine does. | `assemble_sound` ([`AssembleSound.lean`](LeanSVM/SBPF/AssembleSound.lean)), `checkElfImage_sound` ([`CertifiedImage.lean`](LeanSVM/Compiler/CertifiedImage.lean)), `ElfReplay.certifiedImage` ([`ElfReplay.lean`](LeanSVM/Compiler/ElfReplay.lean)) |
| **The whole program** | One certificate of the above gives the theorem about the bytes. The program's repository carries no proof for it. | `certifiedElf_of_certificate` ([`ElfStepBridge.lean`](LeanSVM/Svm/ElfStepBridge.lean)), [`StrictElfDischargeCursor.lean`](LeanSVM/Compiler/StrictElfDischargeCursor.lean) |

Byte equality is checked on the bytes themselves, so the chain needs no collision-resistance assumption; the SHA-256
digest is a convenience for off-chain comparison.

### 2. Reproducible Build & Mainnet Byte-for-Byte Comparison

Certified compilation is pure and timestamp-free (for a fixed commit, environment and entry). To rebuild byte-identical ELFs from a pinned commit and verify them against an on-chain Solana mainnet program:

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

# 4. Dump the deployed program from Solana mainnet and compare byte for byte
solana program dump -u mainnet-beta <PROGRAM_ID> mainnet.so
sha256sum build/program.cert.so mainnet.so
cmp -s build/program.cert.so mainnet.so && echo "EXACT BYTE-FOR-BYTE MATCH"
```

When `cmp -s` succeeds, `certify ... --kernel-proof --so mainnet.so` checks `CertifiedElf` for exactly the deployed bytes.

### 3. What is trusted

What the theorem assumes about Solana, where the model differs from the chain and what is not covered is in
[`AUDIT.md`](AUDIT.md), the one place for it, with the commands to check. Anything this file says about a proof is
only a pointer: read `AUDIT.md` before relying on it.

---

## Proving a DSL Handler

`LeanSVM.Verify.DslAuto` holds the steps every handler needs. The handler's name is an argument.

```lean
-- cast : UInt64 → Handler 2 (Fin 2) 1 _ _, which takes the slot
theorem cast_safe (now : UInt64) : (cast now).toUpdateN.Safe := by dsl_safe cast now           -- writes fit
theorem cast_bounded (now : UInt64) : (cast now).toUpdateN.Bounded := by dsl_bounded cast now  -- reads fit
```

In the proof of a promise, `dsl_unpack` turns a successful `read` and `compute` into the conditions they checked,
stated on the accounts, and `dsl_read_back` reads back a word or an address that was just written:

```lean
dsl_unpack cast at read compute
dsl_read_back
```

`LeanSVM/Verify/TransactionBallotTest.lean` uses all four.

A promise about a history reaches one successful instruction like this:

```lean
obtain ⟨bounds, run⟩ := step.ranCalling          -- step : EntryStep deployment c (.ours ms sg ix calls) c'
obtain ⟨_, handler, member, done⟩ := run.row bounds  -- the row of the dispatch table with the first data byte
-- after picking the row and rewriting `handler` to `Handler.entry cast getClockSlot`:
obtain ⟨st, post, same, stack, now, -, none, -, -, -, -, -, -, done, rfl, -⟩ := done
obtain ⟨count, v, new, -, saw, sat, read, compute, -, wrote⟩ :=
  Handler.ran_no_call cast (cast_safe _) (cast_bounded _) (fun _ _ _ => rfl) bounds same stack now none done
dsl_unpack cast at read compute
```

`saw` says what the accounts were on `c` (`Saw.account`, `signed`, `passedWritable`, `held`), `wrote` what `c'` holds
(`written`, `kept`, `others`). `cast_step` in the ballot example is such a proof. For a handler that makes a call,
`Handler.ran_call` also gives the recorded call, and says nothing about the accounts that were passed writable to the
call. `TransactionVaultTest` uses it. If the call is a declared `SplTransferCall`, `Handler.ran_transfer` gives the
balances: exactly the amount leaves the source and arrives at the destination, and both accounts are otherwise as
before. This holds for SPL Token. With Token-2022 nothing is promised, not even balances, so a promise about amounts
takes `programs := .classic`.

Two rules in `LeanSVM/Verify/TransactionHandlerKept.lean` are for whole histories. `Handler.entryKeepsGiven` shows that
a handler keeps a record, by one question for each account it writes. `KeepsForeign.handler` shows that it leaves the
accounts of other programs as they are, which is what `KeptKeeping.foreign_record` needs. The ballot example uses both.

A handler is a `Handler` (`LeanSVM/Verify/HandlerForm.lean`): any number of written accounts, accounts after the
declared ones that are only read, the clock read before the checks, and one step after the writes. Reads and checks run
first, then the writes, then `after`, then the log, so a call sees the new values. Declare the entry with `dsl_entry`.

- `Handler.ran_call` says what a successful instruction did when the step is one declared call or nothing;
  `Handler.ran` is for proving another kind of step. `TransactionHandlerTest` has an example.
- If a check needs the unix time (such as the age of a price), the handler takes `Handler.ClockNow` instead of the
  slot and is declared with `dsl_entry h Handler.getClockNow dupErr input`; `Handler.untimed` then gives the same theorems, for
  the handler at `c.unixTimestamp` (`Handler.untimed_linked` for `Handler.accepted_all`).

An instruction that creates an account of the program declares it as a `CreateCall` (address, payer, size, first
contents) and its entry as `Handler.createEntry create handler`. The entry checks the address, and creates the account
after the writes of the handler and before its `after`, if it has one. It uses the lamports that somebody sent there first,
and the payer adds what is missing. `Attempt.created` gives `New` and `Paid`, `Attempt.create_ok` says when it succeeds. `LeanSVM/Svm/CheckerCreateFixtures` is a full example.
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

State them with `Transactions gov c c' history` (`LeanSVM/Verify/Transaction.lean`, with
`import LeanSVM.Program`), where `gov` is a `Deployment`: the program, and who can sign. A transaction holds several
instructions, succeeds or fails as a whole, and removes accounts with 0 lamports only at its end.

A promise that relies on a record of one other program (a governance proposal, a price) assumes so in
`TransactionsKeeping d other keeps` (`LeanSVM/Verify/TransactionKeeping.lean`): you trust that program and whoever
can upgrade it.

A promise about a vault needs that only the program signs for its address. Do not assume it of the address: assume
`gov.AgreesWithSeeds seeds` (`LeanSVM/Verify/PromiseSigner.lean`) for the seeds of the record. On Solana that holds
unless another program has seeds with the same SHA-256 digest. `AtCanonical.onlyProgramSigns` (`LeanSVM/Verify/ProgramSigner.lean`)
then proves the rest, and `Deployment.ofSeeds` satisfies it. Do not assume `¬ gov.userSigns vault` either: that is false
of every address for `Deployment.anyone`. Example: `LeanSVM/Verify/ProgramSignerTest.lean`.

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
same answer twice), SPL Token multisig transfers, programs that read the Instructions sysvar, programs that use
secp256k1 recovery, and programs that read an account's rent-epoch bytes.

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

| module | what it holds |
|---|---|
| `Verify/PromiseWords.lean` | the words |
| `Verify/PromiseHistory.lean` | the words over a history |
| `Verify/PromiseSigner.lean` | an address that only the program signs for |
| `Verify/PromiseSyntax.lean` | the macro `svm_call`; its header shows what it writes |
| `Verify/TokenWords.lean` | what a token transfer, burn or mint did |
| `Verify/HandlerForm.lean` | what a program written with `Handler` runs |
| `Verify/HandlerClosesForm.lean` | what `Handler.closes` adds: closing a record |
| `Verify/SignedClosesForm.lean` | `signedEntry`, then the close of a record |
| `Verify/CreateHandlerForm.lean` | what `Handler.createEntry` adds: creating a record |
| `Verify/DslCreateStep.lean` | the declaration of the record it creates |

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
External ELF loading, source extraction, input serialization, permissions and transaction rollback are outside this check (trusted under the `#124` TCB boundary and covered by differential tests).
After `lake build`, run `./scripts/check-certify-examples.sh`.

---

## License & Disclaimer

Licensed under the [Apache License, Version 2.0](LICENSE).

This repository is experimental and provided **for educational and research purposes only**. Do not deploy compiled binaries or example programs to mainnet with real funds without thorough independent auditing and end-to-end verification.
