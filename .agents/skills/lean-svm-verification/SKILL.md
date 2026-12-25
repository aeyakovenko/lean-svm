---
name: lean-svm-verification
description: >-
  Formal verification methodology, `handler = model` declarative DSL (`LeanSVM.Svm`),
  fast incremental build planning, and `LeanSVM.Verify` proof toolkit guide for Solana
  programs written in Lean 4 with `lean-svm`. Activate whenever designing, porting,
  verifying, reviewing, or refactoring formal proofs for a `lean-svm` Solana program
  (DeFi protocols, vaults, AMMs, lending markets, escrows) to minimize Audit Surface LOC
  using declared `Handler`s and
  `dsl_entry`, `#audit_check`, `WitnessKit`, lazy-split incremental builds, and
  pure-kernel proofs (`[propext, Classical.choice, Quot.sound]`).
---

# `lean-svm` Formal Verification Methodology & Declarative DSL Guide

Write **minimal-audit-surface, `handler = model`, fast-compiling, pure-kernel Lean 4 programs and proofs** over real Solana entrypoints, verified end-to-end down to certified sBPF v3 `.so` binaries and LiteSVM execution.

---

## 0. Audit-First Architecture (`handler = model` & Audit Surface LOC)

Human auditors do **not** read kernel-checked proof bodies — they read the **Audit Surface**. Optimize relentlessly for Audit Surface clarity and smallness, not cosmetic `Proofs/` line-golfing.

### 0.1 Primary Metrics
1. **Audit Surface LOC:** `Impl/` + deployed `ProgImpl` + `Audit/` + one-time `lean-svm` `SvmAud` (target `Audit / (Impl + ProgImpl) <= 1.0x`, ideally `< 0.35x`).
2. **Pure-Kernel Soundness:** Strictly `[propext, Classical.choice, Quot.sound]` — `0` `sorry`, `admit`, `native_decide`, `bv_decide`, `Lean.ofReduceBool`, `Lean.trustCompiler`, custom axioms, or unconstrained existentials.
3. **100% Non-Vacuity (`Witnessed` / `*NV`):** Every promise in `AllPromises` has an exact 1-to-1 concrete witness on the real dispatcher (positive mutation + pass↔fail negative reject).
4. **Real-Dispatch & Binary Fidelity:** Promises hold over the **exact deployed `dispatch`** compiled into the certified `.so` (`validateProgramRefinement = true` + `FullCursorReplayCertificate` / `ChainRefines`) and validated against LiteSVM.

### 0.2 Four-Directory Program Layout (Enforced by `LeanSVM.Svm.Checker`)
Every verified program splits cleanly into four namespaces checked by `#audit_check` (`LeanSVM.Svm.Checker`):

| Directory | Human-Audited? | Role & Allowed Imports |
|---|---|---|
| `<Prog>/Impl/` | **Yes (per program)** | Declarative `Handler` definitions (§2.1), and nothing else: no entry, no step written by hand. The deployed module next to it (`<Prog>.lean` or `<Prog>/Program.lean`) holds the entries that compile them and `dispatch`. Imports `LeanSVM.Program`, layout/constants. |
| `<Prog>/Audit/` | **Yes (per program)** | Protocol promise statements (`AllPromises`, marked `@[irreducible]`) + `*NV` witness signatures. **FORBIDDEN imports:** `<Prog>.Proofs.*`, `<Prog>.Verify.*`, `LeanSVM.CPI`, `LeanSVM.Verify.QueryByte`. |
| `<Prog>/Proofs/` | **No (kernel-checked)** | Proofs of every promise & `*NV` witness (`Proofs/<Op>.lean` + `Proofs/<Op>NV.lean`). Do NOT cosmetically line-golf once clean and fast! |
| `<Prog>/Abi/` | **Tests / `#guard`** | Concrete fixtures (`Fixtures.lean`) and `#guard` tests executing real `<Prog>.entrypoint` (never mock dispatchers). |
| `<Prog>/AUDIT.md` | **Yes (entry point)** | Rust-engineer-readable audit guide: user stories from genesis, exact Audit Surface LOC accounting, certified `.so` SHA-256, and explicit external risk list (e.g., **Price, Keeper, Counterparty**). |

**One-Time Audited `lean-svm` Surface (`LeanSVM/Svm/Spec/README.md` & `AUDIT.md`):**
- `LeanSVM.Svm.Spec` — zero-import clean-room SVM account-database DSL (`Acct`/`Db`/`Ix`, `OwnRule`/`Prog`/`World`, `Step`/`Reach`, `Witnessed`).
- `LeanSVM.Svm.Chain` — compiler-validator-free bytes-chain statement (`ChainRefines`, `ChainExecSpec`, `RawOutcome`).
- `LeanSVM.Program` — one import, with imports only: `Query`, `Handler` and its entries, calls, and `Transactions`. Names stay in the namespaces of their modules.
- `LeanSVM.Svm.WitnessKit` — fast concrete buffer & `Chain` builders (`mkZeroBytes`, `patchFieldList`, `mkChain`).
- `LeanSVM.Svm.Checker` — `#audit_check` / `#audit_report` enforcing import rules, reachability (`0 DEAD IMPL`), strict axioms, and 1-to-1 non-trivial witness bijection.

### 0.3 True `handler = model` — ZERO Dead Shadow Handlers
- **NEVER** write a dead shadow `Handler` alongside a raw `SolanaM` handler that `dispatch` does not actually call — `#audit_check` flags `DEAD IMPL` and pre-merge review flags shadow divergences as P1.
- Write the **real deployed handler** as a `Handler`, wire `dispatch` directly to it (via `dsl_entry`, §2.2), recompile and certify `build/<prog>.so`, and pass the full LiteSVM suite.
- When proving promises over an existing non-DSL handler prior to DSL migration, state promises directly over the real `dispatch` (`runProg` / `progOk`) and reuse existing verified handler specs directly.

---

## 1. Fast Incremental Build & Lazy-Split Planning (Plan Before Line 1!)

Lean 4 / `lake` is incremental **per-file (`.olean`), NOT per-declaration**. A 5,000-line monolithic proof file costs 10–14 minutes per edit; a lazy-split 300-line leaf compiles in **15–30 seconds**. Always plan your file DAG before writing line 1:

1. **Hard File-Size Target (`<= ~1,500` LOC per `.lean` file — Split From Minute 0):**
   - **ALWAYS split universal safety proofs and concrete `*NV` witnesses into separate leaf files:**
     - `Proofs/<Op>.lean` — universal backward/forward promises (compiles once and stays cached).
     - `Proofs/<Op>NV.lean` — imports `Proofs/<Op>` + `Abi/<Op>`, proves all `*NV` witnesses + `<op>_complete` (~200–400L, compiles in ~10–20s).
   - If ANY `Proofs/*.lean` file approaches **~1,500 lines**, immediately **lazy-split** the already-green top lemmas into a cached helper leaf (`Proofs/<Op>Helpers.lean`) before writing more.
   - Keep individual helper lemmas **< 80 lines** so nothing approaches Lean's default 200k heartbeat cap (never raise `maxHeartbeats` or `maxRecDepth`).
2. **Protect High-Fanout Root Modules (`Dispatch.lean`, `SimpleOps.lean`, `VaultOps.lean`, `Audit/Common.lean`, `Check.lean`):**
   - Editing a high-fanout root module invalidates every downstream `.olean` (often an 8–10m cascade).
   - **Rule:** Put each new DSL handler in its own leaf (`Impl/<Op>Dsl.lean`), develop and verify standalone handler proofs in leaf modules FIRST (~15–30s builds), and wire high-fanout dispatch/umbrella modules **ONCE at the very end**.
   - Mark top-level promise bundles `@[irreducible] def AllPromises` so cumulative hygiene checks do not re-unfold 30+ promises in one timeout.
3. **Fast Leaf Edit-Compile Loop:**
   - During iteration, build **ONLY your own leaf** (exclude repo-wide umbrella modules like `MyProtocol.lean` / `TypedHygieneCheck.lean`):
     ```bash
     lake build MyProg.Proofs.<Op> > /tmp/build_<op>.log 2>&1
     ```
   - **NEVER** pipe `lake build` or `lake env lean` through `| head` or `| tail` (causes silent SIGPIPE hangs). Always redirect `> /tmp/...log 2>&1` and inspect the log afterwards.
   - Run `lake build MyProg.Check` (~30s) only after your leaf passes with 0 errors and 0 warnings.
4. **30-Line `*NV` Witnesses (`decide +kernel` + Universal Backward Promise):**
   - **NEVER** write 2,000-line hand-stepped forward proofs for concrete `*NV` witnesses!
   - Prove `progOk c pid ms sg ix = true` via **`decide +kernel`** on your passing `Abi/` fixture (or `handleOp ... = .ok () ...` + a 2-line `dispatch_op_eq`), then feed that into your ALREADY-PROVED universal backward promise to obtain all post-state invariants in ~30 lines (~2s compile).
   - **NEVER** build large accounts (165B SPL, 320B Market, 976B Portfolio) with `Array.ofFn` — use `LeanSVM.Svm.WitnessKit` (`mkZeroBytes`, `patchFieldList`, `mkChain`).
   - **NEVER** run `#eval` on full `serializeTx` / `serializeTxWithCpi` (can spin 15+ min at 100% CPU). Use `WitnessKit` or `WitnessAuto.fastSerializeMem` + `decide +kernel`, and wrap CLI probes in `timeout`.

---

## 2. The Declarative DSL (`handler = model`)

One import in `Impl/` and `Audit/`, then open the namespaces that the file uses:

```lean
import LeanSVM.Program
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
```

### 2.1 One Form: `Handler`
- **`Handler`** (`LeanSVM/Verify/HandlerForm.lean`): the accounts and their checks (`AccountSpec` — writable, signer, owner, lamports unless the owner is `.any`, size, magic/tag), which accounts must differ, what it reads (`Query`), what it computes (`Scalar`), what it writes to each of its `k` targets (`Writes`), the log line, and one step `after` the writes. It is a function of the slot, or of the clock (`Handler.ClockNow`).
- **A call** is that last step: `SplTransferCall` for a token transfer, `BoundCpiSpecExt` for any other program.
- **`Handler … .closes target dest`:** a `Handler` whose last step closes a record: all lamports to `dest`, data length 0, owner back to the System program. Nothing of the record is left within the transaction either (no same-tx revival, no marker needed). The address is free again, so never close a record that must be unique for good.
- **An address check in front:** `Handler.entryPda`. A call signed for the checked address: `Handler.signedEntry`. A new account at the checked address: `Handler.createEntry`, which names the account and creates it after the writes of the handler.
- **Where it lives:** in `Impl/`. There the last step may use `do`, `if` and the declared calls (`toAfterSigned`, `SplTransferCall.after`, ..), and nothing else of the SDK that reads or writes: `#audit_check` refuses it by its name. The entry points, and code written by hand, belong in a module of the deployed program, one that `#audit_check` gets in its list. A program declares a `Handler` and never a `VerifiedHandlerN`, which is the part without the last step.

### 2.2 Compiling `handler = model` Directly to Certified sBPF (`dsl_entry`)
The entry point is one line, and it is equal to the declaration (`DslEvent.verifiedBody_eq`), so theorems about `Handler.entry` speak about the compiled code:

```lean
def depositEntry (input : Ptr) : SolanaM Unit := dsl_entry deposit getClockSlot Err.invalidAccountData input

theorem depositEntry_eq : depositEntry = Handler.entry deposit getClockSlot Err.invalidAccountData :=
  funext fun _ => DslEvent.verifiedBody_eq _ _
```

Several handlers: `unroll_entry (dispatchRows rows bad input)`, with one `dsl_entry` definition for each row. A helper that `dsl_entry` does not know is named in `unroll_entry [helper] (Handler.entry ..)`.

What a successful instruction did: `Handler.ran_no_call`, `Handler.ran_call`, `Handler.ran_transfer`. That an instruction succeeds: `Handler.works_*`. See "Proving a DSL Handler" in the README.

### 2.3 Fast Concrete Witness Builders (`LeanSVM.Svm.WitnessKit`)
```lean
-- Build accounts in O(|fields|) with @[simp] byteArrayRead_patchFieldList
let data := patchFieldList (mkZeroBytes Market.size.toNat)
  [ (0, u32ToLeBytes MAGIC_MARKET)
  , (Market.statusOff.toNat, #[STATUS_ACTIVE])
  , (Market.lastOracleSlotOff.toNat, u64ToLeBytes 100) ]
-- Build Chains whose account lookups reduce by `rfl` (`mkChain_lookup`)
let c := mkChain [(mktKey, mktAcct), (payerKey, payerAcct)] slot
```

### 2.4 Audit Surface Checker (`LeanSVM.Svm.Checker`)
A program without one `AllPromises` still gets its code checked: `#impl_check <Prog> <Prog>.Program.entry [<Prog>.Program, ..]` refuses a step in `Impl/` that no field shows, a module of the program that is not on the list, and an empty `Impl/`. It prints the lines of the listed modules, which a reader reads by hand: keep them to the entries and the compiled copies (`Query.shared`). Modules that several programs use (records, layouts) go into a second list, `.. shared [<Lib>.Records, ..]`, and are held to the rules of `Impl/`. `#audit_check` includes this check of the code.

Run `#audit_check` / `#audit_report` in `<Prog>/Check.lean`:
- Enforces `Audit/` import isolation (zero `Proofs/`, `Verify/`, `CPI`, or `QueryByte` imports).
- Walks live `dispatch` reachability and flags any `DEAD IMPL` shadow handlers.
- Enforces **1-to-1 `Witnessed` pairing** (`Foo` ↔ `FooNV` / `FooWitness` in the same namespace) and rejects syntactic tautologies (`∃ n, n = n`, `n ≤ n`, `True ∨ ...`, `∀`-wrapped) and vacuous premises (`x ≠ x →`, `0 = 1 →`, `a = 1 ∧ a = 2 →`).
- Checks axioms strictly `[propext, Classical.choice, Quot.sound]` and reports exact `Impl`, `ProgImpl`, `Audit`, `SvmAud`, `Proofs`, and `Abi` code LOC.

### 2.5 Environment-Independent Certified-ELF Discharge
Always use the **zero-`Lean.Environment`** replay-certificate stack (NEVER introduce legacy `StrictElfArtifact` or `Lean.Environment` dependencies):
- `CheckedArtifact expectedSize expectedSha256Hex` + `FullReplayCertificate` / `FullCursorReplayCertificate` + `LowerReachEndToEnd.checkedCursorRuntimeObligations_of_replay` + `svm_source_sim` (`SourceSimulationGen`).
- `verifyCertifiedElfBytes_assembled` (`LeanSVM.SBPF.ElfReadback`) proves ELF64 sBPF v3 readback universally without per-binary OOM.
- `LeanSVM.Svm.Chain.ChainRefines` states the top-level binary-to-source theorem without pulling compiler validators into the audited surface.

### 2.6 Keeping Certification Tractable (`--certify`)
A join point is the code after an `if`, `match` or `←` with branches; what differs between the arms is passed to it.
- **A record with a constant field cannot cross a join** (`replay jump rejected`, #218). A record whose fields are all
  computed can (#231), also when an `if` chooses it. Where a branch gives a constant field (`{ a := 0, over := true }`),
  return single words from the branches, or let the branch return `Unit` and only check, then read the fields after it,
  unconditionally.
- **Keep few joins open and few values alive across them.** One observed failure: a join taking 63 source values
  (about 100 registers) with 81 to 94 joins open had no certificate after 30 minutes. A handful is fine; the limit
  in between is not measured.
- **Prefer a check that ends at once** (`check`, `require`) or `select` to a branch that computes and continues.
- **Cut large handlers with `@[noinline]` helpers that take few arguments.** Inlined helpers add their joins to
  the caller's.
- A time that doubles with each added branch is a search problem, not size: report it with a small program.

---

## 3. Soundness, Anti-Circularity & Hard-Won Solana/SPL Traps

### 3.1 Non-Negotiable Anti-Circularity & PDD Rules
1. **Minimal, auditable TCB (`Assumptions.lean`):** Hypotheses may ONLY be runtime-enforced SVM rules (ownership, signers, writable flags, CPI privileges, SHA-256 PDA derivation, serialized input layout, atomic tx revert) and named on-chain deployment facts (e.g., admin key burned, mint is classic SPL Token v1).
2. **Prove the negation before naming an assumption:** False assumptions make every theorem vacuous (e.g., global SHA-256 PDA injectivity over infinite `List UInt8` is provably false by pigeonhole: `LeanSVM.Verify.not_global_pda_injective`). Use finite `PdaListDistinct`, `IsOffCurvePda`, or `PdaTargetSeedUnique`.
3. **NEVER put conclusions inside a step relation or `Valid` struct:** No `*Pres`/`*Bound`/`*Delta` fields in `Valid`. Every preservation property MUST be proved from the real handler.
4. **Compute values deterministically from state:** Never pass caller-chosen free variables for PnL, fees, balances, or vault deltas; read real committed account bytes / `ChainAcct.splAmount`.
5. **Never silently restrict the adversary:** Do not freeze prices or fix positions unless named in the theorem identifier and docstring.
6. **Proof-Driven Development (PDD) for EVERY smart-contract bug fix** (especially externally reported bugs — never blindly apply an external patch):
   1. Independently audit root cause (griefing, DoS, aliasing, rounding, cross-ix).
   2. Prove the bug first: concrete Lean counterexample/exploit witness AND failing LiteSVM/sBPF test on unfixed code.
   3. Implement minimal clean-room fix.
   4. Prove the safety invariant on the fixed code (3 axioms, 0 sorry) and verify the same LiteSVM exploit test now rejects cleanly.

### 3.2 Hard-Won Traps & Exact Fixes (Zero Repeat P0/P1s)
1. **Read the ACTUAL handler code first:** Never assume checks from an opcode name (e.g., permissionless third-party deposits vs owner-signed withdrawals, empty-market oracle snaps, close-account zero-leg checks).
2. **Unassailable `*NV` non-vacuity witnesses:**
   - Pin ALL setup fields (`LocalTxSetup c ms sg ix pid`, `VaultLive c ms` for SPL ops, `0 < ix.size`, exact op byte `byteArrayRead ix 0 = IxOp.<op>`).
   - **Positive `*NV`:** Assert ACTUAL post-state mutations — BOTH program account changes AND SPL token balance deltas (`src' = src0 - amt`, `vault' = vault0 ± amt`, `dst' = dst0 + amt`) whenever tokens move.
   - **Negative/Reject `*NV`:** Use the **SAME valid fixture** and prove BOTH `progOk c pid ms badSg ix = false ∧ (runProg c pid ms badSg ix).accts = c.accts` AND `progOk c pid ms goodSg ix = true` (proving the tested check alone flips pass ↔ fail).
   - Never collapse all `.err _` to one verdict string in negative tests, and never test rollback on a failing path that never mutated writable state.
3. **Mandatory SPL / Cash promise clauses:**
   - Pin **`vault.key = d0.vaultPda ∧ mint.key = d0.quoteMint`** in every cash/SPL promise.
   - User-signed SPL deposit authority MUST match exact Agave/Runtime delegate precedence:
     `(splOwner = signer.key ∧ (splDelegateOpt ≠ 1 ∨ splDelegate ≠ signer.key)) ∨ (splDelegateOpt = 1 ∧ splDelegate = signer.key ∧ amt ≤ splDelegatedAmount)` (reuse a single shared `splV1AuthOk` helper — never duplicate).
   - Promote **`PostGen.others` & `PostGen.othersNone` UNCONDITIONALLY** (never gated inside `tok.key = splTokenProgId → ...`).
   - Document classic-SPL vs Token-2022 scope explicitly (`defaultCpiHandler` covers classic SPL v1; Token-2022 requires explicit TLV extension guards via `LeanSVM.Token2022.requireSafeMintTlv` + `LeanSVM.Verify.Token2022Specs` and `splTransferCheckedWithExtra` for transfer hooks).
4. **Zero floating existentials, split-state conclusions, or unconstrained binders:**
   - Every existential intermediate state must chain deterministically from entry `s` to final `t`; all conclusions must hold at final `post` (not an intermediate `mid` before a final dust sweep).
   - Never gate a conclusion on an unproved stack-room property of an existential intermediate state — discharge stack room from the entry state `s`.
   - Every proof leaf passes `LeanSVM.Verify.Hygiene.auditNamespace` (0 unconstrained existentials, 0 omega-tautologies, strictly `[propext, Classical.choice, Quot.sound]`).
5. **Strict `.lean` hygiene (Zero P0s):**
   - `<= 120` columns on EVERY line, `0` trailing whitespace, EOF newline.
   - `0` `;` or `<;>` ANYWHERE in `.lean` files (including inside comments!).
   - `0` `sorry`, `admit`, `native_decide`, `bv_decide`, `maxHeartbeats`, `maxRecDepth`, `set_option hygiene false`.
   - `decide +kernel` ONLY for closed constants/disjointness and concrete `*NV` witnesses — **NEVER** on universal `SolanaM`/dispatch specs.
   - Reuse upstream lemmas (`CPI.mem_writeU64_outside_nat`, `pubkeyCopy_ok_iff`, `rfl` for `mkChain`, `transferWrites_dirty`) instead of hand-rolling duplicates.
   - **Tactic/compiler hygiene:** Never use `elab` hacks to access `private` symbols; strip both `Expr.mdata` and `Expr.letE` in exported `TacticM` classifiers; bind `m[k]` before `m.erase k` and use `a.modify i` for FBIP performance.

---

## 4. ROI-Ordered Solana Verification Checklist (13 Steps)

Work top-to-bottom. **Steps 1–6** catch the vast majority of mainnet exploits; **Steps 7–9** complete safety; **Steps 10–13** add economic bounds, liveness, and binary assurance.

| Priority | Step | What to Prove (Over Real `dispatch` / Handlers) | Key Tool |
|---|---|---|---|
| **Core** | **1. Dispatch & admin surface** | Every opcode enumerated; unknown/short input rejects; privileged ops key-gated or dead when admin key is zero. | `Handler`, `OpContractAuto` |
| **Core** | **2. Authorization** | Every write to user-owned state requires owner's signature (or explicit permissionless spec condition like unhealthy liquidation / stale wind-down). | `AccountSpec`, `requireSigner_spec`, `serializeTx_isSigner_iff` |
| **Core** | **3. Account validation & binding** | Owner, magic/discriminator, exact size (`==`), canonical PDA bump & seeds, `has_one` links, mint/vault/token-program pinning, writable non-aliasing. | `AccountSpec`, `ValidSerializedInput`, `PdaListDistinct`, `IsOffCurvePda` |
| **Core** | **4. CPI safety** | Callee program ID pinned; PDA signer seeds match authority; source/dest/amount bound to validated accounts; untrusted callees cannot touch our accounts. | `SplTransferCall`, `BoundCpiSpecExt`, `SplTransferAuto`, `CpiDecodeTactic`, `CpiStageTactic` |
| **Core** | **5. Arithmetic & rounding** | Zero overflow/underflow/div-by-zero/truncation; every rounding favors protocol (`mulDiv64` / `mulDiv64Ceil`). | `MathAuto`, `UInt64ArithAuto`, `SharePoolTactic` |
| **Core** | **6. Per-handler conservation (prices free)** | `Δ(splBalance vaultTok) = Δ(internal accounting)` and solvency (`C+I+R+S+F ≤ V`) hold with prices unconstrained. | `Handler.ran_transfer`, `VaultLedgerTrace`, `WritesWithin` |
| **Safety** | **7. Account lifecycle** | Init-once (from dirty memory); close drains the lamports, sets the data length to 0 and gives the account back to the System program (no same-tx revival). | `Handler.closes`, `CPI.zeroWords_exact` |
| **Safety** | **8. Oracle authenticity** | Feed owner & ID pinned; staleness, confidence, and clamp (`maxMoveBps`) enforced; stale oracle blocks risky ops while permitting exits. | `OracleBoundsTactic`, `getClockSlot_spec` |
| **Safety** | **9. Trace-level invariants** | Solvency vs real `ChainAcct.splAmount` & non-signer authorization hold across arbitrary interleaved txs, slot ticks, oracle updates, and unsolicited donations (`V ≤ splAmount`). | `LeanSVM.Svm.Spec` (`Reach.preserves_inv`) |
| **User / Live** | **10. Non-signer loss bounds** | Without owner's signature, claim drops ONLY via spec mechanisms (PnL, funding, unhealthy liquidation, pro-rata ADL); idle-user & cross-market non-interference. | `SeparationFrameTactic`, `MonoTransportTactic`, `ReadsWithin` |
| **User / Live** | **11. Signed-tx economic bounds** | Signed trade respects declared limits; share mint/redeem favors vault (`immediate cash-out ≥ amt − fee`); insurance fronting bounded. | `SharePoolAuto`, `SharePoolMath`, `QueueDrainAuto` |
| **User / Live** | **12. Liveness & DoS** | Single-signer exit succeeds with bounded CUs/accounts in any honest-leader slot; censorship cannot poison or expire later exits. | `ConstructiveChainAuto`, `defaultCpiHandler_*_succeeds` |
| **Binary** | **13. Binary-level assurance** | Certified sBPF v3 `.so` (`lean-svm certify` + `build --certify`), `ChainRefines` / `FullCursorReplayCertificate`, pinned `.so` SHA-256 + LiteSVM suite. | `LeanSVM.Svm.Chain`, `CheckedProgramAuto`, `SourceSimulationGen` |

**Adversarial Minority Leader Model (`K = 4` Slots):** Safety theorems (Steps 1–9) hold automatically across passing time (`TransactionStep.timePasses`) and arbitrary instructions of other programs (`EntryStep.other`). For DeFi protocols also prove: (a) **K-slot oracle blackout bound** (`maxMoveBps` compounded over `K + 1 = 5` slots, `mmBps + maxMoveBps ≤ imBps`, `liqFeeBps ≤ mmBps` ⇒ `shortfall = 0`), (b) **toxic-flow edge bound** over `maxFeedAge + K`, and (c) **censorship-resilient liveness** (exit succeeds in any honest-leader slot).

---

## 5. Supporting `LeanSVM.Verify` Proof Toolkit

When proving protocol math, multi-tx traces, or bridging existing non-DSL handlers before DSL migration, organize proofs around **four battle-tested frameworks** and reuse upstream `LeanSVM.Verify.*` kits (never hand-roll byte-framing walls):

1. **Two-Tier Refinement (`Compiled ⊑ AbstractStep`):** Prove per-opcode refinement ONCE onto a typed `AbstractWorld` (faithful to real committed bytes — never ghost stubs), prove protocol math purely on `AbstractStep` in small leaves, and lift to arbitrary compiled `AccountDb` traces in 1 line (`OpContractAuto`, `MultiProgSim`, `CpiChainStepAuto`).
2. **Separation Logic & Reflective Framing (`SeparationFrameTactic`):** `AcctPred`/`owns*`/`ModifiesOnly`/`FrameOn`/`svm_acct_frame`, plus `checkSortedDisjoint_sound` / `svm_layout_disjoint` (12 fields = all 132 pairs in ~40 hb via `rfl`).
3. **Monotonicity & Frozen-Field Transport (`MonoTransportTactic`):** `FrozenAcross`/`MonoNatAcross`/`PersistentAcross` + `svm_mono_bfs` (~66 hb for 6-hop conjunctive transport).
4. **Rely-Guarantee Multi-Program CPI (`RGModule` / `CpiChainStepAuto`):** Purely operational `Rely_i` (never circularly mentioning `Inv_i`), pairwise `Guar_j ⊆ Rely_i`, composed via `rg_n_compose`.

### High-Leverage `LeanSVM.Verify.*` Kit Map
*(Full symbol reference: [`references/api-cheatsheet.md`](references/api-cheatsheet.md) and topic guides in `references/`.)*

| Need | Primary Module(s) & Key Tactics / Combinators |
|---|---|
| **Struct layouts & accessors** | `TypedStruct` (`svm_struct`, `read`/`readBytes`/`set_f`/`zeroWords_read`), `StructFrameAuto` (`svm_layout_ctx`, `svm_struct_update`, `svm_field_eq`) — [struct-update-auto.md](references/struct-update-auto.md) |
| **Symbolic execution & frames** | `SymExec` (`svm_symexec +split`, `svm_frame_close`), `HandlerStepAuto` (`svm_peel_body`), `AccountFrameAuto` (`StepFrame`, `svm_step_compose`), `MultiAccountFrameAuto`, `Specs` (`mvcgen`) — [account-frame-auto.md](references/account-frame-auto.md), [handler-step-auto.md](references/handler-step-auto.md) |
| **Loops & struct arrays** | `LoopAuto` (`svm_loop_{eqs,frame,check,inv,fwd}`), `TypedArrayAuto` (`ArrayLayout`, `StructArrayLens`) — [loop-auto.md](references/loop-auto.md), [typed-array-auto.md](references/typed-array-auto.md) |
| **Tx commit & multi-op dispatch** | `TxCommitAuto` (`svm_commit_wire`), `TxEnv`/`DispatchAuto` (`svm_peel_prefix`, `svm_wire_handler`), `OpContractAuto`, `HandlerWireAuto` — [tx-commit-auto.md](references/tx-commit-auto.md), [dispatch-auto.md](references/dispatch-auto.md), [handler-wire-auto.md](references/handler-wire-auto.md) |
| **SPL / CPI / Token-2022** | `SplTransferAuto` (distinct/self/delegated/wSOL + Token-2022 TLV guards), `CpiInvokeAuto`, `CpiStageTactic`, `CpiDecodeTactic`, `CpiCommitAuto`, `ConstructivePdaTransferAuto`, `Token2022Specs` — [spl-transfer-auto.md](references/spl-transfer-auto.md), [cpi-invoke-auto.md](references/cpi-invoke-auto.md) |
| **Arithmetic, share pools & oracles** | `MathAuto` (`u64_arith`, `mulDiv64_lift`), `UInt64ArithAuto` (`svm_u64_norm`, `svm_u64_arith`), `SharePoolAuto`/`SharePoolTactic`/`SharePoolMath`, `QueueDrainAuto`, `OracleBoundsTactic` — [u64-arith-auto.md](references/u64-arith-auto.md), [share-pool-math.md](references/share-pool-math.md) |
| **Forward execution & multi-program traces** | `ConstructiveChainAuto` (`svm_chain_fwd`), `CpiChainStepAuto` — [constructive-auto.md](references/constructive-auto.md), [constructive-chain-auto.md](references/constructive-chain-auto.md), [cpi-chain-step-auto.md](references/cpi-chain-step-auto.md) |
| **Hygiene & certified ELF** | `Hygiene` (`auditNamespace`, `auditRecordLinkage`), `CheckedProgramAuto`, `SourceSimulationGen` (`svm_source_sim`) |

*Rule:* If a generic boilerplate pattern repeats across `≥ 2` proofs and no kit covers it yet, lift the generic abstraction upstream into `lean-svm` (0 consumer identifiers) instead of duplicating it downstream.

---

## 6. Parallel Execution, 6-Step Worktree Loop & Pre-Merge Audit Gate

### 6.1 Worktree & Concurrency Hygiene
- **Isolated `.lake` per worktree (`st_nlink == 1` ALWAYS!):** Create worktrees with `git worktree add --detach` + `cp -a --reflink=auto .lake` (**NEVER `cp -al` hardlinks** and NEVER symlink `.lake/packages` across worktrees that may hold different dependency pins).
  - *Why:* Lean 4.36 `lake` truncates and rewrites `.trace` files **in place (`O_TRUNC`)**. Hardlinked `.lake/build` files (`links > 1`) cause concurrent sibling worktrees to silently clobber each other's `.trace` inodes and trigger infinite 500-job rebuild cascades!
  - *Mandatory check after creating any worktree:* verify `stat -c '%h' <wt>/.lake/build/lib/lean/<Root>.trace` outputs **`1`**. If any build exhibits surprise full-repo cascades, immediately check `stat -c '%i links=%h'` across sibling worktrees and atomically break hardlinks (`copy2` + `os.replace`).
- **Disjoint file ownership:** Parallel workers touch ONLY their assigned opcode/program files (`Impl/<Op>Dsl.lean`, `Audit/<Op>.lean`, `Proofs/<Op>.lean`, `Proofs/<Op>NV.lean`, `Abi/<Op>.lean`). Wire root umbrella files (`Dispatch.lean`, `Audit/Core.lean`, `Check.lean`, `MyProg.lean`) ONCE during merge.
- **No mid-spike rebasing:** Commit each finished piece locally into the worker's worktree branch so workers never thrash rebasing mid-spike.
- **Bounded scope & fresh handoffs:** Cap each worker to 1–3 files (or 1 complex opcode). If a worker bloats past ~1,000 turns or stalls >10m on one tail lemma, kill it and spawn a fresh 0-context finisher over the edits on disk (or bisect and land green opcodes first). Never run `pkill`/`killall` on `lake`/`lean`.
- **Surgical `edit_file` only:** On files >100 lines, patch only the target region (never full-file rewrites during iterative repair).

### 6.2 The 6-Step Parallel Work Loop
Run this exact loop for every parallel worker branch:
1. **Local worktree build:** Commit finished pieces locally until the slice compiles cleanly (`--wfail`, `Hygiene.auditNamespace`, certified `.so` + LiteSVM if handler code changed).
2. **Rebase onto `main`:** Rebase the completed worktree branch ONCE onto current `origin/main`.
3. **Cross-branch deduplication:** Inspect what landed on `main` since branch creation — **NEVER** leave re-implemented helpers/macros/elaborators (e.g., `splV1AuthOk`, fixture builders) duplicated under a second name; port cleanly onto `main`'s shared helpers.
4. **Pre-merge Astra review & local P0/P1 fixes:** Run a read-only pre-merge audit on the rebased commit checking all 6 items below, and fix every P0/P1 locally before pushing.
5. **Gated push to `main`:** Fast-forward/push if clean; if `main` moved underneath you, `GOTO 2`.
6. **Schedule next item:** Immediately assign the freed worker to the next opcode/module.

### 6.3 Pre-Merge Audit 6-Point Checklist (Block Merge on Any P0/P1)
1. **Soundness & axioms:** Strictly `[propext, Classical.choice, Quot.sound]`, `0` `sorry`/`admit`/`native_decide`/`bv_decide`, `0` unconstrained existentials (`Hygiene.auditNamespace`), no `decide +kernel` on universal specs.
2. **Real-dispatch & `handler = model` fidelity:** Deployed `dispatch` executes the verified handler (`compiled = spec` by kernel `rfl` or exact verified refinement), `.so` re-certified & SHA-pinned if code changed, full LiteSVM suite green.
3. **Non-vacuity & semantic completeness:** 1-to-1 `Witnessed` `*NV` witnesses (positive account+SPL mutation + same-fixture pass↔fail negative), zero floating existentials, zero split-state conclusions, exact delegate precedence & unconditional frame clauses.
4. **Audit Surface isolation & deduplication:** Zero forbidden imports in `Audit/`, zero `DEAD IMPL` shadow handlers, zero duplicated helpers/macros across branches, zero orphan modules.
5. **Strict `.lean` hygiene:** `<= 120` cols, `0` trailing whitespace, EOF newline, `0` `;`/`<;>` anywhere (even comments), `0` warnings under `--wfail`, zero heartbeat/recDepth bumps.
6. **Incremental build hygiene:** No newly added monolithic `> 2,000L` proof files (split `Proofs/<Op>.lean` + `Proofs/<Op>NV.lean`) and no avoidable edits to high-fanout root modules during inner loops.

### 6.4 Verification & Release Runbook
```bash
# 1. Fast leaf check during iteration (never pipe through | head / | tail!)
lake build --wfail MyProg.Proofs.<Op> MyProg.Proofs.<Op>NV > /tmp/leaf.log 2>&1

# 2. Audit surface, 1-to-1 witnesses, DEAD IMPL & axiom gate
lake build --wfail MyProg.Check > /tmp/check.log 2>&1

# 3. Certified sBPF v3 ELF build + LiteSVM adversarial tests (whenever handler code changes)
lake exe lean-svm certify MyProg MyProg.entrypoint
lake exe lean-svm build MyProg MyProg.entrypoint -o build/my_prog.so --certify
```
