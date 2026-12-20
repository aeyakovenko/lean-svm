---
name: lean-svm-verification
description: >-
  Formal verification methodology and `LeanSVM.Verify` proof toolkit guide for
  Solana programs written in Lean 4 with `lean-svm`. Activate whenever writing,
  architecting, reviewing, or refactoring formal proofs for a `lean-svm` Solana
  program (e.g., DeFi protocols, vaults, AMMs, lending markets, escrows) to
  structure succinct, non-circular, kernel-pure proofs using `Std.Do`/`mvcgen`,
  `WritesWithin`/`ReadsWithin` footprints, `ValidSerializedInput`, `FieldSpan`
  disjointness, enforced CPI isolation, Account-Database `ChainTrace`, and
  `VaultLedgerTrace`.
---

# `lean-svm` Formal Verification Methodology & Proof Toolkit

Write **succinct, non-circular, fast-checking, pure-kernel Lean 4 proofs** directly over real `SolanaM` handlers (`Program.dispatch`), using `LeanSVM.Verify` instead of ad-hoc memory/monad boilerplate.

---

## 0. Mandatory Standard: Four Battle-Tested PL / Formal-Verification Frameworks (Zero-Slop Architecture)

Every new protocol verification, bug-fix proof, or Strangler-Fig replacement MUST be structured around these **four battle-tested frameworks** (CompCert, Iris/VST/Bedrock2, seL4, UC / Rely-Guarantee) so proofs stay ~10× smaller, composable across N programs, and immune to hand-rolled byte-framing slop:

1. **CompCert — Two-Tier Refinement (`CompiledStep ⊑ AbstractStep`):**
   - **NEVER** prove multi-transaction safety, conservation, solvency, or liveness directly over raw `SvmState`/`ByteArray`/`AccountDb` traces!
   - **Layer 1 (Refinement, proved ONCE per opcode):** Define a pure, typed `AbstractWorld` (e.g., `Pubkey → Option Struct`) and a faithful relational abstraction `AbsRel progId c w` (NEVER an `abstractOf` stub or ghost parameter — every field must read real committed account bytes). For each compiled handler, prove `CompiledStep c c' → AbsRel c w → ∃ w', AbstractStep w w' ∧ AbsRel c' w'`.
   - **Layer 2 (Protocol Math, pure & fast):** Prove ALL protocol invariants (custody/conservation, frozen rules, outflow characterization, shortfall accounting, liveness) purely on `AbstractStep` / `AbstractTrace` in `< 300`-LOC leaves, then lift to arbitrary compiled `AccountDb` traces in 1 line via `refinement_lifts_trace`!
   - **Zero-Strength-Loss Rule:** Every opcode, mode (e.g., mode-0 ADL vs mode-1 takeover), step-indexed event provenance, and multi-step `Frozen`/`PflMmExact` postcondition must be preserved at equal or stronger tier — never drop opcodes or existentially quantify unlinked event lists.

2. **Iris / VST / Bedrock2 — Separation Logic & Reflective Frame Rule (`LeanSVM.Verify.SeparationFrameTactic`):**
   - **NEVER** write per-account `a ≠ b` / `inSpan` / `MemStackOr` boilerplate walls!
   - Use `AcctPred`, `owns`/`ownsSome`/`ownsNone`/`ownsOpt`, `ModifiesOnly`, `FrameOn`, and the 1-line `acct_frame_rule` (`svm_acct_frame`), plus reflective sorted-interval disjointness (`checkSortedDisjoint_sound` / `svm_layout_disjoint`: 12 fields = all 132 pairs in **40 heartbeats** via `rfl`) and `SymExec` (`svm_symexec` + `svm_frame_close`).

3. **seL4 — Monotonicity, Frozen-Field & Read-Only Transport (`LeanSVM.Verify.MonoTransportTactic`):**
   - **NEVER** re-prove frozen-authority, monotonic-counter, or persistent-status lemmas hop-by-hop across multi-tx chains!
   - Express them as `TracePreorder` / `ReflTransGen` / `FrozenAcross` / `MonoNatAcross` / `PersistentAcross` and discharge multi-hop conjunctive transport in 1 line with `svm_mono_bfs` (**~66 heartbeats** for 6-hop transport).

4. **UC / Rely-Guarantee — Compositional Multi-Program CPI Security:**
   - Model each program `P_i` as an `RGModule` with its own compiled `Step_i`, invariant `Inv_i`, purely operational `Rely_i` (what other programs may do — NEVER circularly mentioning `Inv_i`), and `Guar_i` (what `P_i` does), with pairwise compatibility `∀ i ≠ j, Guar_j ⊆ Rely_i`.
   - Compose N programs with `rg_n_compose` + `rg_lifts_compiled` so arbitrary interleaved N-program traces preserve `⋂_i Inv_i` with **zero Core-direct bypasses** and **zero tautological invariant conjuncts**.

**Leaf Budget & Strangler-Fig Rule:** Keep every new consumer proof leaf `< 300 LOC` (`< 450 LOC` in `lean-svm`), `≤ 120` chars/line, `0` `;`/`<;>` anywhere (including comments), `0` warnings under `--wfail`, `#eval LeanSVM.Verify.Hygiene.auditNamespace` in every leaf, and delete legacy slop one verified, Astra-audited promise at a time with ZERO loss of proof strength.

---

## 0.5 Minimizing Slop Proofs (`SLOP = P0` Architecture & Audit Standard)

Large proof suites rot when every new property copies another 1,000–5,000 LOC of raw `SvmState`/`ByteArray`/parser boilerplate (turning a 10K-LOC protocol into 300K–400K LOC of unauditable byte-slop). Treat **proof and code slop as a P0 merge blocker** alongside soundness:

### A. Keep Proof-to-Implementation Ratio Auditable (`~2:1–3.5:1`, Never `30:1`)
Structure protocol verification as a **4-layer Strangler-Fig stack** instead of monolithic per-story byte towers:
1. **Layer 0 — Canonical Compiled Handler Specs & Shared `svm_symexec +split` Write-Footprint Layer:** Prove each kernel/handler spec and its write footprint (`WritesWithin` / `SymFrame` / `StepFrame`) **ONCE** (`~3–10` lines per kernel using `svm_symexec +split`). Every downstream safety, oracle-frame, buffer-provenance, CPI, and multi-op dispatch theorem imports and reuses Layer 0 — **never** re-peel or re-symbolically-execute a handler in a second file.
2. **Layer 1 — Decoupled Certified Artifacts:** Keep certified ELF proofs (`CheckedArtifact` / `FullCursorReplayCertificate`, zero `Lean.Environment`) in tiny decoupled leaves.
3. **Layer 2 — Pure Algebraic Protocol Promises (`< 290` LOC/leaf):** Express economic invariants (solvency, margin/liquidation, ADL, share-pool math, exit games, wind-down, governance, incentives) over crisp typed `structure`s and `AbstractStep` relations, decoupled from raw byte offsets.
4. **Layer 3 — Compiled Boundary Glue & Multi-Program RG:** Connect Layer 0 compiled handlers to Layer 2 promises using reusable `LeanSVM.Verify.*` kits (`ConstructiveExitAuto`, `DispatchWaveAuto`, `CpiCallerTransport`, `DepthRgCpi`, `ConstructiveChainAuto`) rather than bespoke byte-framing walls.

### B. Whole-Family Strangler-Fig Replacement (Never 1:1 Split Byte-Slop)
- **NEVER 1:1 split** a 5,000-LOC legacy byte-level proof tower into twenty 250-LOC byte-level files — that preserves 100% of the slop and burns context/tokens rewriting the same tower multiple times.
- Instead: (1) build the reusable upstream `LeanSVM.Verify.*` kit (0 consumer identifiers) if a pattern repeats across `≥ 2` proofs; (2) rebuild the compact Layer 0–3 promise-level replacement with equal or stronger guarantees; (3) audit it; (4) **whole-file delete** the legacy tower in one atomic swap.

### C. The `SLOP = P0` Pre-Merge Audit Checklist (Block Merge on Any Hit)
`Hygiene.auditNamespace` only catches syntactic unbound existentials and non-standard axioms — every review MUST also block these **5 semantic & structural slop classes**:

1. **Duplicated Symbolic Execution, Helpers, or Macros:**
   - Re-peeling a handler or duplicating `peel`/`skip`/`ops_priv%`/`findLeg_readOnly` macros across leaves instead of strengthening & exporting the single canonical Layer-0 spec.
   - Copy-pasting an entire validator/checker to create a `@[csimp]` `*Fast` twin instead of factoring the shared core over parameterized lookup functions (`getBlock`, `getLive`).
   - Re-implementing an existing SDK helper (`CPI.writeInstruction`, `memWritePubkey`, `HandlerAuto.opDispatch`, `DoStep.do_fail_ne_ok`).
2. **Floating / Disconnected Existentials & Hidden Semantic Vacuity:**
   - Existential intermediate states (`∃ navIn pre swept mCtx`) that are not chained deterministically back to entry state `s` and forward to final state `t`.
   - Conclusions gated on an unproved property of an existential intermediate state (e.g., `8 ≤ priceIn.stackSp.toNat → …`) — ALWAYS discharge stack room from an entry hypothesis on `s`.
   - Split-state conclusions where property A holds at `mid` and property B holds at `post` (or payout holds at `swept` before a final `sweepResolvedDust`) — prove the 5-line read-only/frame lemma so **all** conclusions hold at `post`.
   - Forward-exit steps missing an explicit `.ok ()` execution witness (allowing rolled-back failures to satisfy the trace), or rollback regression tests whose `.fail` branch never mutates writable state before returning `.err` (making rollback assertions vacuous).
   - Error-mapping wrappers that collapse every `.err _` to a single expected verdict string (hiding unrelated failures inside negative tests).
   - Contradictory or unreachable trace premises (e.g., `s.slot < votingEnd` with no `AdvanceSlot` step to reach post-voting execution).
3. **Dead Wrappers, Redundant Conjuncts & Unused Noise:**
   - Wrapper theorems that merely rename binders or project a trivial corollary already exposed by an upstream theorem.
   - Unused hypotheses, unused named binders (`execPrice`, `s1`, `synced`), `And.intro` immediately destructured, redundant transitive imports, dead local helpers (`byteArrayToHex`), or stale doc comments that disagree with the theorem body.
   - Manually unrolled multi-turn concrete traces (`step1; step2; step3; step4`) where a 5-line inductive/recursive witness (`play_quiet` / `ExitTrace`) suffices.
4. **Accidental Quadratic / Non-FBIP Fast Paths & Tactics:**
   - Erasing from a `Std.HashMap` before reading it (forces shared refcount and quadratic bucket-array copies — always bind `next := m[k]` **before** `m.erase k`!).
   - Updating nested arrays with `let x := a[i]!; a.set! i (x.push v)` instead of `a.modify i (·.push v)` (copies `Θ(m²)` elements).
   - Recomputing loop-invariant work inside a memo fold (e.g., same-block cycle checks already computed by `acyclic`), or non-backtracking tactic matchers that commit to the first `StepFrame`/`TxPreserves` hypothesis when multiple writers exist.
5. **Orphan & Unwired Leaves:**
   - Every new proof leaf MUST be wired into the root module, aggregate hygiene module, and doc anchors (`check_orphans.py`, `check_docs.py`) before merging to `main`.

---

## 1. Non-Negotiable Anti-Circularity & Proof-Hygiene Rules

Apply these rules at **every** verification step:

1. **Minimal, auditable TCB (`Assumptions.lean`):** Hypotheses may ONLY be:
   - runtime-enforced SVM rules (account ownership, signers, writable flags, CPI privileges, SHA-256 PDA derivation, serialized input layout, atomic tx revert), and
   - named deployment facts (checked against mainnet state by a script: e.g., admin keys burned/zero, mint is classic SPL Token v1, immutable fee vaults).
   Keep all assumptions in a single `Assumptions.lean` file with a one-line justification each.
2. **Before naming an assumption, try to prove its negation:** A hypothesis that is false makes every theorem using it vacuous! For example, global SHA-256 PDA injectivity over infinite `List UInt8` is **provably false** by pigeonhole (`LeanSVM.Verify.not_global_pda_injective`). Always prefer finite computable distinctness (`PdaListDistinct`), Ed25519 curve separation (`IsOffCurvePda`), or fixed-target second-preimage resistance (`PdaTargetSeedUnique`).
3. **NEVER put conclusions in a step relation or `Valid` structure:** If a `Valid` struct or step inductive contains a field named `*Pres`, `*Bound`, or `*Delta`, the proof is circular. Every handler preservation property MUST be **proved** from the real `SolanaM` code.
4. **Compute ledger & spec values deterministically from state:** Never pass caller-chosen free variables for PnL, fees, balances, or vault deltas. Read actual SPL balances via `splBalance s vaultTok` or `ChainAcct.splAmount`.
5. **Never silently restrict the adversary:** Do not freeze prices, assume idle users, or fix position sets unless the restriction is explicitly named in the theorem identifier and docstring.
6. **Non-vacuity witness at every layer:** Always include a concrete witness running the *real* `dispatch` / handlers from a reachable genesis state (e.g., `init → deposit → trade → withdraw`, plus an unauthorized tx reverting atomically) — never use `fun _ => pure ()`.
7. **Strict pure-kernel axiom census:** Run `Lean.collectAxioms` on every headline theorem. Target **strictly `[propext, Classical.choice, Quot.sound]` ONLY** — 0 `sorry`, 0 `bv_decide`, 0 `native_decide`, 0 `Lean.ofReduceBool`, 0 `Lean.trustCompiler`, 0 custom axioms.
8. **Keep proofs fast and small:**
   - **Never raise `maxHeartbeats` or `maxRecDepth` above defaults.** If a proof needs more, split it or use `mvcgen` + `WritesWithin`.
   - Target **<5 s per lemma**, **<30 s per file**, one file per headline theorem + `Assumptions.lean` + `Composition.lean`.
   - Prefer `mvcgen` (`LeanSVM.Verify.Specs`) + write footprints (`WritesWithin`) + `FieldSpan` `decide` over manual `bind_ok_elim` chains and per-field frame lemmas.

9. **Hardened hygiene gate (`LeanSVM.Verify.Hygiene`):**
   - Run `Hygiene.auditNamespace "MyProtocol."` in CI: it fails on any **unconstrained / unused existential** (`∃ x, …` where `x` is never bound by an equation/relation) and on any axiom outside `[propext, Classical.choice, Quot.sound]`.
   - **NEVER use `decide +kernel` (or `native_decide`) on universal `SolanaM` / `dispatch` proofs.** Concrete-execution `decide` is not a proof about arbitrary states/inputs; prove universal symbolic statements (`mvcgen`, `svm_peel_all`, `handler_lift_*`). (`decide` / `decide +kernel` is permitted for tiny closed facts — `FieldSpan` disjointness, constants — and concrete non-vacuity *witness* certificates via `WitnessExecTactic`.)
   - Zero warnings with `lake build --wfail` or `lake env lean -DwarningAsError=true <file>` for a single file.

10. **Default to `LeanSVM.Verify.*` abstractions for ALL issue & protocol proofs:**
    - Whenever writing a new proof — including **bug-fix / proof-gap issue proofs**, exploit refutations, multi-tx witnesses, and security extensions — **check and reuse the `LeanSVM.Verify.*` kits & tactics first** instead of hand-rolling byte-readback, framing, dispatch-peeling, CPI/token-transfer, share-pool, certified-ELF, or multi-tx witness boilerplate.
    - Prefer high-leverage SDK layers: `WitnessExecTactic` (`svm_witness_step`/`svm_witness_chain`), `DispatchFrameTactic` (`svm_disjoint_ptrs`/`svm_dispatch_frame`), `CertifiedProgramAuto`, `MultiAccountFrameAuto`, `TokenTransferAuto`, `SlotFrameAuto`, `CpiCommitAuto`, `OwnerNiAuto`, `SharePoolAuto`, `QueueDrainAuto`, `ConstructiveChainAuto`, `HandlerWireAuto`, `TxWitness`, `ChainTrace`, and `VaultLedgerTrace`.
    - If a boilerplate pattern repeats across ≥2 consumer proofs and no `LeanSVM.Verify.*` helper covers it yet, **lift the generic abstraction upstream into `lean-svm`** (0 consumer-specific identifiers) before duplicating it downstream.

### Proof-Driven Development (PDD) for ALL Smart Contract Bug Fixes

Apply this workflow to **ALL** smart contract bug fixes (and formal model fixes) — **both internally discovered AND especially externally reported** (NEVER trust external reporter patches without independent audit!):

1. **Independently audit from first principles:** Analyze the root cause and check for griefing, DoS, account aliasing, rounding, and cross-instruction edge cases. Never blindly apply an external patch.
2. **Prove the bug first:** Construct a concrete Lean counterexample / refutation theorem (e.g., an exploit witness violating the invariant, or `not_global_pda_injective` refuting a false assumption) AND a failing LiteSVM/sBPF exploit test reproducing the exact violation on the unfixed code.
3. **Implement the minimal clean-room fix:** Fix the root cause cleanly while preserving on-chain ABI compatibility where possible.
4. **Prove the invariant on the fixed code & re-run the exploit test:** Prove the safety/conservation invariant (`0 sorry`, strictly `[propext, Classical.choice, Quot.sound]`) on the fixed code and confirm the exact same LiteSVM/sBPF exploit test now rejects cleanly!

---

## 2. ROI-Ordered Solana Verification Checklist (13 Steps)

Work top-to-bottom. **Steps 1–6** catch the vast majority of real-world Solana exploits and should be done for every program. **Steps 7–9** complete the safety story. **Steps 10–13** add user-level bounds, liveness, and binary-level assurance.

| Priority | Step | What to Prove (Over Real `dispatch` / Handlers) | Key `LeanSVM.Verify` Tool |
|---|---|---|---|
| **Core (Do Always)** | **1. Dispatch completeness & admin surface** | Every opcode enumerated; unknown/short input errors cleanly; every privileged op is key-gated or always fails when admin key is zero. | `dispatchTag_preserves_of_handlers`, `parseAndDispatch_preserves` |
| **Core** | **2. Authorization** | Every write to a user-owned record requires that owner's signature (or an explicitly permissionless spec condition like unhealthy liquidation / stale wind-down). | `requireSigner_spec`, `requireKeyEq_spec`, `mvcgen` |
| **Core** | **3. Account validation & binding** | Owner program, discriminator/magic, exact size (`==`), canonical PDA bump & seeds, `has_one` cross-links, token mint/owner/program pinning, writable non-aliasing — **prove what the compared keys actually are**, not merely that a check ran. | `ValidSerializedInput`, `serializeTx_valid_input`, `slots_disjoint`, `data_disjoint`, `PdaListDistinct`, `PdaTargetSeedUnique`, `IsOffCurvePda` |
| **Core** | **4. CPI safety** | Every CPI target program ID pinned; PDA signer seeds match intended authority (unsigned CPIs pass no seeds); source/dest/amount bound to validated accounts; untrusted callees cannot touch our accounts. | `sysInvokeSignedC_preserves_caller_frame`, `sysInvokeSignedC_preserves_foreign_account_data`, `defaultCpiHandler_*_ok` (incl. `TransferChecked`, `InitializeAccount3`) |
| **Core** | **5. Arithmetic & rounding** | Zero unchecked overflow/underflow/div-by-zero/truncating casts; **every rounding favors the protocol** (one lemma per `mulDiv64` / `mulDiv64Ceil` site). | `checked{Add,Sub,Mul}64_spec`, `mulDiv64_spec`, `mulDiv64Ceil_spec`, `mulDiv64_exists_ok_iff` |
| **Core** | **6. Per-handler conservation (prices free)** | For every opcode: `Δ(splBalance vaultTok) = Δ(internal accounting)` and stock equation (e.g., `C+I+R+S+F ≤ V`) holds with oracle prices unconstrained. | `WritesWithin`, `VaultLedgerTrace`, `vaultLedger_of_splTransferChecked_{credit,debit}`, `vault_delta_eq_signed_transfers` |
| **Safety** | **7. Account lifecycle** | Init-once (from dirty memory); close writes permanent nonzero tombstone + zeroes body + drains lamports (no same-tx revival); realloc preserves layout. | `CPI.zeroWords_exact`, `WritesWithin.zeroWords`, `defaultCpiHandler_splInitializeAccount3_ok`, `FieldSpan` |
| **Safety** | **8. Oracle authenticity (DeFi)** | Feed owner & feed ID pinned; staleness, confidence, and clamp (`maxMoveBps`) enforced; stale oracle blocks risky ops while permitting exits. | `requireKeyEq_spec`, `getClockSlot_spec`, `ReadsWithin` |
| **Safety** | **9. Trace-level invariants & authorization** | Solvency against real `ChainAcct.splAmount` AND non-signer authorization hold across arbitrary interleaved target txs (with unforgeable on-curve `signers`), slot ticks, oracle updates, and unsolicited SPL donations (`V ≤ splAmount`). | `Chain`, `serializeTx_valid_input`, `serializeTx_isSigner_iff`, `ChainStep`, `ChainTrace`, `chainTrace_preserves`, `externalTx_pda_vault_non_debit` |
| **User / Liveness** | **10. Non-signer loss bounds** | Without owner's signature, user claim drops ONLY via spec mechanisms (PnL, funding, unhealthy liquidation, pro-rata ADL); idle-user immunity & cross-market non-interference. | `serializeTx_isSigner_iff`, `ReadsWithin.cross_market_noninterference`, `forRange_invariant` |
| **User / Liveness** | **11. Signed-tx bounds & economic spec** | Signed trade loses at most declared limits over the whole handler; LP share mint/redeem favors vault; insurance fronting bounded. | `mvcgen`, `mulDiv64_ok_spec`, `mulDiv64Ceil_ok_spec` |
| **User / Liveness** | **12. Liveness & DoS** | Single-signer exit succeeds with bounded CUs/accounts in any honest-leader slot; no state reachable during censorship blocks later exit; exits never fault. | `*_succeeds` specs, `defaultCpiHandler_*_succeeds`, `validateCfgRefinement_fault_free_halted` |
| **Binary** | **13. Binary-level assurance** | Certify production pipeline via `lean-svm certify` (or prove over `Svm.step`); pin `.so` SHA-256 and reproducible build command. | `lean-svm certify`, `validateProgramRefinement`, `EquivAsymmetricSvm` |

### Adversarial Minority Leader Model (DeFi Protocols: `K = 4` Slots)

A minority block producer controls 4 consecutive slots per rotation and can reorder, bundle, sandwich oracle updates, **censor** cranks/exits/oracle pushes, and skip slots (but cannot forge signatures, break atomicity, or arbitrarily jump consensus slots):

- **Safety theorems (Steps 1–9)** require **no change** as long as `ChainStep.tick` allows arbitrary slot jumps (`c.slot ≤ c'.slot`) and `externalTx` allows skipped oracle updates and arbitrary external account mutations (both built into `LeanSVM.Verify.World`).
- **K-slot oracle blackout bound (`T7`):** Prove via `Nat` arithmetic over clamp/margin parameters (`maxMoveBps` compounded over `K + 1 = 5` slots, `mmBps + maxMoveBps ≤ imBps`, `liqFeeBps ≤ mmBps`) + Step 8 frame that no healthy portfolio goes bankrupt within a `K`-slot blackout (`shortfall = 0`).
- **Toxic / informed flow edge bound (`T8`):** For AMMs/matchers, bound taker edge per fill and per window by `maxInv · max(0, Δ_max(maxFeedAge + K) − confPad − baseSpread)` using worst-of-two reference prices (`max(markP, feedP) + confPad` / `min(markP, feedP) − confPad`).
- **Censorship-resilient liveness:** State liveness as *"succeeds in any slot with an honest leader; no state reachable during censorship causes the exit to expire or reset cooldowns."*

---

## 3. Using `LeanSVM.Verify` (Succinct Proof Patterns)

Import the entire verification toolkit with a single line:

```lean
import LeanSVM.Verify
open LeanSVM LeanSVM.Verify Std.Do
```

### 3.1 Replace `bind_ok_elim` Chains with `Std.Do` / `mvcgen`

Every `SolanaM` primitive (`loadU*`, `storeU*`, `checkedAdd64`, `checkedSub64`, `checkedMul64`, `Math.mulDiv64`, `Math.mulDiv64Ceil`, `pubkeyEq`, `pubkeyCopy`, `requireSigner`, `requireWritable`, `requireNonDup`, `requireKeyEq`, `requireKeyNe`, `addU64At`, `subU64At`, `stackAlloc`, `getClockSlot`, `AccountView.*`) has a registered `@[spec]` Hoare triple in `LeanSVM.Verify.Specs`:

```lean
set_option linter.deprecated.syntax false in
theorem withdraw_guard_spec (ownerAcc vaultAcc : AccountView) (expectedOwner delta : UInt64)
    (s0 : SvmState) :
    ⦃fun s => ⌜s = s0⌝⦄
      (do
        requireSigner ownerAcc
        requireWritable vaultAcc
        requireKeyEq (AccountView.keyPtr ownerAcc) expectedOwner
        subU64At vaultAcc 88 delta)
    ⦃post⟨fun r s => ⌜s0.readU8 (ownerAcc + ABI.accIsSignerOffset) ≠ 0 ∧
                      s0.readU8 (vaultAcc + ABI.accIsWritableOffset) ≠ 0 ∧
                      readPubkey s0 (AccountView.keyPtr ownerAcc) = readPubkey s0 expectedOwner ∧
                      r.toNat = (s0.readU64 (vaultAcc + 88)).toNat - delta.toNat ∧
                      s = s0.writeU64 (vaultAcc + 88) r⌝,
          fun _ s => ⌜s = s0⌝⟩⦄ := by
  mvcgen
  all_goals simp_all [ExceptConds.entails, SPred.entails]
```

*(Note: in Lean 4.36, `mvcgen` emits a syntax deprecation warning while `vcgen` is still experimental; place `set_option linter.deprecated.syntax false in` directly above theorems using `mvcgen` for 0 warnings.)*

### 3.2 Replace Per-Field Frame Lemmas with `WritesWithin` + `FieldSpan`

1. Prove `WritesWithin (inSpan (AccountView.dataPtr acc) size) myHandler` once using combinators (`WritesWithin.bind`, `WritesWithin.of_pureM_any`, `WritesWithin.storeU64`, `WritesWithin.addU64At`, etc.).
2. Preserve ANY untouched account/field in 1 line via `WritesWithin.readU64_disjoint_span` / `WritesWithin.readPubkey_disjoint_span`.
3. For intra-struct fields at constant offsets, declare a `List FieldSpan`, prove `StructLayout.pairwiseDisjoint myLayout = true := by decide`, and discharge read-over-write goals in 1 line via `readU64_writeU64_field_disj` (passing `by decide` for `FieldSpan.disjoint`).

### 3.3 Typed DSL Guide (declare layouts once; get offsets, readers, frames & proofs for free)

`import LeanSVM.Verify` pulls in every `Typed*` module and `SvmPeel` + `TxCommitFrame`. **It does NOT import `MathAuto` or `Hygiene`** — add `import LeanSVM.Verify.MathAuto` / `import LeanSVM.Verify.Hygiene` explicitly. All modules live at `LeanSVM/Verify/<Name>.lean`.

| Module (`LeanSVM.Verify.*`) | Use it for |
|---|---|
| `TypedStruct` | `svm_struct` — typed account layout + generated accessors & refinement theorems |
| `TypedAccounts` | `svm_accounts` — declarative account checks/unpack + `TxSlotBundle` lifters (`check*`, `unpack1..8`) |
| `TypedArray` / `TypedArrayExt` | Fixed-stride slot arrays: `TypedArraySlot`, `readElem`/`writeElem`, `forEachSlot`/`foldSlots`/`findFirstSlot`, `updateSlotField*`, `findFirstSlotEarly`, `zeroWordsRun` |
| `TypedCpi` / `TypedCpiExt` | CPI framing: `cpi_preserves_other_slots`, SPL `TransferChecked`/System frames, program-ID pinning, `getClockSlotWithErr`, `callExternalSigned1/2/3` |
| `TypedIx` | Instruction-data decoders `ixReadU8/U16/U32/U64/OptU64/Pubkey` + readback |
| `TypedTrail` | Trailing-account unpackers `parseStrict{1..7}Trail`, `walkAccountsLoop`, `findAccountInTrail` |
| `TypedMath` | `checkedAdd64Err`, `satSub64`, `require{Le,Lt,Ne,Pos}64`, `mulDivFloor64`/`mulDivCeil64`, `bpsFloor64`/`bpsCeil64`, `clampMove64`, `kUpdate64` |
| `TypedProgram` | `svm_codec`, `TypedStructArray`, `readIx*`, `svm_dispatch`, SPL-CPI + struct lifters |

**Define an account (`svm_struct`)** — field types `u8 u16 u32 u64 pubkey` (or `UInt8…`/`Pubkey`); omit `@ off` for sequential auto-layout, or give explicit offsets. Disjointness/fit are checked by `decide` at declaration time:

```lean
svm_struct Vault where
  | magic  : u32    @ 0
  | amount : u64    @ 8
  | owner  : pubkey @ 16
```

Generates (for each field `f`): `Vault.size`, `Vault.fOff` (e.g. `Vault.amountOff`), `Vault.fieldSpans`, `Vault.fieldSpans_disjoint`, `Vault.fieldSpans_fit`, pure record `Vault`, `Vault.read s base`, `Vault.readBytes ba`, `Vault.toTypedArraySlot`, `Vault.write`/`write_writesWithin`; `SolanaM` accessors `get_f`/`set_f` (+ `add_f`/`sub_f` for `u64`; `ptr_f`/`copy_f`/`eq_f`/`require_f`/`require_ne_f` for `pubkey`); theorems `get_f_ok_iff`, `read_after_set_f`, `read_after_add_f`, `read_after_sub_f`, `read_after_copy_f`, `set_f_writesWithin`, `require_f_ok_iff`, `read_eq_of_mem_agree`, `read_eq_of_memStackOr`, `read_eq_of_structMemWrites`, `readBytes_eq_read_pre`, `readBytes_commitTx`. Frame lemmas take `hv : SpanValid base Vault.size` (get it from a `TxSlotBundle`/`ValidSerializedInput`). *(There is no `*_offsets_rfl` theorem: offsets are `abbrev`s, so `rfl`/`decide` unfold them.)*

Each generated getter, including `pubkey` getters, has a `LeanSVM.Verify.SvmPeel.PureOp (Vault.get_f base)` instance derived from its `get_f_ok_iff` theorem. Both `svm_peel` and `svm_peel_all` can peel these getters as written.

```lean
theorem deposit_spec (p d r : UInt64) (s s' : SvmState) (hv : SpanValid p Vault.size)
    (h : Vault.add_amount p d Err.arithmeticOverflow s = .ok r s') :
    Vault.read s' p = { Vault.read s p with amount := (Vault.read s p).amount + d } :=
  (Vault.read_after_add_amount p d r s s' hv h).1
```

**Declare instruction accounts (`svm_accounts`)** — there is no `TxAccounts` type; the DSL is `svm_accounts` + `TxSlotBundle`. Slot attributes (comma-separated): `signer`, `writable`, `executable`, `owned <size>`, `magic <u32>`, `uninit`, `dup_of <slot>`, each optionally followed by `err <code>`; 1..8 slots; `dupErr` default is `Err.invalidAccountData`:

```lean
svm_accounts DepositAccs (dupErr := ERR_ALIASED) where
  | payer : signer
  | vault : writable, owned Vault.size, magic VAULT_MAGIC err ERR_BAD_MAGIC
```

Generates `DepositAccs.unpack : Ptr → SolanaM (a0 × … × ixS × pid)` (use in the handler) and `DepositAccs.Bundle` + `DepositAccs.unpack_sound hB h` (from `AgaveTxBounds` and a successful `unpack` on `serializeTx …`, get `∃ u : Bundle …` with `u.vault_owner`/`u.vault_magic`/`u.payer_signer`/`u.matcherPrg_executable`-style facts and `a0 = u.tx.slotPtr 0`). Manual alternatives: `unpack1..8`, `mkStrictBundle`, `TxSlotBundle.lift_checkSigner/lift_checkWritable/lift_checkOwned/lift_checkMagic/lift_checkOwnedMagic/lift_disj_data`.

**Arrays / CPI / ix / trail / math / program** — copy-paste entry points (full list in the cheatsheet):

```lean
-- Arrays: one slot write leaves every other slot & outside bytes untouched
#check @readElem_writeElem_ne ; #check @arrayView_writeElem ; #check @updateSlotFieldU64
-- CPI: only callee-writable slots may change; all others preserved byte-for-byte
#check @cpi_preserves_other_slots ; #check @splTransferCheckedSigned_bundle_preserves_struct
#check @checkTokenProgWithErr ; #check @callExternalSigned1
-- Ix decode / trailing accounts / math
#check @ixReadU64 ; #check @parseStrict3Trail ; #check @walkAccountsLoop_spec ; #check @mulDivCeil64
-- Program glue: uniform codec + opcode dispatch
example : TypedStructCodec Vault := svm_codec Vault
-- def handler … := svm_dispatch op with | 0 => init … | 1 => deposit …
```

**Certify the real binary:** `lake exe lean-svm certify MyProtocol MyProtocol.entrypoint`, then `lake exe lean-svm build MyProtocol MyProtocol.entrypoint -o target/p.so --certify` (emits the certified pre-peephole ELF with structural + `.text` verification).

### 3.4 Proof Automation Toolkit

**A. Handler → account-database lift (`LeanSVM.Verify.TxCommitFrame`, `import LeanSVM.Verify`).** Turn a memory-level handler spec into exact post-`commitTx` readbacks:

- `TxSlotBundle c metas signers ix progId n` (in `LeanSVM.Verify`): the serialized slots as a verified bundle. Build with `AgaveConstructiveStep.ofBounds hBounds hKeysNodup` / `ofChainDataBounded`, `mkStrictBundle`, or `DepositAccs.unpack_sound`.
- `TxCommitFrame.SlotReadback b sPost i` / `readback_of_header`: committed slot `i` has `data = readByteArray sPost (b.dataPtr i) size`, original owner/executable; `.readStruct` / `.readStructAt` / `.readArray` give typed reads of the committed account.
- `handler_lift_cpiFree (hPre : sPre.mem = b.sPre.mem) (spec : ∀ s, handler sPre = .ok () s → MemStackOr sPre s (dirtyData b dirty)) hRun hw hAbsent : DataFrame b dirty sPost` — CPI-free handlers (prove `spec` with `WritesWithin`/`mvcgen`; `hw : ∀ j ∈ dirty, WritableSlot b j`, `hAbsent : CoversAbsentWritable b dirty`).
- `handler_lift_splTransfer (slots : TransferSlots b) (hPol : CpiPolicyAgave progId hCpi) … : TransferFrame … ∧ b.key slots.authority ∈ signers` — handlers containing one `CPI.tokenTransferChecked` (`spec` supplies `mid`/`after` states + prefix/tail `MemStackOr`); yields exact `source_amount = amount_before - amount`, `destination_amount`, `debit_le`, `credit_fits`. `splTransfer_of_memStackOr` is the same lift between two explicit phases; `splTransferSigned_of_memStackOr` is the PDA-signed variant; `handler_lift_cpiFree_withCpi` for a non-default CPI handler.
- `AgaveConstructiveStep.target_of_ok` / `target_of_ok_with_frame`: successful entrypoint run `prog ACC_MEM_LO b.sPre = .ok () sPost` ⟹ `ProgramAgaveStep` (feeds `ProgramAgaveTrace`/`ChainTrace`) + dirty-slot frame.

**B. Forward symbolic execution (`LeanSVM.Verify.SvmPeel`).** Replaces hand-written `bind_ok_elim` towers:

```lean
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SvmPeel

example (acc : AccountView) (s s' : SvmState) (h : myHandler acc s = .ok () s') : … := by
  unfold myHandler at h
  svm_peel_all h     -- peels every linear step; guards appear as `hg`/`hc` facts, stores as `writeU*`
  svm_peel h         -- then split a general one-armed `if` (two goals: hc : c / hc : ¬ c)
```

- `PureOp m` (typeclass): purity of any `do`-prefix (`pure`, `bind`, `require`, `ite`, `dite`, all `load*`/`rawLoad*`, `AccountView.*`, `checked*64`, `requireSigner/Writable/NonDup`, `pubkeyEq`) is **synthesized by instance search** — no manual `PureM.bind …` terms.
- The generic pure step leaves a successful getter equation in the context. Use `Vault.get_owner_ok_iff` to rewrite its result to `(Vault.read s base).owner`.
- Peel lemmas: `bind_pureM_ok`, `bind_require_ok`, `bind_{load,rawLoad,store,rawStore}U{8,16,32,64}_ok`, `bind_checked{Add,Sub}64_ok`, `bind_ite_{require,pureM,unit}_ok`; **join-point** (`do`-notation `if c then a; rest else rest`) forms `ite_jp_require_ok`, `ite_jp_pureM_ok`, `ite_jp_unit_ok`.
- `svm_peel_step h` (one linear step, never branches), `svm_peel h` (one step, splits general `if`), `svm_peel_all h` (all linear steps; stops at a branch or an operation without a peel rule or `PureOp` instance).
- **Long handlers:** `svm_peel_all` tries ~30 alternatives per step. On very long handlers (50+ steps) do **head-dispatched peeling** instead — peel in chunks (`svm_peel_all` on a sub-`do` helper you factor out and `unfold` separately), or rewrite explicitly with the specific `bind_*_ok` lemma for the head step — so each `theorem` stays under the **default** 200k heartbeats. Never raise `maxHeartbeats`.

**C. UInt64 / DeFi arithmetic (`LeanSVM.Verify.MathAuto`; explicit `import LeanSVM.Verify.MathAuto`).**

- `u64_arith` tactic: rewrites every `UInt64` `< ≤ = + - * /`/literal in goal+hyps to `Nat` (exact `% 2^64` semantics), adds `x.toNat < 2^64` per atom, closes with `omega`. For wrapping products with big literals, discharge with `toNat_mul_eq` first.
- Bridges: `toNat_add_eq`/`toNat_sub_eq`/`toNat_mul_eq` (side-condition = no wrap), `toNat_div_eq`, `le_iff_toNat`, `lt_iff_toNat`, `eq_iff_toNat`.
- Checked-op `.ok` lifts (hypothesis `h : op … s = .ok r s'`): `checkedAdd64_lift`, `checkedSub64_lift`, `checkedMul64_lift` (exact `r.toNat` + no-wrap + `s' = s`); `mulDiv64_lift` (floor sandwich `q*d ≤ a*b < (q+1)*d`, needs `8 ≤ s.stackSp.toNat`), `mulDiv64_lift_fast`, `mulDiv64Ceil_lift` (ceil sandwich `a*b ≤ q*d < a*b + d`).
- Saturating ceil: `mulDiv64CeilSat`, `mulDiv64CeilSat_toNat`, `mulDiv64CeilSat_exact_iff` (`a*b ≤ (2^64-1)*d ↔ result = ⌈a*b/d⌉`).
- `Nat` algebra (`MathSpecs.ceilDiv` is the ceiling primitive): `ceilDiv_eq`, `le_ceilDiv_mul`, `ceilDiv_mul_lt`, `floorDiv_le_ceilDiv`, `ceilDiv_le_floorDiv_add_one`, `ceilDiv_mono`, `ceilDiv_le_iff`, `ceilDiv_mul_self`; pro-rata `prorata_floor_trunc`/`prorata_floor_ge`/`prorata_floor_value`; ratio preservation `ratio_preserved_add` (floor-minted shares) / `ratio_preserved_sub` (ceil-burned); ADL/rounding bleed `bleed_le_one`, `bleed_zero_of_dvd`, `bleed_eq_one_of_mod_pos`, `bleed_eq_zero_iff`, `bleed_units_le`, `bleed_mulDiv_le_one`.

**C2. Commit-coverage lifts & span/frame tactics (`LeanSVM.Verify.FrameAuto`; explicit `import LeanSVM.Verify.FrameAuto`).** Standalone import: it is **not** pulled in by `import LeanSVM.Verify` (it imports `TxCommitFrame` + `Hygiene` itself). Namespace `LeanSVM.Verify.FrameAuto`; `MemStackOr.{trans_union,weaken_or,readU8_disjoint,readU64_disjoint,readPubkey_disjoint,readStruct_disjoint}` are re-exported into `LeanSVM.Verify.MemStackOr`.

- `CommitCoverage b dirty : Prop` (`b : TxSlotBundle …`, `dirty : List (Fin n)`): dirty keys cover every absent-writable slot `commitTx` will materialize (works with prefix bundles). `CommitCoverage.covers : CommitCoverage b dirty → CoversAbsentWritable b dirty`; helpers `CommitCoverage.{fullBundle,materialized,materialized_facts,full_nonDup}`.
- `CleanAccounts b dirty sPost`: `∀ key ∉ dirtyKeys b dirty, (commitTx c metas signers sPost).accts key = c.accts key`.
- `lift_data_commit (hPre : sPre.mem = b.sPre.mem) (hFrame : MemStackOr sPre sPost (dirtyData b dirty)) (hw : ∀ i ∈ dirty, WritableSlot b i) (hCover : CommitCoverage b dirty) : CleanAccounts b dirty sPost ∧ ∀ i ∈ dirty, SlotReadback b sPost i` — data-only handler frame, independent of return value.
- `lift_spl_commit (slots : TransferSlots b) hPol hPre spec hRun hw hCover hCleanSrc hCleanDst : TransferFrame b dirty sPost slots amount ∧ b.key slots.authority ∈ signers` — one classic `CPI.tokenTransferChecked`; `hCover : CommitCoverage b (slots.source :: slots.destination :: dirty)`, and source/destination must be `∉ dirty`.

**C3. Forward symbolic execution & totality (`LeanSVM.Verify.ExecAuto`; explicit `import LeanSVM.Verify.ExecAuto`).** Standalone import (forward dual of `SvmPeel`, namespace `LeanSVM.Verify.ExecAuto`). Proves **totality + postcondition** (`ExecOk m s P := ∃ r s', m s = .ok r s' ∧ P r s'`) and **framed totality** (`ExecFramed m s W P`, threading `MemStackOr s s' W` and `s'.stackSp = s.stackSp`) without hand-rolled `bind_totP` / `Ctx` boilerplate:
- Combinators: `ExecOk.{pure,bind,of_eq,bind_of_eq,congr,mono,ite_true,ite_false,ite,dite,require,of_pureOp,forRange}` and `ExecFramed.{toExecOk,of_eq,of_writesWithin,pure,mono,bind,weaken,bind_union,of_pureOp,require,ite,stackRoom}`.
- Primitives: `exec_{rawLoad,load,rawStore,store}U{8,16,32,64}`, `exec_{load,store}Pubkey`, `exec_pubkeyCopy`, `exec_zeroWords`, `exec_checked{Add,Sub,Mul}64`, `exec_{add,sub}U64At`, `exec_mulDiv64`, `exec_mulDiv64Ceil`, `exec_{forRange,forU64}{,_budgeted}`, `exec_{readStruct,writeField}`.
- Tactics: `svm_step` (advance one `do` action on an `ExecOk` / `∃ r s', m s = .ok r s' ∧ …` goal, discharging trivial side conditions) and `svm_exec` (iterate `svm_step` through an entire straight-line `do`-block). Works automatically with every `PureOp` instance, including all `svm_struct` getters.

**C4. Multi-struct context framing & extended peeling (`LeanSVM.Verify.PeelFrameAuto`; explicit `import LeanSVM.Verify.PeelFrameAuto`).** Standalone import (namespace `LeanSVM.Verify.PeelFrameAuto`, imports `FrameAuto`, `SvmPeel`, `Hygiene`):
- Universal `SvmPeel.PureOp` instances for `parse0..9`, `parseIxOnly`, `parseStrict1..8`, `unpack1..8`, `checkSigner`/`Writable`/`Executable`/`Owned`/`Magic`/`OwnedMagic`/`Uninit`/`UninitErr`, `checkSystemProg`/`TokenProg`/`TokenOr2022Prog`, `pubkeyIsZero`, `requireKeyEq`/`Ne`, `loadPubkeyAt`, `readDataU*`, `readIxTag`/`U8`/`U64` + O(1) head-dispatched tactics `svm_peel_step_ext` / `svm_peel_ext_all`.
- Multi-struct disjoint frames (`StructFrame2`/`3`/`4`, `StructFrame*.of_bundle`) & stateful contexts (`FrameCtx2`/`3`/`4` with `.refl`, `.trans`, `.stackOnly`, `.upd1..4`, `.upd*_field`, `.preserves_outside`).
- Composable `StackStep` / `StackRoom` (re-exported to `LeanSVM.Verify.MathSpecs`) + `pubkeyCopy_{memStackOr,stackSp,stackStep,preserves_outside}` and `zeroWords_{memStackOr,memStackOr_span,stackSp,stackStep,preserves_outside}`.

**C5. Constructive Solana transaction & trace builder (`LeanSVM.Verify.TxBuilderAuto`; explicit `import LeanSVM.Verify.TxBuilderAuto`).** Standalone import (namespace `LeanSVM.Verify.TxBuilderAuto`, imports `ExecAuto`, `FrameAuto`, `Hygiene`):
- Metadata & bounds builders: `mkMetas`, `mkMetas_nodup`, `agaveTxBounds_of_slot_sizes`, `mkBundle`.
- One-call `serializeTx` readbacks on `TxSlotBundle`: `parseIxOnly_ok`, `parse1_ok`..`parse8_ok`, `nextCursor_chain_ok`, `slotHeader`, `readStruct`, `readIxByte`, `readIxWord`, `serializeTx_stackRoom`, `stackRoom`.
- `ExecOk` / `ExecFramed` → `ProgramAgaveStep` & `ProgramAgaveTrace` lifts: `agaveStep_of_execOk`, `agaveStep_of_execFramed`, `agaveTrace_snoc`, `agaveTrace_snoc_execFramed`, `agaveTrace_cons_execFramed`.
- Constructive ix & account builders: `mkIx1`, `mkIxU8`, `mkIxU8U64`, `mkIxU8U64U64` (`@[simp]` readbacks), `mkChainAcct`, `putChainAcct`, `setStructBytes`, `mkStructChainAcct`.

**C6. Account-DB multi-slot commit & CPI stack-buffer framing (`LeanSVM.Verify.WireAuto`; explicit `import LeanSVM.Verify.WireAuto`).** Standalone import (namespace `LeanSVM.Verify.WireAuto`, imports `FrameAuto`, `TypedCpi`, `SplTokenSpecs`, `Hygiene`):
- Multi-slot commit & coverage: `commit_dirty_and_clean`, `MultiSlotPost`, `DirtySlotSet.commit`, `lift_data_open` (`CleanView` without coverage proof), `commitCoverage_of_{readonly_or_mem,writable_present,present,slots}`, `CommitCoverage.mono`.
- Dirty-frame chaining: `MemStackOr.{to_dirty,chain_dirty,chain_dirty_mem,stack_then,then_stack}`, `dirtyData_subset_of_mem`.
- `CpiBufAuto` & read framing: `inAccMem`, `inAccMem_{sub,hdr_*,data,data_field,slot}`, `stackOnly_preserves_*`, `Avoids.{none,span,or,spans₂,spans₃,spans₄,clean_slot}`, `readU{8,16,32,64}_outside_writes`, `readPubkey_outside_writes`.
- Tactics: `svm_dirty_sub` (dirty-list widening/inclusion), `svm_acc_read` (read equality / `AccMemUnchanged` / `HdrEq` across up to 8 frame hops), `svm_wire_commit` (`MultiSlotPost`/`DataFrame`/`CleanAccounts`/`CleanView` lift with automatic side-condition discharge).
- Geometry: `slotSize`, `WithinSlot b i p w`, `slots_disjoint`, `slot_{base_span,subspan,data_subspan,data_span,spanValid}`, `account_stack_disjoint`, `fields_disjoint`, `base_field_disjoint`, `not_dirtyData_of_clean_slot`, `*_noWrap` pointer lemmas; field frames `{storeU64,storeU8,storePubkey}_preserves_other_field`, `addU64At_frame`, `subU64At_frame`.
- **`svm_disj`** closes `spansDisjoint …`, `¬ inSpan …` and `¬ dirtyData b dirty x` goals from local hyps (`b.nonDup i = true`, `i ≠ j`, `SpanValid`, bounds on `off.toNat`, `i ∉ dirty`). **Use `Fin n` slot indices (`i j : Fin n`) with their local `nonDup`/`≠` proofs** — it then works cleanly; a bare `Nat` slot literal may need an explicit `Fin` index (`⟨k, hk⟩`) so `b.nonDup`/`i ≠ j` hyps match.
- **`svm_frame`** closes `AccMemUnchanged`, `MemStackOr` (union/trans/weaken), and read-equality goals (`readU8`/`readU64`/`readPubkey`/`TypedStructCodec.read`/`svm_struct` `X.read`) from local `MemStackOr` frames and successful single-field writes (`storeU64`/`storeU8`/`storePubkeyAt`/`addU64At`/`subU64At`); calls `svm_disj` internally.

```lean
import LeanSVM.Verify.FrameAuto
open LeanSVM LeanSVM.Verify LeanSVM.Verify.FrameAuto
example {c metas signers ix progId n} {b : TxSlotBundle c metas signers ix progId n} (i j : Fin n)
    (hi : b.nonDup i = true) (hj : b.nonDup j = true) (hne : i ≠ j) :
    spansDisjoint (b.slotPtr i.val) 8 (b.slotPtr j.val) 8 := by svm_disj
```

**C7. Whole-handler stack-boundary framing, step bundling & fast peel (`LeanSVM.Verify.HandlerAuto`; `import LeanSVM.Verify` or `import LeanSVM.Verify.HandlerAuto`).** Namespace `LeanSVM.Verify.HandlerAuto` (imports `PeelFrameAuto`, `TypedStruct`, `MonadPres`, `Cpi`, `Hygiene`):
- `MemBelowSpOr s s' W` (`MemBelowBoundOr s.stackSp.toNat`): bytes at/above the live `stackSp` outside `W` are unchanged. Step lemmas `{rawStore,store}U{8,16,32,64}_belowSp`, `addU64AtErr_belowSp`, `subU64AtErr_belowSp` (over `subU64At … err`), `pubkeyCopy_belowSp`, `zeroWords_belowSp`, `stackAlloc_belowSp`, `mulDiv64_belowSp`, `cpi_belowSp`, `sysInvokeSignedC_belowSp`, each returning `MemBelowSpOr ∧ s'.stackSp = s.stackSp ∧ s'.slot = s.slot` (the allocators return `s'.stackSp.toNat ≤ s.stackSp.toNat` under a room hypothesis). Every one has a general `_belowBound` form. **Writes into a buffer carved by `stackAlloc` lie below the ORIGINAL `s0.stackSp`, not the intermediate one — prove them with `_belowBound (bound := s0.stackSp.toNat)` and chain with `StepFrame.trans_anchor`.**
- `StepFrame W s s'` (`mem`, `spLe`, `slotEq`) with `.refl/.trans/.weaken/.trans_anchor/.of_step/.of_pureM/.of_store*/.of_pubkeyCopy/.of_zeroWords/.of_stackAlloc/.of_if/.read_disjoint/.room_mono`; `StackOnlyStep s s'` (`W = ∅`) with `.to_stepFrame/.trans/.preserves_acc`.
- `svm_peel_fast h` / `svm_peel_fast_step h`: head-constant-dispatched peel (one hash lookup per step, no `first | …` search and no typeclass fallback, so 35+ step handlers stay within default heartbeats). Keeps every guard (`require` condition, `checkExecutable` payload, …) as `hg` and every parser result equation as `hp`; unsupported head ⇒ `svm_peel_fast_step` fails, `svm_peel_fast` stops. Prefer it over `svm_peel_ext_all` for long chains; both now keep `checkExecutable`'s guard.
- `if_op_dispatch` / `opDispatch_ok`: multi-opcode `if op == k then h_k else …` splitting.
- Hygiene v3: `auditNamespace` also rejects `omega`-closable tautologies (`∃ x, x % 2 < 2`) and unused proof binders over closed tautologies (`∃ _h : 0 = 0, True`); genuine `∃ _h : P, Q` preconditions stay allowed.

**C8. Multi-struct layout synthesis, `Lean.Meta` field readback & pure math (`LeanSVM.Verify.StructFrameAuto`; explicit `import LeanSVM.Verify.StructFrameAuto`).** Standalone import (namespace `LeanSVM.Verify.StructFrameAuto`, imports `TypedStruct`, `HandlerAuto`, `WireAuto`, `MathAuto`, `Hygiene`):
- `svm_layout_ctx Ctx (a : StructA) (b : StructB) (c : Ptr, size := 16)` (2–6 spans): auto-generates `structure Ctx`, `valid_<name>`, `above_<name>`, `inAccMem_<name>`, pairwise `disj_<a>_<b>` + symmetric `disj_<b>_<a>`, `disj_inSpan_<a>_<b>`, and `preserves_<target>_of_write_<writer>` / `_belowSp` (`AccMemUnchanged` from `MemStackOr` / `MemBelowSpOr`).
- `svm_raw_read` & `svm_field_eq` (`Lean.Meta` tactics): walk backward through raw `writeU*`/`storeU*`/`storePubkeyAt`, `svm_struct` `set_<f>`, `MemStackOr`, `MemBelowSpOr`, `MemBelowBoundOr`, `StepFrame`, `memEqOutside`, and `AccMemUnchanged` to close read-after-write, disjoint-offset, cross-struct, and full `S.read s' p = { S.read s p with f := v }` goals in one line.
- `PureMathAuto`: kernel-proved floor/ceil/conservation/bps lemmas (`mul_div_add_mul_div_le`, `sub_floor_mul_ge`, `ceil_mul_div_ge`, `sum_conserved_of_transfer`, `bps_scale_le`, `bps_complement_sum`, `sat_sub_add_cancel_of_le`, `u64_add_sub_cancel`, `div_le_of_mul_le`, `le_div_of_mul_le`) + `svm_nat_div` / `u64_div_bounds` tactics.

**C9. Forward symbolic transaction evaluator & `AgaveStep` compiler (`LeanSVM.Verify.TxForward`; explicit `import LeanSVM.Verify.TxForward`).** Standalone import (namespace `LeanSVM.Verify.TxForward`, imports `TxBuilderAuto`, `WireAuto`, `PeelFrameAuto`, `ExecAuto`, `Hygiene`):
- `TxExecState W m s r t` / `TxExecution W m s P`: rich forward execution certificates threading `MemStackOr`, `spGe`/`StackRoom`, `slotEq`, `clockUnixTs`, and `clockEpoch` across all `fwd_*` primitive combinators (`fwd_parse*`, `fwd_unpack*`, `fwd_load/store*`, `fwd_check*`, `fwd_checked*64`, `fwd_mulDiv64`, `fwd_pubkeyCopy`, `fwd_zeroWords`, `fwd_stackAlloc`, `fwd_getClock*`, `fwd_dispatch_eq`).
- `svm_fwd_step` / `svm_fwd` (`using [h1, h2]`): O(1) hash-table `Lean.Meta` forward symbolic evaluator stepping `SolanaM` goals (`m s = .ok r s'`, `∃ t, …`, `ExecOk`, `ExecFramed`, `TxExecState`, `TxExecution`).
- `svm_tx_step b [dirty […]] [using […]]`: end-to-end `ProgramAgaveStep` compiler tactic going through the real `ProgramAgaveStep.targetTx` (`AgaveTxBounds` + `CommitCoverage` + `MultiSlotPost` + `CleanAccounts`).
- `fwd_to_agaveStep` / `fwd_to_agaveTrace_{snoc,cons}` + `commitSlot_read{U8,U16,U32,U64,Pubkey,Struct,StructAt}` / `commitSlot_{dataSize,meta}`: direct committed-slot ByteArray readbacks without manual `sliceBytes`/`Array.ofFn` unfolding.

**C10. `Lean.Meta` symbolic execution & BFS auto-framing engine (`LeanSVM.Verify.SymExec`; explicit `import LeanSVM.Verify.SymExec`).** Standalone import (namespace `LeanSVM.Verify.SymExec`, imports `PeelFrameAuto`, `WireAuto`, `MathAuto`, `TypedStruct`, `Hygiene`):
- `WSpan a n x` (exact mod-`2^64` write footprint requiring no no-wrap side condition on stores; `WSpan.iff_inSpan` converts back), `MemBelowBoundOr`, `MemBelowSpOr`, `SymFrame W s s'` (`mem`, `spLe`, `slotEq`) with `.refl`/`.trans`/`.weaken`/`.to_memStackOr` + `of_*` primitive frames + `*_preserved` read lemmas + 90 guard-preserving `step_*` eliminators.
- `svm_symexec h [n] [using [rule | def]] [with hF hS]` / `svm_symexec_step h` (`+split` for undecided branches): O(1) hash-table `TacticM` engine stepping `SolanaM` hypotheses forward, preserving every guard, naming intermediate states `s₁, s₂, …`, and accumulating `hframe : SymFrame …` + `hstack : StackStep …` at ~1/4 default heartbeats on 25-step handlers.
- `svm_frame_close`: BFS transitive frame-chainer over local `SymFrame`, `MemStackOr`, `MemBelowSpOr`/`BoundOr`, `memEqOutside`, `AccMemUnchanged`, `HdrEq`, and exact state equations — closes N-step read preservation, read-after-write, `svm_struct`/codec reads, `accKey`/`accOwner`, and frame inclusion in one line.

**C11. Constructive Solana execution and Agave traces.** Use `svm_fwd_run` to construct a successful
handler run from input facts and `svm_constructive_tx` for the committed transaction or trace.
Register program-specific success theorems with `@[svm_fwd_rule]`. The classic SPL Token
`TransferChecked` rules supply exact balances and an account-memory frame for either signer mode.
See [§28. ConstructiveAuto](references/constructive-auto.md) for checked examples.

**C12. Bounded `UInt64` loops.** `LeanSVM.Verify.LoopAuto` gives downward-measure induction, frame, read-only
check/fold, stride-mutation and forward-execution principles for `go (i n : UInt64)` loops, with the
`svm_loop_eqs`, `svm_loop_frame`, `svm_loop_check`, `svm_loop_inv` and `svm_loop_fwd` tactics.
See [§30. LoopAuto](references/loop-auto.md) for checked examples.

**C13. Transaction environments and handler wiring.** Bundle exact serialized preconditions
with `TxEnv` and add commit geometry with `AgaveTxEnv`. Use `svm_peel_prefix run with valid`
for fast kernel proof construction over account parsers, cursors, and guards. A
`ValidSerializedInput` proof or a prefix `TxSlotBundle` supports duplicate suffix metas.
Use `svm_peel_accounts` for named cursor equalities, `svm_peel_cpi` for decoded calls and
writeback frames, and `svm_wire_handler` for a successful entrypoint and its Agave commit.
See [§29. TxEnv and DispatchAuto](references/dispatch-auto.md) for checked examples.

**C14. Whole-struct `svm_struct` lemmas.** Every `svm_struct S` also generates `S.read_congr`,
`S.read_of_disjoint_write`, `S.set_f_read`, `S.set_f_writesWithin_field`, `S.zero`, and, when
`S.size % 8 = 0`, `S.zeroWords_read`. `svm_struct_update`, `svm_pres_close`, `svm_field_eq`, and
`svm_frame_close` chain `S.read_after_set_f`, `S.read_eq_of_mem_agree`, and `S.zeroWords_read` instead
of unfolding every field of `S.read`, so a 35-field record closes in under 1,500 heartbeats.
`StructFrameAuto` now imports `StructUpdateAuto`.
See [§27. StructUpdateAuto](references/struct-update-auto.md) for checked examples.

**C15. SPL transfers and Token-2022 guards.** `LeanSVM.Verify.SplTransferAuto` gives one post-state
spec for every classic SPL `TransferChecked` path (distinct, self, delegated, native wSOL; signed and
unsigned; `open` it to activate the scoped `svm_symexec` rules) and exact TLV extension-rejection
guards for Token-2022 accounts and mints. See [§32. SplTransferAuto](references/spl-transfer-auto.md)
for checked examples.

**C16. Multi-account step frames.** `LeanSVM.Verify.AccountFrameAuto` replaces per-program frame
records, walls and step bundles. It provides `StepFrame W k s s'` (memory outside `W` above `stackSp`,
stack spend `k`, slot), `AccRegion`, `WallOf` and `DisjointSpans`, and bridges to `commitTx`. Use
`svm_step_compose` to chain steps, including `svm_symexec` accumulators, and `svm_wall_sub`,
`svm_disjoint_spans` and `svm_within` for footprint and disjointness goals.
See [§31. AccountFrameAuto](references/account-frame-auto.md) for checked examples.

**C17. Chain transaction commits.** Use `LeanSVM.Verify.TxCommitAuto` to unpack a successful
`executeChainTxn`, then lift a data-only frame to typed record, byte, SPL and account database
observations with `svm_commit_wire`. See [§33. TxCommitAuto](references/tx-commit-auto.md) for checked examples.

**C18. Concrete witness serialization & step extractors (`LeanSVM.Verify.WitnessAuto`; standalone import).**
Provides `BufPiece`/`baOfPieces`, linear-scan `O(accounts + pieces)` `fastSerializeMem`/`fastSerializeTxWithCpi` (avoiding deep `writeBytes` closure chains) with kernel equality to `serializeTx`/`serializeTxWithCpi`, `mkChain` (with `keysConsistent` proved once), `find?_key_{hit,miss}`, and `stepOk`/`stepErrCode`/`stepOkU64`/`stepOkPred` + `of_*` extractors.

**C19. Linked-CPI swap combinators & serialized-skeleton framing (`LeanSVM.Verify.LinkedCpiAuto`; standalone import).**
Provides `serializeTxWithLinkedCpi`/`swapCpi` and `SwapCpiFree` combinators for CPI-free `SolanaM` primitives, plus `WallFrame` helpers (`data_slot_disjoint_hdr`, `data_slot_outside_pt`, `nextCursor_of_hdr_agree`, `readPubkey_progId_of_outside_slots`, `wallFrame_preserves_serialized_skeleton`) preserving headers, cursors, `numAccs`, `ixLen`, and `progId`.

**C20. Loss-budgeted share-pool NAV-ratio & payout bounds (`LeanSVM.Verify.SharePoolAuto`; standalone import).**
Provides `LossBudget` (`.zero`/`.add`/`.addStep`/`.scale`/`.le`), `LossBoundedRatio` (reflexivity, transitivity, non-dilutive invariance, same-share loss accumulation), exact queued-withdrawal lower bounds (`proratedClaimPayout_loss_bound`, `request_cap_loss_bound`), and `MathAuto`-compatible floor-mint/ceil-burn non-dilution lemmas.

**C21. Exact compiled multi-tx trace & snapshot continuity (`LeanSVM.Verify.ExactTrace`; standalone import).**
Provides `CompiledTxStep`, `CompiledTickStep`, and `CompiledTxSeq` (`.single`/`.append`/`.snoc`/`.length`/`.toProgramAgaveTrace*`) parameterized by any `(progId, prog, hCpi)`, plus `SnapLogContinuous`/`SnapLogBounded` and `snapLogContinuous_of_compiledTxSeq`.

**C22. Linked-CPI writeback & Agave commit-check automation (`LeanSVM.Verify.CpiCommitAuto`; standalone import).**
Provides `InfoSlotShape`/`CpiSlotsGeom`, `commitCpiCalleeWritable` readbacks (`commitCpiCalleeWritable_{slot_readback,slot_data_u64,ro_slot,outside_views}`), `cpiLamportsSumDedup_eq_of_{pointwise,transfer}`, `cpiTotalDataIncrease_{eq_zero_of_pointwise,toNat_le}`, and runtime-bound post-CPI commit checks (`agave_commit_checks_ok`, `agave_commit_checks_ok_general` bound to `s.txDataAllocated` and `MAX_TX_DATA_ALLOC`).

**C23. Generic `TxSlotBundle` slot frames & `ExecFrame` combinators (`LeanSVM.Verify.SlotFrameAuto`; standalone import).**
Provides arbitrary-arity `StateSlot` (`.readPre`/`.keep`/`.keep_many`), `StandardSplTransfer` (non-dup & key distinctness), `ExecFrame` (`.refl`/`.mono`/`.trans`/`.toMemStackOr`/`.w*`/`.rd*`/`.readStruct`), constructive `getClockSlot_succeeds`, and `inAccMem`/`Avoids` sub-span algebra.

**C24. Owner-scoped non-interference & `OwnerScopedAgaveHistory` (`LeanSVM.Verify.OwnerNiAuto`; standalone import).**
Provides `DataOwnerEq`, `LamportCreditOnly` (preserving data, owner, executable, and key), `AcctDelta`/`AcctDeltaTrace`, `AcctAt` discrimination, read-only chain framing (`executeChainTxn*_readOnly_eq`, `externalTx_lamportCreditOnly`), `Type`-valued `OwnerScopedAgaveStep`/`OwnerScopedAgaveHistory` lifters, and `FieldSpan`/`TxSlotBundle` multi-field preservation combinators.

**C25. Delayed-withdrawal queues, sequential drain traces & multi-leg `UInt64` algebra (`LeanSVM.Verify.QueueDrainAuto`; standalone import).**
Provides `QueueMaturity`, `QueueState` (`Covers`, `OtherQueueStep`/`OtherQueueTrace` non-interference, `cancel_requeue_conserves`, `partial_withdraw_pending_split`, `prorated_cap_*`, `queued_vs_liquid_solvency`), `DrainTrace` (`.preserves_inv`, `.measure_exact`, `.measure_zero_of_full`, `.exists_of_step`), `seqProRataPayouts`/`seqCappedPayouts`, and multi-leg `UInt64` waterfall/rebalance algebra (`satAddRoom_no_wrap`, `three_tier_shortfall_toNat`, `senior_credit_u64_conservation`, `lock_rebalance_dichotomy`).

**C26. Environment-independent Certified-ELF discharge & source simulation (`LeanSVM.Verify.CheckedProgramAuto`, `LeanSVM.Compiler.StrictElfDischarge`, `LeanSVM.Compiler.StrictElfDischargeCursor`, `LeanSVM.Compiler.LowerReachEndToEnd`, `LeanSVM.Compiler.SourceSimulationGen`).**
Prefer the **zero-`Lean.Environment`**, **zero-`StrictElfArtifact`** replay-certificate stack for all certified-ELF proofs:
- `CheckedArtifact expectedSize expectedSha256Hex` + `DirectRuntimeObligations` / `CheckedCursorRuntimeObligations` (`LowerReachEndToEnd.checkedCursorRuntimeObligations_of_replay`).
- `FullReplayCertificate` / `fullReplay_to_checkedArtifact` (`.direct` ABI) and `FullCursorReplayCertificate` / `fullCursorReplay_to_checkedArtifact` (`.cursorScratch` + per-frame `frameSpillPrivate` + `.rodataLoad` + M10–M13d) + 1-line `svm_source_sim` (`SourceSimulationGen`) discharging `SourceCorrespondenceOn RuntimeInputContract` directly to `CheckedArtifact`, `ArtifactBinding`, `RuntimeAdmissibility`, `CheckedCursorRuntimeObligations`, and `SolanaM → MachineHalts` refinement.
- *(Legacy `LeanSVM.Verify.CertifiedProgramAuto` `StrictElfArtifact` / `CursorScratchRuntimeObligations` is superseded — do NOT introduce new `StrictElfArtifact` or `Lean.Environment` dependencies.)*

**C27. N-account range framing & multi-slot `commitTx` readback (`LeanSVM.Verify.MultiAccountFrameAuto`; `import LeanSVM.Verify`).**
Provides `InAnyRange`/`SpanDisjointRanges`/`WritesOnlyRanges` (reflexivity, transitivity, monotonicity, `MemStackOr`/`ExecFrame` bridges, primitive `writeU*`/`store*` constructors, disjoint `readU8`/`U16`/`U32`/`U64`/`Pubkey`/`ByteArray`/`TypedStructCodec` readback), plus arbitrary-`List TxAccMeta` multi-slot commit combinators (`dirtyDataRanges`, `dirtyKeysOfMetas`, `ModifiedSlotReadback`, `MultiSlotCommitFrame`, `commitTx_multiSlot_frame`, `commitTx_multiSlot_frame_ranges`, `modifiedSlot_unchanged_{u64,pubkey}`).

**C28. Multi-tx witness execution tactic (`LeanSVM.Verify.WitnessExecTactic`; `import LeanSVM.Verify`).**
Provides `WitnessStepCert`, `commitTx_step_exec`, `WitnessChain` (`.nil`/`.cons`/`.toChainTrace`), `readChainAcctFromSlot_splAmount`, and tactics `svm_witness_step` + `svm_witness_chain [c1, c2, ...]` (3-tx Init→Deposit→Withdraw lifecycle in ~2.2k heartbeats).

**C29. Multi-opcode dispatch & pointer-disjointness framing tactic (`LeanSVM.Verify.DispatchFrameTactic`; `import LeanSVM.Verify`).**
Provides `DisjointIntervals`, `memEqOutside_read{U8,U32,U64,Pubkey,ByteArray}`, `memEqOutside_of_writesWithin`, `commitTx_slot_readback_of_writesWithin`, `dispatch_opcode_peel`, and tactics `svm_disjoint_ptrs` + `svm_dispatch_frame` (multi-opcode 4-field framing in ~5.5k heartbeats).

**C30. Generic CPI staging & post-CPI commit tactic (`LeanSVM.Verify.CpiStageTactic`; `import LeanSVM.Verify`).**
Provides `ScratchConfined`, `CpiStagePlan`/`CpiStageFrame`/`CpiInvokeOutcome` (`stage_spec`, `stage_metasFirst_spec`, `stageAndInvoke_spec`, `stageAndInvoke_metasFirst_spec`), `cpi_commitTx_{multiSlot_frame,singleSlot_frame,dirty_unchanged_u64,dirty_unchanged_pubkey}`, and tactics `svm_stage_cpi` (~1.1k hb) + `svm_cpi_commit` (~8.2k hb).

**C31. Chain-trace invariant & non-interference tactic (`LeanSVM.Verify.ChainInvTactic`; `import LeanSVM.Verify`).**
Provides `ChainInvBundle`, `VaultSolvencyInv`, `TraceInvCert` (auto-discharging `tick` and `externalTx` for owner-scoped NI & PDA vault solvency), `twoProg_trace_preserves`, and tactics `svm_chain_inv` (5–95 hb) + `svm_trace_step` (51 hb).

**C32. Share-pool & directed-rounding tactic (`LeanSVM.Verify.SharePoolTactic`; `import LeanSVM.Verify`).**
Provides `UInt64`↔`Nat` ERC-4626 mint/redeem/burn, non-dilution, round-trip, donation-lock, and delayed-exit `minU64` bridges plus pure `TacticM` tactics `svm_share_round` (48 hb) and `svm_share_math` (1.7k–2.9k hb).

**C33. Oracle, BPS & `K`-slot clamp-bound tactic (`LeanSVM.Verify.OracleBoundsTactic`; `import LeanSVM.Verify`).**
Provides BPS floor/ceil/complement, `im ≥ mm + move`, `clampMove` `K`-slot compounding, staleness/confidence monotonicity, worst-of-two reference-price bounds, and `UInt64` bridges (`clampMove64_nat`, `bpsFloor64_nat`, `bpsCeil64_nat`) plus pure `TacticM` tactics `svm_bps_bound` (45 hb) and `svm_oracle_bound` (1.1k–3.1k hb).

**C34. Account-header framing & binding tactic (`LeanSVM.Verify.AccountHeaderTactic`; `import LeanSVM.Verify`).**
Provides `HdrEq`, `AllHeadersPreserved` (header vs any data-region disjointness, including own-slot data), `TxSlotBundle`/`ValidSerializedInput` header extractors, and pure `TacticM` tactics `svm_hdr_frame` (88–646 hb) and `svm_acct_bind` (40–7.3k hb).

**C35. ByteArray readback & framing tactic (`LeanSVM.Verify.ByteArrayReadbackTactic`; `import LeanSVM.Verify`).**
Provides `byteArrayRead{,U8,U16,U32,U64,Pubkey}` ↔ `SvmState` readback, pointwise agreement, `readByteArray` memory framing, `SlotReadback` bridges, and pure `TacticM` tactics `svm_bytes_read` (185–324 hb) and `svm_bytes_frame` (86–691 hb).

**C36. CPI invocation decode & writeback tactic (`LeanSVM.Verify.CpiDecodeTactic`; `import LeanSVM.Verify`).**
Provides `CpiDecodedInv` (`decodeCpiInvocation`/`CpiInvokeSpec` → `progId`, `metas`, `ixData`, `signers`, non-duplicate `resolveCpiInfos`), `CpiWritebackBundle` (`CpiSlotsGeom` + `marshalCpiCalleeStateWith` + `commitCpiCalleeWritable` → `ValidSerializedInput`, RO/writable data readback, outside-slot framing, `cpiLamportsSumDedup` conservation), and pure `TacticM` tactics `svm_cpi_decode` (397–1.6k hb) and `svm_cpi_writeback` (801–3.1k hb).

**C37. First-order AccountDb Frame & reflective layout disjointness (`LeanSVM.Verify.SeparationFrameTactic`; `import LeanSVM.Verify`).**
Provides `AcctPred`, `owns`/`ownsSome`/`ownsNone`/`ownsOpt`, `ModifiesOnly`, `FrameOn`, the 1-line `acct_frame_rule` over `commitTx`/`executeChainTxn`/`MultiSlotCommitFrame`, verified reflective sorted-interval layout disjointness (`checkSortedDisjoint_sound`: 12-field all 132 pairs in **40 hb** via `rfl`), and pure `TacticM` tactics `svm_acct_frame` (643–1.8k hb) and `svm_layout_disjoint` (791–892 hb).

**C38. Preorder & monotone BFS trace transport (`LeanSVM.Verify.MonoTransportTactic`; `import LeanSVM.Verify`).**
Provides `TracePreorder`, `ReflTransGen`, `FrozenAcross`, `MonoNatAcross`, `PersistentAcross` across `Eq`/`Nat.le`/`UInt64.le`/`ModifiesOnly`/`ChainTrace`/`ProgramAgaveTrace`/`Star`, and pure `TacticM` tactic `svm_mono_bfs` (**66–72 hb** for 6-hop conjunctive frozen + mono + persistent transport).

**C39. Constructive multi-tx exit traces (`LeanSVM.Verify.ConstructiveExitAuto`; standalone import).**
Replaces bespoke multi-tx exit/crank witness towers: provides `ExitStep` (requiring an explicit `.ok ()` execution witness so rolled-back failures are rejected), inductive `ExitTrace`, `delayed_exit` (`request → tick → withdraw`), `crank_chain`, and panic-free backtracking `MetaM` tactics `svm_transport_local`, `svm_keys_sub`, and `svm_exit_chain`.

**C40. Multi-opcode dispatch waves & cross-op field frames (`LeanSVM.Verify.DispatchWaveAuto`; standalone import).**
Replaces per-opcode dispatch boilerplate walls: builds directly on `HandlerAuto.opDispatch` & `DoStep.do_fail_ne_ok` to provide `DispatchTable`, `dispatch_preserves`, `dispatch_inv_trace`, `FieldUnchanged`, `FieldFrameAcrossOps.trace`, backtracking `svm_field_unchanged` (resolving competing writers across `StepFrame`, `TxPreserves`, and `FieldFrameAcrossOps`), hygienic `svm_dispatch_cases`, and head-guided `svm_peel_guard`.

**C41. CPI caller-header framing & `StepWp` MetaM VCGen (`LeanSVM.Verify.CpiCaller{Frame,Reread,Transport}` & `StepWp`/`AutoCong`; standalone imports).**
Provides `CallerHeaderByte` (deliberately excluding mutable data/lamports/owner), `CallerSlotCert` (`callerSlotCert_of_serialized`, `.of_mem_eq`, `.of_memStackOr`, `.of_stepFrame`, `.of_writesWithin`), and `accCallerWritable_of_*` / `accCallerWritable_of_bundle_requireWritable` for Agave caller-slot parity without weakening headline specs. `StepWp` / `AutoCong` provide MetaM-native leaf closers, `wp_vcgen`, and `set_option trace.svm.wp true` (with leading-`let` support beneath `∀`).

**C42. PDA-signed SPL transfers on `LocalTxSetup` (`ConstructivePdaTransferAuto`; exported by `LeanSVM.Verify`).**
`pdaTransferInputs` + `pdaTransfer_ok` run the signed CPI. After a plain step, re-supply `StackRoom s 449` there.

**C43. Per-opcode contracts, multi-program traces & CPI framing (`OpContractAuto`, `TxCpiFrameAuto`, `TxCpiWallAuto`, `MetaTacticCore`; exported by `LeanSVM.Verify`).**
Instantiate `OpContract` (add `OpContractFwd.complete` for forward ops) and lift via `OpContract.dispatch_inv` / `dispatch_frame` / `refines_star` / `refines_stutter`, or across indexed programs (`MultiProgTxStep`) via `MultiProgSim` + `multiProg_refines_star` / `multiProg_preserves_inv`. Linked callees compose via `LinkedCpiSpec` / `LinkedCpiSpecFwd` and `composeLinkedStep` → `ComposedLinkedTxStep`; `TxCpiFrameAuto` (`ActFrame`, `TxInv`) and `TxCpiWallAuto` (`cpi_wall_direct`, `CpiSlotCallReady`) frame CPI calls, while `MetaTacticCore` provides shared `MetaM` tactic primitives (`tryBasicClose`, `omegaGoal`, `tryDecide`, `simpOnlyAll?`).

**D. Hygiene gate.** `import LeanSVM.Verify.Hygiene`, then in a CI file:

```lean
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "MyProtocol.")
```

Fails on unconstrained existentials and non-`[propext, Classical.choice, Quot.sound]` axioms. For witness records, also `Hygiene.auditRecordLinkage` / `auditRecordLinkageMulti` / `auditWitnessStructures` (every non-exempt field of a witness structure must be projected/constrained). See `LeanSVM/Verify/HygieneCheck.lean` for the SDK's own run. Rules: no `decide +kernel` on universal `SolanaM`/dispatch proofs (permitted only for concrete non-vacuity witness certificates via `WitnessExecTactic` and closed constant/disjointness facts), no heartbeat bumps, `-DwarningAsError=true`.

### 3.5 Module Map & Full API Reference

See [`references/api-cheatsheet.md`](references/api-cheatsheet.md) for the complete symbol-by-symbol API reference (§1–7 core modules; §8–25 Typed DSL, `TxCommitFrame`, `SvmPeel`, `MathAuto`, `Hygiene`, `FrameAuto`, Token-2022, `ExecAuto`, `PeelFrameAuto`, `TxBuilderAuto`, `WireAuto`, `HandlerAuto`, `StructFrameAuto`, `TxForward`, `SymExec`). Core modules:
- `LeanSVM.Verify.Memory` — `Pubkey`, SPL Token v1 constants/accessors, `inSpan`/`spansDisjoint`/`memEqRange`/`memEqOutside`, stack discipline.
- `LeanSVM.Verify.Pure` — `PureM` combinators & instances for all read-only primitives & `Input.parse*`.
- `LeanSVM.Verify.Specs` — `LawfulMonad SolanaM`, `WP`/`WPMonad`, `_ok_iff`/`_succeeds`, `@[spec]` triples.
- `LeanSVM.Verify.Footprint` — `WritesWithin`, `ReadsWithin`, `cross_market_noninterference`, `forRange`/`forRange_triple`/`forU64`/`natCountdown_invariant`.
- `LeanSVM.Verify.Layout` — `ValidSerializedInput`, `slots_disjoint`, `data_disjoint`, `parse1..8_valid`, `requireNonDup_at`, `FieldSpan`/`StructLayout`.
- `LeanSVM.Verify.Cpi` — `sysInvokeSignedC_preserves_caller_frame`, `sysInvokeSignedC_preserves_foreign_account_data`, `defaultCpiHandler_*_{ok,succeeds}` (incl. `splTransferChecked`, `splInitializeAccount3`, `systemTransfer`, `systemAllocate`, `systemAssign`), `not_global_pda_injective`, `PdaListDistinct`/`pdaListDistinct_sound`, `PdaTargetSeedUnique`/`pda3_target_seed_unique`, `IsOffCurvePda`/`offCurve_ne_onCurve`/`offCurve_not_in_signers`.
- `LeanSVM.Verify.World` — `executeTxn`, `dispatchTag_preserves_of_handlers`, Account-Database `Chain`/`ChainAcct`/`TxAccMeta`/`serializeTx`/`serializeTx_valid_input`/`serializeTx_isSigner_iff`/`commitTx`/`executeChainTxn`/`ChainStep`/`ChainTrace`/`chainTrace_preserves`/`externalTx_pda_vault_non_debit`, `VaultLedgerTrace`/`vaultLedger_of_splTransferChecked_{credit,debit}`/`vault_delta_eq_signed_transfers`.

### 3.6 Token-2022 and Transfer Hooks

- `LeanSVM.Token2022.findExtensionOffset` walks the initialized TLV region and rejects a truncated entry even after a match. `requireSafeMintTlv` checks the canonical Token-2022 owner, extended mint type, and custody policy. Base-only mints need a separate path.
- Import `LeanSVM.Verify.Token2022Specs` to `svm_peel` the three read-only guards. Use `requireSafeMintTlv_rejects` with an `ExtensionAt` witness and `requireTransferringFlag_spec` for the one-byte extension 15 flag. The module runs its own hygiene audit.
- In a hook `Execute`, check `requireTransferringFlag` on the source before applying policy. Bind the mint and the program-owned configuration (e.g., stored in the mint's validation PDA after the empty Execute meta list) to the transfer.
- `splTransferCheckedWithExtra` forwards caller-resolved metas and CPI privileges in order. Use `writeTransferExtraAccount` for each slot. Apply `TypedCpi`’s `cpi_preserves_other_slots` to the invocation with a dirty set covering all writable forwarded metas. Use the real Token-2022 program in LiteSVM for nested hook execution.

---

## 4. Verification & Audit Runbook

Run all four checks before merging any proof PR (plus `Hygiene.auditNamespace "MyProtocol."`, §3.4-D):

```bash
# 1. Clean build (must have 0 errors, 0 warnings, 0 sorry)
lake build --wfail

# 2. Axiom census (must report 0 violations outside [propext, Classical.choice, Quot.sound])
lake env lean --stdin <<'EOF'
import MyProtocol.Composition
import Lean
open Lean in
#eval show MetaM Unit from do
  let env ← getEnv
  let allowed : Std.HashSet Name := Std.HashSet.ofList [`propext, `Classical.choice, `Quot.sound]
  for (n, info) in env.constants.fold (init := #[]) (fun acc n info => acc.push (n, info)) do
    if n.toString.startsWith "MyProtocol." then
      if let .thmInfo _ := info then
        let extra := (← collectAxioms n).toList.filter (!allowed.contains ·)
        if !extra.isEmpty then throwError s!"Disallowed axioms in {n}: {extra}"
  IO.println "Axiom census PASSED (strictly [propext, Classical.choice, Quot.sound])"
EOF

# 3. Per-file / per-lemma timing check (target <5s/lemma, <30s/file)
lake env lean -Dprofiler=true MyProtocol/T1Conservation.lean

# 4. Certified sBPF v3 ELF build + LiteSVM adversarial tests
lake exe lean-svm certify MyProtocol MyProtocol.entrypoint
lake exe lean-svm build MyProtocol MyProtocol.entrypoint -o target/my_protocol.so --certify
```

- **§38 Share-Pool & Delayed-Exit Math (`LeanSVM.Verify.SharePoolMath`):** [references/share-pool-math.md](references/share-pool-math.md) — virtual-offset ERC-4626 pricing, directed rounding, donation locks, interleaved `SharePoolTrace` cash floors, and `ExitReceipt` cooldown invariants.
- **§36 Straight-Line Handler Body Stepper (`LeanSVM.Verify.HandlerStepAuto`):** [references/handler-step-auto.md](references/handler-step-auto.md) — `svm_peel_body`, `svm_step_one`, and `@[svm_step_spec]` symbolic stepping for guards, loads, checked math, and struct writes (226 hb on 15-step handlers).
- **§37 Fixed-Stride Struct-Array & Scan Lens (`LeanSVM.Verify.TypedArrayAuto`):** [references/typed-array-auto.md](references/typed-array-auto.md) — `ArrayLayout`, `StructArrayLens`, O(1) element/header write framing, and backward+constructive `forAll`/`findFirst`/`count`/`fold` scans (1,136 hb combined 8×64B benchmark).
- **§34 Constructive Multi-Tx Chain Traces (`LeanSVM.Verify.ConstructiveChainAuto`):** [references/constructive-chain-auto.md](references/constructive-chain-auto.md) — `ChainTxSetup` (360 hb 8-acc), `constructive_agave_step`, `ConstructiveChainTrace`, `svm_chain_fwd`, `svm_agave_chain`, `svm_dirty_frame`, and `svm_raw_close`.
- **§35 Generic `invokeSigned` & `CreateAccount` PDA CPIs (`LeanSVM.Verify.CpiInvokeAuto`):** [references/cpi-invoke-auto.md](references/cpi-invoke-auto.md) — key-resolved account metas, `ixData` extraction, PDA signer seeds, `invokeSigned_spec` (831 hb), and `createAccount_pda_spec` (244 hb).
- **§40 Multi-Program CPI→Chain Composition (`LeanSVM.Verify.CpiChainStepAuto`):** [references/cpi-chain-step-auto.md](references/cpi-chain-step-auto.md) — `CalleeContract`, `CalleeFaithfulWitness`, `compose_caller_callee_step`, and interleaved `MultiProgTrace` (1,000 hb benchmark).
- **§39 Checked `UInt64`/`Int64` Refinement Normalizer (`LeanSVM.Verify.UInt64ArithAuto`):** [references/u64-arith-auto.md](references/u64-arith-auto.md) — `svm_u64_norm`, `svm_u64_arith`, `BiasedU64`, and exact `Nat`/`Int` checked-op + floor/ceil division bridges (437–1,353 hb).
- **§41 Generic Agave multi-account handler wiring** covers checked slot descriptors, typed pre/post reads,
  signed SPL writeback and finite ledger sums. [HandlerWireAuto](references/handler-wire-auto.md)

---

## 5. How to Prove Fast at Scale (Modular Architecture, Build Reuse & Small-Model Throughput)

Full copy-pasteable guide: [references/scale-proving.md](references/scale-proving.md) · Bundled SDK tools: `scripts/verify_gate.py` (`<1s` CI/pre-review gate) & `scripts/lean_prover.py` (parallel small-model Lean prover).

Size every proof unit for a **small, fast prover** (e.g., local Qwen4 / 3B-active MoE). Small-model sizing forces clean module boundaries, minimal import cones, fast incremental builds, and high review velocity.

### 5.1 Strict Unit Sizing & DAG Layering (No Monoliths)
- **Leaf file budget:** **200–500 lines**, **`<15s`** `lean` check. Hard split trigger: any file crossing **1,000 lines** or **60s** compile time MUST be split before further iteration — never eat repeated 4–5 min monolithic rebuilds.
- **Declaration budget:** keep every `private theorem` / helper **<60–80 lines** so nothing approaches Lean's default 200k heartbeat cap.
- **Wide, shallow import DAG (never deep chains):**
  - Separate tiny frozen **interface/spec files** (`Defs` / `Types` / `Layout`, `<150` lines) from **proof leaf files** (`OpGroupA`, `OpGroupB`, `OpGroupC`, each importing ONLY the interface + primitives it actually needs) and a **thin glue file** (`Composition`, `<200` lines).
  - Never add new proofs to a heavily-imported upstream module (`TypedToken2022Vault`, `LowerABIEndToEnd`, etc.) when a leaf sibling module can prove the extension with **0 downstream recompiles**.
  - Minimize transitive imports per leaf: avoid pulling in umbrella modules (`MyProtocol.lean`, `TypedHygieneCheck.lean`) from leaf proofs.

### 5.2 Build & `.olean` Reuse Across Worktrees and Pushes
- **Copy warm `.lake/build` into worktrees with `cp -a` (NEVER `cp -al`):** hardlinked `.olean`s corrupt concurrent `lake build`s; `cp -a` gives each isolated worktree a warm cache in seconds with zero cross-talk.
- **Preserve `.olean`s on landing:** when merging a worktree rooted at `HEAD` back into the main checkout, copy the newly built `.olean`/`.ilean`/`.c`/`.o` artifacts alongside the `.lean` files so final `--wfail` push verification reuses warm builds instead of recompiling 30–50 downstream modules.
- **Cache `LEAN_PATH` once for prover harnesses:** run `lake env printenv LEAN_PATH` / `LEAN_SRC_PATH` / `which lean` **once** at harness startup and invoke `lean -DwarningAsError=true` directly (~1–2s per check vs spawning `lake env` repeatedly).
- **Slice-iterate before full build:** while editing a medium file, check individual lemmas in ~2–3s via `lake env lean --stdin` on a minimal prefix + target slice; run full `lake build --wfail` ONCE at the end of a round.
- **Defer whole-repo gates to release:** run `<1s` style + namespace-registration + doc-anchor checks and targeted module `lake build --wfail` per commit; run full-repo aggregate audits (using single-pass `Hygiene.auditNamespaces`, seconds instead of looping `auditNamespace` N times) and full ELF/LiteSVM suites once at milestone/release time.

### 5.3 Architect / Prover / Reviewer Split (Max Throughput)
- **Frontier architect:** design definitions, invariants, shared `LeanSVM.Verify` abstractions, and slice work into **non-overlapping** leaf modules or frozen theorem statements (`sorry`-prechecked in parallel before spending GPU tokens).
- **Small-model prover fleet (parallel fan-out, e.g. 8–16 concurrent Qwen4 workers):**
  - Enforce the full gate inside `check` (`0 sorry`, `0 admit`, `0 warnings`, `0 ;`/`<;>`, lines `<=120`, trailing whitespace, strictly `[propext, Classical.choice, Quot.sound]`, `Hygiene.auditNamespace`).
  - Use bounded thinking (`--think-tokens 3000 --max-tokens 12000` or `--act-first` with 1 think burst on stagnation), early-stop after ~8 stagnant checks, and `--min-proof-chars 0` (never penalize short micro-proofs).
  - Give workers read-only `#check`/`#print`/`#eval` (`eval_lean`) so they inspect exact signatures instead of guessing.
- **Dual read-only commit review:** review every final diff for soundness, non-circularity, edge cases, and isolated negative regressions before pushing.

### 5.4 Empirical High-Throughput Pipeline Rules (Zero-Stall Parallelism)
- **Persistent hot worktrees (1 per worker):** Reuse long-lived detached worktrees (`git worktree add --detach` + `cp -a --reflink=auto .lake`, ~2s) and refresh them with `git fetch <main> main && git reset --hard FETCH_HEAD && git clean -fd <src>/` — **never** delete `.lake/build` between tasks.
- **Incremental leaf builds ONLY (no per-push full rebuilds):** Verify each commit with `lake build --wfail <ChangedLeaves>` + direct importers (plus `<1s` static style/doc gates). Skip whole-repo rebuilds and global hygiene sweeps per push; batch global registration once at milestone time.
- **Surgical `edit_file` only (never full-file rewrites):** On any file >100 lines, patch only the target lines/lemma. Full-file `write_file` rewrites dominate model output latency on iterative proof repair.
- **Never run `#eval` on full `serializeTx` / `serializeTxWithCpi`:** Interpreting full Agave serialization in `#eval` can spin 15–20+ min at 100% CPU. Always use `LeanSVM.Verify.WitnessAuto.fastSerializeMem` + `by decide +kernel` (or algebraic proofs) and wrap every CLI probe / build in `timeout 30` / `timeout 90`.
- **Tiered model routing for max throughput:**
  - **Medium reasoning** (`inherit` at Medium): sweet spot for open-ended protocol proof gaps, compiler soundness proofs, and reusable `LeanSVM.Verify.*` library kits (~1.5–2× faster per turn than High without losing multi-step Lean planning).
  - **Fast/Flash tier**: strong for well-scoped, fixed-signature intra-file or cross-tower LOC compression (`-300` to `-600` LOC/file in 15–30 min); avoid ultra-light tiers (`flash_lite`) for autonomous Lean editing.
  - **Async post-push read-only High-effort audit:** Push once the incremental kernel build (`--wfail`, strictly `[propext, Classical.choice, Quot.sound]`, `Hygiene.auditNamespace`) passes, then run an async read-only High-effort audit on the **clean, idle** main repo (never collide a `lake build` with a concurrent read-only audit in the same directory).
- **Upstream-first LOC compression & issue-proof reuse:** Default to `LeanSVM.Verify.*` kits and Tier-2 tactics (`WitnessExecTactic`, `DispatchFrameTactic`, `CertifiedProgramAuto`, `MultiAccountFrameAuto`, `TokenTransferAuto`, `WitnessAuto`, `LinkedCpiAuto`, `SharePoolAuto`, `ExactTrace`, `CpiCommitAuto`, `SlotFrameAuto`, `OwnerNiAuto`, `QueueDrainAuto`) for both **new issue/protocol proofs** and refactoring. Before hand-golfing consumer proofs, lift repeated patterns into `LeanSVM.Verify.*`, then collapse consumer proof towers onto those kits.

### 5.5 Avoiding Bottlenecks & Token Hogs (Empirical Guardrails)
- **Hard worker-scope cap (1–3 files / ~3k–6k LOC max per subagent):** Never hand a single agent a 15–25 file (15k–27k LOC) proof tower or a 40-file feature in one conversation. Long sessions hit 900–3,500 steps where every tool call resends 100k–225k cached context tokens (**quadratic token burn**) and trigger API `429 RESOURCE_EXHAUSTED` bursts. Splitting the exact same work into 1–3 file workers cuts total token spend **4–6×** and finishes faster.
- **No symlinked `.lake/packages` across worktrees:** Every worktree MUST own an isolated `.lake/packages` copy (`cp -a --reflink=auto .lake`). Symlinking `.lake/packages` into the main repo causes concurrent `lake build`s at different dependency pins to clobber each other's checkout.
- **Separate read-only audit worktree from the push queue:** Run async post-push High-effort read-only audits in a dedicated clean detached worktree synced to the pushed commit so audits run immediately in parallel on a separate quota pool without blocking on or colliding with the main repo's serial `lake build` push queue.
- **Match concurrency to API quota, not CPU cores:** On a 64-core box, Lean builds rarely saturate CPU; the real ceiling is API rate limits (`429`). Hold active Medium workers around **6–8 concurrent** (plus separate-pool High auditors) and resume any transient `429` immediately rather than spawning duplicates.
- **Deterministic doc-anchor updates on batched LOC merges:** When landing multiple LOC-compression commits sequentially, update shifted `file.lean#L<old>` anchors in `README.md`/`AUDIT_CORE.md` via exact unique string-replacement + `scripts/check_docs.py` instead of `git apply` patches (which break on adjacent hunk context drift).
- **Check worker `last_act` & transcript size periodically:** A 5-line transcript telemetry check (`full_KB`, `turns`, `last_act`) catches silent zombie `#eval` spins (`last_act > 15m` with no active `lake build`) and runaway context hogs (`>5 MB` / `>1,500` turns) early so stalled workers are killed and replaced with bounded 1–3 file replacements.
- **Pin-match `.lake/build` across worktrees on dependency bumps:** When bumping an upstream dependency pin (e.g., `lean-svm`), build ONCE in the primary repo and refresh worker worktrees from that warm `.lake/build` (`cp -a --reflink=auto`) — or keep LOC workers pinned at their existing warm rev for untouched files — to avoid 15–20 min cold dependency rebuilds per worker.
- **1-file cap & 2–3-pass stop rule for `flash` high-ROI kit adoption:** Once upstream `LeanSVM.Verify.*` kits are built, `flash` delivers strong $/LOC ROI on **single-file (1.5k–4k LOC)** mechanical kit adoption (`SlotFrameAuto`/`OwnerNiAuto`/`CpiCommitAuto`/`QueueDrainAuto`/`SharePoolAuto`/`CertifiedProgramAuto`/`MultiAccountFrameAuto`/`DispatchFrameTactic`/`WitnessExecTactic`/`CpiStageTactic`/`ChainInvTactic`) on a separate quota pool, whereas Medium remains superior for multi-file architectural abstractions and open-ended proofs. Stop after **2–3 `flash` passes** (~250 steps) per file: diminishing returns and context bloat dominate past pass 3 — land the achieved compression or lift remaining repeated patterns into an upstream `LeanSVM.Verify.*` kit instead of looping.
- **Exclude umbrella modules from incremental importer builds:** When verifying a leaf file plus its direct importers with `lake build --wfail`, ALWAYS exclude repo-wide umbrella files (e.g. `TypedHygieneCheck`, `MyProtocol.lean`, `Examples.lean`) — accidentally including an umbrella module triggers a 15-minute full-repo rebuild (`10+ GB` RAM) per worker.
- **Kill and swap context hogs past ~1,000 steps:** If an iterative worker crosses ~1,000 steps (>3 MB / >150k cached tokens per turn), kill it and spawn a fresh 0-context finisher over the edits already on disk; it finishes the last 1–2 errors in <100 steps at 1/10th the token cost.
- **Land multi-finding audit fixes incrementally:** When a post-push audit flags 3+ independent P0/P1 findings spanning >10 files, commit and push each independent verified fix as its own strict-improvement commit rather than bundling all findings into one long-running mega-worker (prevents a hard tail witness from holding up already-proved P0/P1 fixes).
- **Never use `elab` hacks to access `private` symbols (and grep `Fact%` before deleting `private` lemmas):** Accessing another module's `private` declarations via raw `Environment` lookup breaks refactoring safety and hides transitive dependencies. Export cross-module helpers cleanly; during LOC compression, grep for `Fact%` / metaprogramming references before deleting any `private` lemma.
- **Strip both `Expr.mdata` and `Expr.letE` in exported `TacticM` target classifiers:** Lean's `have` tactic wraps subsequent goals in `Expr.mdata`, and `let` wraps in `Expr.letE`. Always strip both before inspecting target heads or splitting `And`, and add external-import regression tests with `have` + `let` + `LEAN_ABORT_ON_PANIC=1`.
- **Memoize `TacticM` classifiers over shared `let`-DAGs & backtrack across local hypotheses:** Never expand `Expr.letE` by naive `b.instantiate1 v` (exponential blowup on nested `let`s) and never greedily commit to the first `assumptionCore` bundle when multiple bundles exist in context.

### 5.6 Anti-Rebloat, Two-Tier Refinement & Incremental Milestone Discipline
- **Two-Tier Refinement (`Compiled ⊑ AbstractSpec`) over raw-`SvmState` scenario towers:** Never write another 5–15 file `SvmState`/`serializeTx`/`commitTx` tower for a new economic or liveness property when an `AbstractWorld` + per-opcode refinement (`Core.dispatch ⊑ AbstractCoreStep`) can lift a 30–80 line pure typed proof to `AccountDb` in one line (`sim_lifts_inv` / `sim_lifts_trace`).
- **First-order `AccountDb` Frame Rule + Reflective Layout Disjointness:** Use `FrameOn` / `svm_acct_frame` for untouched-account / `QueueNi` preservation and sorted-interval reflective `checkSortedDisjoint` (`rfl` / `decide`) for struct-field disjointness instead of per-file `omega` / `WritesWithin` boilerplate.
- **Zero-orphan module discipline:** Every new proof leaf MUST be wired into the repo's root module (`MyProtocol.lean`), aggregate hygiene module (`TypedHygieneCheck.lean`), and verified by `scripts/check_orphans.py` so no proof silently drifts out of CI/hygiene.
- **Small, independently shippable milestones (never stall in big heavy work streams):** Decompose architectural upgrades (Two-Tier Refinement, Rely-Guarantee CPI, universal compiler passes) into 1–3 leaf commits (`< 300` LOC/leaf, 15–45 min each) that each pass `--wfail` and strictly improve the repo; post the milestone plan and every landed commit SHA directly on the tracking GitHub issue.
- **Structural compression supersedes micro-golfing:** Once Two-Tier Refinement + Separation/Reflective framing are active, prioritize migrating proof towers onto those abstractions (5×–10× reduction) over single-file micro-golfing.



