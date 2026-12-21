# ZTS Plan: `aeyakovenko/lean-svm#128` Blockers `#25..#31`

Branch: `lsvm-128-b25` (base `882e2da`)
Budget: 2 halves, strict `< 750 LOC` per new file, zero bloat in `LeanSVM/Svm/Spec.lean`, pure kernel axioms `[propext, Classical.choice, Quot.sound]`, incremental leaf builds.

## Half 1 — Feed Decoders, CPI Target/Signer Binding, Ix Sysvar, Optional Trailing Ix Fields (`#25..#28`)
- [x] **#25 (`LeanSVM/Verify/DslFeeds.lean`, 673 LOC, 117 theorems)**: Pyth V2 (`PriceUpdateV2`), Chainlink, Switchboard declarative `Query`/`AccountView` decoders + `ByteArray` ↔ `SvmState` spec lemmas + freshness/confidence predicates.
- [x] **#26 (`LeanSVM/Verify/DslCpiBind.lean`, 381 LOC, 41 theorems)**: Generic CPI target pubkey + exact account metas + PDA(`seeds`, `pid`) signer binding combinator & theorems over `invokeSigned` / `CpiUpdate2` / `VerifiedCpiHandler2`.
- [x] **#27 (`LeanSVM/Verify/DslIxSysvar.lean`, 643 LOC, 70 theorems)**: Instructions sysvar (`Sysvar1nstructions1111111111111111111111111`) declarative `Query` & `AccountView` introspection helpers (`numInstructions`, `currentIndex`, instruction offset/programId/dataLen/data lookup) + `ByteArray` ↔ `SvmState` spec lemmas.
- [x] **#28 (`LeanSVM/Verify/DslIxOpt.lean`, 626 LOC, 74 theorems)**: Declarative `IxReader` / `ixOptU8` / `ixOptU64` / `ixOptPubkey` with explicit defaults when `ix.len < off + width` + `eval`/`run` equivalence & frame lemmas.

## Half 2 — `> 5` Accounts Flat Frame, Plan-Refining Kernel Tail, Checker Strict Dead-Impl Mode, Tests & Gates (`#29..#31`)
- [x] **#29 (`LeanSVM/Verify/DslSpecN.lean`, 439 LOC, 44 theorems)**: Flat `unpack6`/`unpack7`/`unpack8`, `slot6`/`slot7`/`slot8`, `specs6`/`specs7`/`specs8`/`specsFin`, `SafeDistinctUpdate2`/`SafeDistinctUpdateN` for `Fin n` and tuples, `runFlat6`/`runFlat7`/`runFlat8` in a single flat call frame without split frames.
- [x] **#30 (`LeanSVM/Verify/DslPlanRefine.lean`, 315 LOC)**: Generic `"header-on-DSL + kernel tail refines pure plan"` combinator (`VerifiedTailHandler`) + contract & chain-step refinement, error-code preservation, and prefix lifting theorems.
- [x] **#31 (`LeanSVM/Svm/Checker.lean` + `LeanSVM/Svm/CheckerTest.lean`)**: `failOnDeadImpl : Bool := false` flag + `leanSvm.checker.strictDeadImpl` option + `#audit_check_strict` making `DEAD IMPL` a hard elaboration error + unit test catching dead `Impl` decls (`Impl.instructionTag`, `Impl.splitter`) while preserving default backward compatibility.
- [x] **Wiring & Verification (`LeanSVM/Verify/DslB25Test.lean`, `LeanSVM/Verify.lean`, `LeanSVM/Svm/Decl.lean`, `LeanSVM/Verify/HygieneCheck.lean`, & 4 Repo Gates)**.
