# ZTS Plan: `aeyakovenko/lean-svm#128` Blockers `#25..#31`

Branch: `lsvm-128-b25` (rebased onto `origin/main` `f89b412`)
Budget: 2 halves + Astra Pre-Merge P1/P2 fixes, strict `< 750 LOC` per new file, zero bloat in `LeanSVM/Svm/Spec.lean`, pure kernel axioms `[propext, Classical.choice, Quot.sound]`, incremental leaf builds.

## Half 1 — Feed Decoders, CPI Target/Signer Binding, Ix Sysvar, Optional Trailing Ix Fields (`#25..#28`)
- [x] **#25 (`LeanSVM/Verify/DslFeeds.lean`, 569 LOC + `LeanSVM/Verify/DslFeedsChainlink.lean`, 333 LOC)**:
  - Pyth V2 (`PriceUpdateV2`, disc `0xcdf47e9d6323f122`, offsets `40/41/73/81/89/93/125`, slot + `publishTime` max-age & future-skew checks),
  - Real Chainlink Solana OCR2 `Transmissions` ring-buffer decoder (`headerTotal=200`, `entrySize=48`, `version@8`, `decimals@138`, `latestRoundId@143`, `liveLength@148`, `liveCursor@152`, wrap-around cursor `(liveCursor + liveLength - 1) % liveLength`, entry `slot@+0`, `timestamp@+8`, `answer i128 @ +16/+24`),
  - Real packed Switchboard V2 `AggregatorAccountData` (`350/366/374/382`, `minSize=386`) and Switchboard On-Demand `PullFeedAccountData` (`2264/2272/2280/2288/2360/2368`, `minSize=2392`).
- [x] **#26 (`LeanSVM/Verify/DslCpiBind.lean`, 570 LOC)**: Generic CPI target pubkey + exact account metas (`meta_keys_bound`) + byte-level PDA signer-seed binding (`decoded_signer_seeds_eq`, `escalated_signer_eq_pda_of_group`) discharged directly from stack-written `SignerGroup`/`SeedTable` descriptors, plus `BoundMetaEntry` (`Svm.Decl` Rule 2 clean) & `VerifiedCpiHandler2.only_invokes_bound_target`.
- [x] **#27 (`LeanSVM/Verify/DslIxSysvar.lean`, 643 LOC)**: Instructions sysvar (`Sysvar1nstructions1111111111111111111111111`) declarative `Query` & `AccountView` introspection helpers (`numInstructions`, `currentIndex`, instruction offset/programId/dataLen/data lookup) + `ByteArray` ↔ `SvmState` spec lemmas.
- [x] **#28 (`LeanSVM/Verify/DslIxOpt.lean`, 524 LOC)**: Declarative `IxReader` / `ixOptU8` (native 1-byte read via `Query.argByteAt` whenever `off + 1 ≤ ix.len`) / `ixOptU64` / `ixOptPubkey` with explicit defaults + `eval`/`run` equivalence & frame lemmas.

## Half 2 — `> 5` Accounts Flat Frame, Plan-Refining Kernel Tail, Checker Strict Dead-Impl Mode, Tests & Gates (`#29..#31`)
- [x] **#29 (`LeanSVM/Verify/DslSpecN.lean`, 439 LOC)**: Flat `unpack6`/`unpack7`/`unpack8`, `slot6`/`slot7`/`slot8`, `specs6`/`specs7`/`specs8`/`specsFin`, `SafeDistinctUpdate2`/`SafeDistinctUpdateN` for `Fin n` and tuples, `runFlat6`/`runFlat7`/`runFlat8` in a single flat call frame without split frames.
- [x] **#30 (`LeanSVM/Verify/DslPlanRefine.lean`, 316 LOC)**: Generic `"header-on-DSL + kernel tail refines pure plan"` combinator (`VerifiedTailHandler`) + contract & chain-step refinement, error-code preservation, and prefix lifting theorems.
- [x] **#31 (`LeanSVM/Svm/Checker.lean` + `LeanSVM/Svm/CheckerTest.lean` + `LeanSVM/Svm/CheckerDeclTest.lean`)**: `failOnDeadImpl : Bool := false` + `leanSvm.checker.strictDeadImpl` + `#audit_check_strict`, all 7 new DSL modules added to `svmDeclSurfaceMods`, and positive `B25DeclProg` `#audit_check` integration test.
- [x] **Wiring & Verification (`LeanSVM/Verify/DslB25Test.lean` 637 LOC, `LeanSVM/Verify.lean`, `LeanSVM/Svm/Decl.lean`, `LeanSVM/Verify/HygieneCheck.lean`, & 4 Repo Gates)**.
