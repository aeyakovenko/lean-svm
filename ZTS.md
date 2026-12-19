# Zeno Task Scheduler (ZTS) Log — `lean-svm`

Predicted-versus-actual execution log for tasks scheduled under the Symmetric Zeno Task Scheduler (ZTS).

## Schema

- **Task**: Step ID, issue(s), and goal.
- **First Est.**: Initial total estimate in **agent-hours (`ah`)** (`Half 1 + Half 2`), written down before starting (`1 ah = 60m`).
- **Split**: Bisection into **Half 1** (a real, live simplifying lemma/abstraction — or the riskiest piece as a real lemma spike) and **Half 2** (the rest).
- **Half 1 Actual**: Elapsed agent-hours (`ah` / minutes), commit SHA, and diffstat (`+ins / -del`, net LOC).
- **Re-est. after H1**: Updated agent-hour estimate for Half 2 (or backward split `H1b`) once Half 1 is on `main`.
- **Half 2 Actual**: Elapsed agent-hours (`ah` / minutes), commit SHA, and diffstat (or pointer to the next step).

## Calibration Summary (2026-12-19)

| Metric | Observation |
|---|---|
| Leaf / Verify combinator halves (`5f8ff03`, `4139545`, `5430cfc`) | Accurate to optimistic: estimated `0.17–0.20 ah` (`10–12m`), actual `0.13–0.43 ah` (`8–26m`, `1–2x`). |
| Compiler / `SpillTransfer` / `SpillCertSynth` halves (`858e8b2`, `9ab1046`) | Consistently underestimated `2–3x` on first pass (`0.25 ah` est -> `0.95–1.15 ah` actual); checkpoint + backward ZTS split (`WIP patch -> fresh turn`) reliably landed them on pass 2. |
| Refactor / Astra cleanup halves (`34e5a26`, `5196e53`, `5344b6c`) | Predictable (`0.45–0.92 ah`, `27–55m`) and reliably produced negative net LOC (`-265`, `-101`, `-11`). |

## Task Log

| Step / Issue | First Est. (ah) | Split (Half 1 \| Half 2) | Half 1 Actual (ah / Time, SHA, Lines) | Re-est. after H1 | Half 2 Actual (ah / Time, SHA, Lines) | Notes |
|---|---|---|---|---|---|---|
| **L10** (`#110` refactor + clock cert) | `0.42 ah` (`0.20 + 0.22`) | **H1:** Factor `HelperWalkSpillCert` + pin literal SHA-256 \| **H2:** `shapeBClockFullCursorCert` (672B) | **`0.45 ah`** (27m, `06:41→07:08Z`), `5196e53`, `+471/-572` (**-101**) | H2 -> **`0.50 ah`** (30m, fresh turn L11) | Deferred to **L11** | Astra 1st-Pass PASS on H1 |
| **L11** (`#110` clock cert + `#232` Scalar) | `0.42 ah` (`0.25 + 0.17`) | **H1:** `shapeBClockFullCursorCert` + ANF `rawStackAlloc` frontier \| **H2:** `Scalar.require/ite/satAdd` | **`0.95 ah`** (57m, `07:08→08:05Z`), `9ab1046`, `+542/-210` (**+332**) | H2 -> **`0.20 ah`** (12m, fresh turn L12) | Deferred to **L12** | 3-chunk SHA-256 + ANF frontier took `~3.8x` H1 est. |
| **L12** (`#232` Scalar + `#110` EvilMatcher) | `0.42 ah` (`0.17 + 0.25`) | **H1:** `Monad Scalar` + `require/ite/when/satAdd` \| **H2:** Diagnose & fix `EvilMatcher` `--check-spill` | **`0.20 ah`** (12m, `08:05→08:17Z`), `4139545`, `+268/-5` (**+263**) | H2 -> **`0.33 ah`** (20m, recurse in L12) | **`0.40 ah`** (24m, `08:17→08:41Z`), `0d8276d`, `+350/-136` (**+214**) | Forward ZTS recursion succeeded; modes 0–6 fixed, mode 7 split to L13 |
| **L13** (`#110` EvilMatcher mode 7 + Matcher) | `0.42 ah` (`0.20 + 0.22`) | **H1:** `EvilMatcher` mode 7 (`WalkKind.fixed`, `Acc0Val`) \| **H2:** `Matcher` / `InsuranceModule` `--check-spill` | **`0.58 ah`** (35m, `08:41→09:17Z`), `b5f789f`, `+544/-42` (**+502**) | H2 -> **`0.42 ah`** (25m, fresh turn L14) | Deferred to **L14** | Astra 1st-Pass PASS; real `EvilMatcher` ELF (1776B) PASSES `--check-spill` |
| **L14** (`#110` real `Percolator.Matcher`) | `0.42 ah` (`0.25 + 0.17`) | **H1:** Real `Percolator.Matcher` `--check-spill` \| **H2:** Scan all 12 Percolator ELFs | **`0.43 ah` checkpoint** (26m) — parked `matcher_spill_wip.patch` | H1b -> **`0.42 ah`** (resumed in L17) | Split into **L17** | Checkpoint preserved full work cleanly without discarding |
| **L15** (`#120` Hygiene + `#239` Writeback) | `0.42 ah` (`0.20 + 0.22`) | **H1:** `#120` `Hygiene.sameEnvImpl` stamp + hoist `HandlerCpiWriteback` \| **H2:** Finish `Matcher` `--check-spill` | **`0.43 ah`** (26m, `09:51→10:17Z`), `2c3b831`, `+503/-4` (**+499**) | H2 -> **`0.42 ah`** (priority `#239` L16 first) | Deferred to **L17** | Astra 1st-Pass PASS; closed `#120` Part 1 |
| **L16** (`#239` `HandlerCpiForwarded`) | `0.42 ah` (`0.23 + 0.18`) | **H1:** `CpiWriteback.of_forwarded` + `words2_spl` \| **H2:** Finish `Matcher` `--check-spill` | **`0.43 ah`** (26m, `10:17→10:43Z`), `5430cfc`, `+903/-0` (**+903**) | H2 -> **`0.42 ah`** (fresh turn L17) | Deferred to **L17** | Unlocked `-1,880` LOC cut in Percolator (`#239`) |
| **L17** (`#110` real `Percolator.Matcher` H1b) | `0.42 ah` (`0.25 + 0.17`) | **H1:** Finish `matcher_spill_wip.patch` for real `Percolator.Matcher` \| **H2:** Scan all 12 Percolator ELFs | **`1.15 ah`** (69m, `10:44→11:53Z`), `858e8b2`, `+3113/-861` (**+2252**) | H2 -> **`0.42 ah`** (fresh turn L18) | Deferred to **L18** | Real `Matcher` (12KB, depth 4, 12 helpers, 76 spills) PASSES `--check-spill` |
| **L18** (`#110` 12-ELF scan + BFS perf) | `0.42 ah` (`0.20 + 0.22`) | **H1:** 12-ELF `--check-spill` diagnostic + loop-header BFS perf + 4 Astra trims \| **H2:** Fix Pattern 1 (`accReadPtr`) | **`0.92 ah`** (55m, `11:53→12:48Z`), `5344b6c`, `+84/-95` (**-11**) | H2 -> **`0.30 ah`** (18m, paired into L19 H2) | Deferred to **L19 H2** | Astra 1st-Pass PASS; 180s+ hangs -> 3–23s; mapped all 12 ELFs to 2 patterns + 1 O(N) fix |
| **L19** (`#121` Prelude + `#110` Pattern 1) | `0.42 ah` (`0.17 + 0.25`) | **H1:** `#121` `CheckedDispatchPrelude` \| **H2:** `#110` Pattern 1 `WalkKind.accRead` + `computeWalkCleanBlocks` O(N) | **`0.13 ah`** (8m, `12:50→12:58Z`), `5f8ff03`, `+22/-8` (**+14**) | H2 -> **`0.30 ah`** (18m, recurse in L19) | **`0.60 ah`** (36m, `12:58→13:34Z`), `+494/-157` (**+337** code) | H1 closed `#121` (Astra PASS); H2 landed kernel-proved `WalkKind.accRead`, O(N) `computeWalkCleanBlocks`, and `pubkeyEqShapeEntrypoint` replay; Percolator companions (`LimitMatcher`/`GovernanceModule`/`IncentivesModule`/`InsuranceModule`/`RewardModule`) run in 5–13s (`EvilMatcher`+`Matcher` PASS; next-helper diagnosis -> L20, est `0.42 ah`) |
| **L20** (`#110` Percolator Companions Sweep) | `0.75 ah` (`0.35 + 0.40`) | **H1:** Diagnose companion ELFs + fold 5 Astra trims + `WalkKind.fixed` `nonDup` & `AffRel.sum` `≤` \| **H2:** Caller-disjoint `purePtrBox` (`sret` + mixed `stackPtr`/`accRead`) + dynamic `accWalkOff + range` | **`0.63 ah`** (38m, `13:35→14:13Z`), `+413/-209` (**+204** code) | H2 -> **`0.50 ah`** (30m, fresh turn L20 H2) | Deferred to **L20 H2** | Mapped all failing helpers across `LimitMatcher`/`GovernanceModule`/`RewardModule`/`IncentivesModule`; `LimitMatcher` errors cut 27→15 (`fn_3_` & `fn_7_` 100% clean); strengthened `pubkeyEqShapeEntrypoint` replay (match `0` vs mismatch `0x400000000`) |
