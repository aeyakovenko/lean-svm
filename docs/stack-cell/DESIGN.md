# Stack buffers: one pointer for the source and the compiled program (design and measurements, 2026-12-25)

For lean-svm#173. Nothing here changes the compiler. "The 9" are percolator-lean's nine programs.

## What is really wrong

Frontier certificate: at an allocation site in a helper at depth `d`,
`source sp offset = 4096*d + site.off + size` (`LowerReachAlloc.lean:36-38`). That is address identity: the
source packs buffers downward and never frees; the machine puts each in the static frame of the running function.
No discipline on the source side alone can make these equal, because the Lean model does not know which functions
are compiled out of line.

The sites `checkStackAllocNodeCert` does not accept are all displaced Clock sites (`displacedClockOff?` is some;
propamm 4/4, limit_book 6/6, governance 7/7). They have their own step and are not part of this failure.

"Row N" below is a row of the blocker table in the first measurement comment on lean-svm#173
(issuecomment-8056611552), and "item 3" an item of the list in that issue.

## The ways out

**a. Relate buffers one by one** (source address -> machine address, per live buffer).
Every "register = source value" fact in `LowerABIEndToEnd` (2258), `LowerStackAlloc` (2232),
`LowerCursorDisplaced*` (3297) becomes "up to renaming", including pointers stored in buffers (CPI and PDA
descriptor tables). Needs an escape argument (a helper's slot is reused after it returns). Calls then see
different addresses, so item 3 of the ElfStep list stays. No change to emitted code. Largest proof.

**b. Scope allocation in the model** (restore sp after a block). By rule of `checkNodeFrontier`:
* `ret` rule (`retDelta = delta`; most failures: propamm 76/76, core 932/1310): cleared.
* `jmp` rule: cleared where each arm restores before the jump.
* Call rule (callee entry offset = caller's offset): not cleared where callers hold different amounts.
* Site equation (row 4): **not** cleared at depth >= 1. The source is at `sp0 - live bytes`, the machine at
  `sp0 + 4096*d + off`. All printed accepted sites are at depth >= 2.
Cost: `rawStackAlloc` 219 lines / 46 files, 157 non-test `← stackAlloc` lines, `stackSp -` 767 lines / 82 files.

Nothing to build a on: `StartShiftNoAlloc` (check `:22-38`, invariant `StateOk :124-134`, theorem `halts_move :325`)
refuses every `rawStackAlloc` and leaves memory unchanged; a shifted-buffer relation was only a typechecked statement,
never proved. Per-buffer shifts would reach pointer difference, comparison and casts across buffers, syscall pointer
arguments, hashed bytes, CPI contents and pointers spilled to memory. Under c no such relation is needed; the one
condition is that the cell starts at the model's own start.

**c. The compiled program keeps the source's pointer (recommended).**
`rawStackAlloc` is lowered to a real bump: load a cell, subtract the aligned size, store, return. The cell and the
buffers are in the unused upper part of the VM stack region: 64 frames of 4096, measured `maxDepth` at most 8, so
about 220 KB are free above the frames. Source and machine then have the **same addresses** in every frame, on
every path and in every loop.

**Condition: the VM maps that whole region writable for sBPF v3.** Checked, see "Answers" 1.

Where the model's sp starts: see "Answers" below. (An earlier text here gave 0x200001000 as the model's start. That
is the `SvmState` default and the ELF side's `r10`; an instruction of the model starts at `STACK_MEM_HI`.)

Unblocks:
* Row 3: gone. One invariant, `mem[cell] = source sp`, replaces the per-node `delta`/`retDelta`.
* Row 4: gone (no static site, no site equation).
* Row 7: gone; separation from spills and ABI scratch is by region.
* Buffers leave the 4096-byte frame.

Touches: `Lower.lean`; 19 files / 168 lines naming the frontier or site certificate; `LowerReachAlloc` (655) goes,
most site checking in `LowerStackAlloc` goes. The displaced Clock code (`LowerCursorDisplaced*`, 3,297 lines) goes
too: under c the Clock read is lowered as allocation plus syscall into the bump region. Its static slot is reused per
call and is not at the source's address, so keeping it would break "same addresses, nothing reused".
Program bytes and hashes change; a few CU per allocation.

Prerequisites and limits:
1. **`--certify` itself would start refusing.** It runs `validateTraceSpillSafe` (`CertifyDriver.lean:70`), whose
   read check rejects loads and stores through an unknown pointer. A buffer pointer loaded from the cell is
   unknown to it. `SpillSafe.lean` (and `SpillReachability` for the kernel path) needs a new value, "pointer into
   the allocation region, offset bounded". Must land with the lowering, not after.
   The same holds for the load and syscall facts of the replay path: they say "account memory" only
   (`BoundaryAddrsInAccountMem`) and need an "allocation region" class.
2. **A bound.** The machine must not run down into live frames: proved statically, see "Answers" 2.
3. Rows 1, 2, 5, 6, 8, 9 are untouched (helper-frame Clock stays refused).

## Decided (2026-12-25)

* **c**, with the model's stack pointer starting at 0x20003FFF8.
* **Allocation on a loop is refused**, with the message of "What a user loses"; the compiler's advice to outline the
  helper is corrected at the same time. No release per turn: "nothing is reused" is what keeps the design simple.
* **Counting the turns of a loop with a static bound** is the planned extension: lean-svm#258.

## The spike, riskiest first

Each step is one change of at most about 600 lines, on its own branch.

1. **`SpillSafe` accepts a pointer into the allocation region.** New value: the pointer read from the cell, and what
   is added to it, with its offset bounded. Loads, stores and syscall arguments through it pass; everything else
   through it is refused (into the cell, past the region). Fixture: a `@[noinline]` helper that allocates, called from
   two places, built with the lowering's intended code written by hand. Unknown until done: that the value survives
   being stored in a buffer and read back (CPI and PDA descriptor tables).
2. **The lowering with the cell.** `rawStackAlloc` becomes load, subtract, store; the entry writes the start value;
   no static slot, no `uninitZeroWords` for these buffers, no displaced Clock form (its proofs are
   deleted in a change of their own). Run under LiteSVM: the nine
   programs' tests. Source start moves to 0x20003FFF8 (`STACK_MEM_HI`).
3. **The byte bound as a `certify` gate, with the proof that the region is never left.** B(node) and H(helper) as in
   "Running out", the floor from `checkFrameLayout`, refusal of allocation on a loop with its message; theorem: in
   every state of the IR run, floor <= pointer <= start. `--certify` must run the frame-layout check.

Not in the spike: the kernel-proof chain (`LowerStackAlloc`, `LowerReachAlloc`, separating `r10` from the source
pointer), and the load and syscall facts' "allocation region" class. They follow, in the same pin as steps 1 to 3 or
before it, never mixed into the pin that is current now.

### Step 1, done (the trace check)

`SpillVal.regionPtr boxLo boxHi lo hi`, offsets = address minus the entry frame's `r10`; an empty box is the cell's
own value. It is a constructor of its own because the address does not depend on the call depth. Rules, all in
`SpillSafe.lean`, fixtures in `SpillSafeRegionTest.lean`:

- Only the cell's present value allocates, by a constant, and not below the deepest frame.
- The cell takes only what was just allocated from it (or its own value).
- A buffer is written only after the cell holds its start. Without this a callee is given the same bytes, and the
  caller keeps a stale value for them.

Proved: nothing new. The kernel path got a `Models` clause for `regionPtr` and the cases that keep it compiling; none
of its transfer rules produces one. Both write `0x200001000` for the entry `r10`, where the rest of the kernel path
uses `x.initStackSp`. The `callerBox` clause of `Models` still excludes a region pointer passed to a helper, and the
load and syscall facts still know account memory only. The cell has to be in the private region, no source access may
touch it, and `sbpfInitStackSp` has to be split into the source's start and `r10`.

The cell's value is part of the memo key, so a helper without pointer arguments is analysed once per distinct value.
Step 2 measures what that costs on Core.

## Paper test 1: `cpiExecTransferChecked` (`CPI.lean:56-80`), plus the PDA check

Governance has no PDA check in an out-of-line helper with two call sites; the only allocating helpers with two
call sites are this one and `slotNow`. `requirePdaMatches` (`DslPdaQueryCore.lean:105-123`) is inline.

Caller: `accs4 := alloc 32` (or `sbuf := alloc 104` with seed tables), passes pointers down. Helper:
`buf := alloc 344`; loads four words through `accs4Ptr`; stores pointers to `buf+40`, `buf+104`, `buf+328` into
`buf`; tests `signersPtr == 0`; calls `sol_invoke_signed_c`. `F` = start of the region.

* Today: source `buf = sp0 - 32 - 344`, machine `buf = r10(d) - 344`: site equation fails.
* a: needs `sp0-32 -> r10(d-1)-32`, `sp0-376 -> r10(d)-344`, applied to stored words, loads through `accs4Ptr` and
  syscall arguments; the second call reuses the machine slot while the source takes new addresses, so the map
  must drop dead buffers.
* c: both sides read the same cell: `accs4 = F-32`, `buf = F-376`; the second call continues from the same value
  on both sides. Stored pointers, the zero test and syscall arguments are equal. In `requirePdaMatches` the
  stored `buf+96` is equal too.

## Paper test 2: `slotNow`, two call sites, Clock

Each call does `alloc 40` in the helper and reads the slot. c: the cell goes down 40 per call on both sides and Clock
writes into that buffer. No static slot, no relation between two buffers. It remains refused by the discharge for
being in a helper frame (row 2), which c does not change.

## Answers (2026-12-25)

### 1. The VM

* The machine the theorem is stated over (`rawMachineStep?`) has no regions: memory is total, `call`/`exit` touch
  registers only, the one memory-free trap is division by zero. So the theorem cannot see an access fault. "The
  region is mapped" is trusted, today for the frames, under c for everything up to 0x200040000. So is that the eight
  cell bytes are zero when the program starts (`RuntimeInputContract.stackZero`): no certificate can show it.
* agave 4.3.2 / solana-sbpf 0.23.0 source, v3: one region of 64 x 4096 at 0x200000000, gap 0, `r10` + 4096 per
  call, zero-filled when returned to the pool.
* LiteSVM 0.18.2, v3, interpreter (this machine is aarch64; the x86_64 JIT was not run), hand-assembled program,
  all passed: whole region zero at start; written and read back; unaligned 8-byte access across a frame boundary;
  three nested calls see the old pattern in their new frames and leave it intact; `sol_memcpy_` and the Clock
  sysvar write there; second instruction of the same transaction, next transaction and a self-CPI all see zero, and
  the caller's bytes are intact after the CPI; depth 63 runs with `r10` = 0x200040000, depth 64 is refused; a
  store or load one byte outside either end faults; the zero scan does catch a dirty word.
  Probe: `probe/Gen.lean`, `probe/stack_region_tests.rs`.
* Floor = 0x200000000 + 4096 x (maxDepth + 1), with `maxDepth` from **`checkFrameLayout`** (ranks decrease along
  every call, maxDepth < 64). `checkCertCallDepths` only covers call nodes with ABI scratch; it is not the frame
  bound. `--certify` itself refuses a cyclic call graph or depth >= 64 (`checkCallGraph`).
* Self-recursion: a tail call becomes a loop (no frame); anything else is refused at lowering ("non-tail recursive
  call to Rec.down"). So every depth is static.

* Which check: both of those Bools are on the kernel/dump path. All 9 programs pass only `--certify`, so **the floor
  and the byte budget must be a `--certify` gate, in the same pin as the lowering**. Theorems: from
  `checkFrameLayout`, every depth reachable on the call graph is <= maxDepth (`reachNodesAtDepth_rank`,
  `call_edge_depth_le`, `SpillReachability.lean`); on the machine `frames.length <= 64` (`step_depth`). I did not
  trace the lemma tying a reachable machine state's frame count to `maxDepth`.

### 2. Running out: a static bound exists, and the certificate can carry it

Measured on the lowered IR of all 9 (all allocation sites have constant size; `probe/Bytes.lean`):
**no allocation, direct or through a call, lies on any loop.** Call graphs are acyclic. So the bound is a longest
path, with every returned callee added (nothing is released).

| program | worst bytes in one instruction | per handler (bytes) | maxDepth | room above floor |
|---|---|---|---|---|
| core | 2120 | TradeWithMatcher 2120, take-over 1480, trade 1464, DEX set-up 1072, claim-reward / withdraw / pot payouts 488, deposits 416, portfolio refresh / close-broken 160, the other 12 entries 40 | 7 | 229,376 |
| insurance | 960 | withdraw insurance / buffer 960, the two inits 848, deposit 656, request / cancel / forfeit / close receipt 40 | 5 | 237,568 |
| reward | 904 | start epoch 904, settle epoch 616, claim quote 488, submit bid 312, init 184 | 4 | 241,664 |
| governance | 848 | cast vote 848, unlock 488, lock 416, init realm 184, the other six 40 | 5 | 237,568 |
| incentives | 848 | the create paths 848, claim 616, init 184, veto / close / submit 40 | 5 | 237,568 |
| adapter | 320 | crank 320, init 184, record 40 | 4 | 241,664 |
| ewma | 320 | crank 320, init 184 | 4 | 241,664 |
| propamm | 40 | every op 40 | 5 | 237,568 |
| limit_book | 40 | every op 40 | 8 | 225,280 |

So room is at least 225,280 bytes and the largest use is 2120. Source sites to hoist: **0**.

The loops, by name, with what each cycle calls (all allocate 0). Core, 21 cycles: `stepLoop`,
`askLoop` and `topLoop` of Trade, TradeWithMatcher and TakeoverProgram (calling `stepOne` / `askOne` / `topOne` and
`nextCursor`); `loop₁` / `loop₂` of portfolio refresh and close-broken (`look` / `write`); `skipAccounts`,
`Query.findRun` (`pubkeyEq`), `PassedWalk.findId` / `countUsed` / `sumWords` / `zeroWords`, `OfferCall.findFree`,
`CPI.zeroWords`. Order book: `LimitBook.best` (`gate`, `score`, `bigger`) and `quoteEntry` (`answerRow`);
`PropAmm.quoteEntry` (`quoteOne`), `listed`, `searchDiscount`, `halfOf`.

The detector fires when it should: a scratch loop calling a `@[noinline]` helper with `stackAlloc 40`  prints `LOOP perIteration<=40 [LoopCtl.one 40]`.

Certificate (design, not written or proved): a number B(node) per node and a summary H(helper), with
B(successor) >= B(node) + own allocation + H(callee), H(f) >= B at every return, and H(entry) <= room. A loop passes
because nothing on it adds. The invariant is `sp >= top - (entry budget of the helper + B(node))`, the induction of
`reachable_frontier_inv` with <= in place of =. Then **no floor check in the model, no failure, no room premise
on any promise**: `rawStackAlloc` stays as it is. This replaces my earlier advice (a floor check in
`rawStackAlloc`). Cost: a program that allocates in a loop (through a helper) is refused by `certify`; none of the
9 does. lean-svm's examples were not measured.

### 3. Choice: 2, not release at return

The Lean semantics have no "helper return": release would need a scope in the source (option b) and would reuse
bytes. Under c (with the displaced Clock code gone) nothing is reused, so a fresh buffer reads zero in the model and on chain (region zero at the start
of each instruction, and both sides see the same writes). The zeroing of `stackAlloc` buffers
(`uninitZeroWords`, #203; not checked by the certifier, #253) is then no longer needed for them.

### 4. percolator-lean's proofs

`stackAlloc_ok`: 0. `stackSp`: 2 lines (`Core/Proofs/VaultPays.lean:48`, a room premise;
`Core/Proofs/WithdrawCollateral.lean:178`, the start value by `rfl`). `STACK_MEM_LO/HI`: 33 lines in 13 files, room
and ordering facts. Source: 1 `stackAlloc` (`Reward/Impl/Layout.lean:99`), the rest are in lean-svm.

### What c changes about the start

The model starts an instruction at `stackSp := STACK_MEM_HI` = 0x300000000 (`serializeTx`), which is the heap base:
today's model buffers are at addresses the VM does not map as stack. Choice: **redefine `STACK_MEM_HI` as
0x20003FFF8** and keep the cell in the word it names (the last word of the region, above every buffer). Then
`serializeTx` and every `stackSp = STACK_MEM_HI := rfl` stay as written. lean-svm has 1778 lines naming
`STACK_MEM_HI` (220 files), of which 24 (6 files) state its value and must change, plus the literal bound in
`SpillReachability.checkSpillProgWith`'s certificate. Percolator's facts (below the accounts, below 2^63, above
`STACK_MEM_LO` + a few hundred) should still hold; not compiled. Separately, and unchanged from before:
`sbpfInitStackSp` (331 lines, 29 files) serves as both the source's start and the machine's `r10`; those must be
separated. The cell is memory the model reads as 0 and the chain does not: the certificate must keep source accesses
off it.

Not checked: the Clock lowering as allocation plus syscall; the x86_64 JIT; that the lowering passes address the new scheme without other static-slot assumptions.

## lean-svm's own library and examples

`probe/Env.lean` over all 820 modules under `LeanSVM` and `Examples`: the only recursions that reach `stackAlloc` are
two in the differential-test harness (`Verify/DiffOracleVectors`), which runs the model in Lean and is never compiled
to sBPF. **No compiled loop of an example or of the SDK allocates.**

The scan follows references between compiled declarations, so it does not see a closure handed to a loop that was not
specialised for it. Therefore, by the types:

* Passed-account walks and offer calls take only `AccountSpec` (declared checks; there is no PDA check in it), `Query`
  (read once) and `Scalar` (pure) from the author. No author code runs a `SolanaM` program per account, so they cannot
  allocate per turn.
* The SDK loops that do take a program are `StepLoop.steps` (body), `StepLoop.scan` (step; step handlers pass the
  author's `Loop.body` to these), and the searches `findFirstSlotEarly`, `findAccountInTrail`, `arrayFindFirstFrom`
  (a `SolanaM Bool` predicate). Their only users in the tree are in `StepHandler`, which refers to nothing that allocates.
  So a user can put an allocation in any of these today, through an out-of-line helper.

### What a user loses

The SDK's `Verify.StepLoop.steps` takes any `SolanaM` body, and hand-written recursion is allowed. Measured on main:

| shape | `--certify` today | under c |
|---|---|---|
| loop calling a `@[noinline]` helper that does `stackAlloc` | passes | refused |
| `steps` calling a `@[noinline]` helper that pays with `tokenTransferChecked` | passes | refused |
| the transfer written in the loop body | refused at lowering ("hoist stackAlloc outside the loop or outline the helper") | refused |

So "pay each of several accounts in one instruction" through a helper stops certifying. (The kernel proof cannot
accept these today either, from reading and not run: the model's pointer moves each turn and the machine's frame
does not.) The advice in the
message above, to outline the helper, becomes wrong.

A user cannot hoist the buffer of an SDK call: `tokenTransferChecked` allocates 32 bytes and its helper 344 inside.
Ways out (chosen: refuse first, then 3):

1. **Release at the end of each turn, in the SDK loop only.** `steps` restores `stackSp` after the body, in the model
   and in the compiled code. This is expressible where "helper return" is not. It reopens reuse, so item 3's "a fresh
   buffer reads zero" no longer holds: both sides read the same old bytes, so the ELF relation is unaffected, but proofs
   can no longer assume a fresh buffer is zero and a pointer kept from an earlier turn aliases a later one. User code
   stays as written; hand-written recursion stays refused.
2. Scratch-taking variants of the SDK calls, the buffer allocated once before the loop.
3. Count the turns in the certificate. There is room: 376 bytes per transfer, 255 accounts, under 96 KB. The
   certificate has no notion of a turn count today.
4. Unroll a small fixed number of turns; no new feature, but no variable count.

A message for the refusal: "`<f>` takes stack bytes (through `<chain>`) on every turn of the loop in `<g>`. The bytes
are not given back before the instruction ends, so certify cannot bound them. Allocate before the loop and pass the
buffer in, or write a fixed number of turns without a loop."

## The frame bound

`RuntimeFrameSafety.reach_depth_bound` already says: with `checkFrameLayout`, every state the certified program reaches
is at depth <= `maxDepth`; `reach_stackPtr` says its pointer is `r10_entry + 4096 * depth`. `probe/Depth.lean` joins
them (checked, standard axioms). `ReplaySpills.check_sound` uses `reach_depth_bound` and weakens it to `< 64` in `FrameSafe`. This is on the IR side. On the machine side there is no theorem that every reachable
state has `frames.length <= maxDepth` (only <= 64, `step_depth`); the simulation (`BlocksSim`, `mixed_sim`) carries
`frames.length = depth` along the IR run. That is enough for c, whose buffer/frame disjointness is used inside that
simulation: `FrameAdmissible` (which now says `depth < 64`) would also carry `depth <= maxDepth`.

## `LeanSVM/Svm/Spec.lean`

Nothing needed. It imports nothing and has its own account-database model; it does not mention memory, the stack or
`serializeTx`.

## Step 2 measured (2026-12-25)

lean-svm main against this branch, percolator-lean `8b22ba20e`, both sides plain builds (peephole on, not the
certified bytes). The numbers are for the form with a pointer in the cell, not "bytes used". To build Core on this
branch the certify command in `Core/Impl/InitDex.lean` had to be removed in the scratch copy.

- **Compile and trace check:** all 9 programs and both fixtures compile and pass, on both sides.
- **Stories:** 156 of 156 pass on both sides, 48,550 records aligned, same results.
- **`--certify`:** refuses every program that allocates. The replay and its proofs expect `stackAddr`
  (`LowerTrace.lean:210`, `checkStackAllocNodeCert`), and the two writes at the entry make the first node differ.
- **Compute units,** change per instruction, with the steps of 1500 (address search on random keys) taken out:
  +6 to +25 for most operations; savings for some: Core op 23 -172, op 11 -138, op 15 -123, insurance ops 2 and 8
  -56, reward op 1 -80. Per cause, read off propamm's assembly: 3 instructions at the entry and 4 to 6 per
  allocation; the savings are the zero fill of helper frames, which buffers no longer need (zero stores to frames in
  Core's optimized IR: 746 before, 92 after).
- **ELF size:** Core 261,112 to 259,584; the others change by -520 to +904 bytes.
- **Time of the trace check** (interpreted, one run, machine loaded): Core 246 s to 253 s, governance 1.39 to
  1.63 s, incentives 2.27 to 2.74 s, the others within 7%. Lowering time within 17%.

## The proof part

The cell holds the number of bytes used, not the pointer: the VM zeroes the region, the entry writes nothing, and
an allocation is load, add, store, `TOP - used` with `TOP` the cell's address. The invariant is
`TOP - mem[cell] = source stackSp`, with the source's start moved to `TOP`. It needs a clause
`mem[cell] = 0` in `RuntimeInputContract`; `serializeMem` gives it (zero below `ACC_MEM_LO`, `World.lean:380`).

Riskiest first. Line counts for new or changed proofs are guesses.

1. **Nothing else writes the cell** (300 to 800 lines). The present condition on writes keeps them off the spills
   only, and the cell lies above the frames, so a write to it passes. Every store, syscall write and CPI needs the
   side condition. Try one store and one syscall first.
2. **The kernel-path spill check sees the optimized program** (`CertDump.lean:265`). The optimizer addresses the
   buffer off the value loaded before the allocation (`[v - 40]`), so the rule must cover that shape, not only the
   address it computes. Rules in `SpillReachability` (300 to 600 lines).
3. **The relation in `LowerABIEndToEnd`** (300 to 600 lines changed): the allocation cursor and its rebasing go,
   the invariant above goes through calls and syscalls. `wstatement` is editing this file.
4. **The replay rule** in `LowerTrace` and its node soundness (200 to 350 lines); `LowerStackAlloc` (2,380) loses
   sites, reservations, layout and frontier.
5. **Deletions**, 6,590 lines as they stand: `LowerReachAlloc` 655, `LowerReachStackAlloc` 386, `LowerReachClock`
   493, `ClockDischarge` 626, `LowerCursorDisplaced` 1,601, `LowerCursorDisplacedBranched` 1,465,
   `LowerCursorClockTs` 565, `LowerCursorCore`, `ABILift`, `Scratch`, `ScratchCompose` 294, `LowerClockRelocate`,
   `NoEscape`, `RegionSim` 337, `LowerDisplacedLayout` 56, `SourceSimExecClock` 112. Judged from headers and
   imports: not clean where `LowerCursorHeader`, `ReplaySyscall`, `CertKernel` and `LowerABIEndToEnd` import them.
   `wscale` is in `CertKernel` and `LowerReachAlloc`.

The out-slots of struct returns cannot live in the region: a source call allocates nothing. Proposed instead: tag
in `r0`, the one word in `r1`.

## The cell as one more private address (checked on paper, from the statements; nothing compiled)

With `STACK_MEM_HI = TOP` the cell is outside `backendPrivate`, so it is added to the region explicitly. The set
that protects it is not `lowerPrivate` but `Active` (what stores and syscalls leave alone), together with `D` (what
loads avoid): take `Active` and the cell, always.

Holds, for every statement other than the allocation's own:

- Stores, syscall writes and loads are discharged from the spill check through `spillWritable_disjoint_spills`.
  Add `a ∉ [TOP, TOP + 8)` to `spillRegionDisjointFromSpills` and the same theorem covers the cell. `inputPtr`,
  `callerBox`, `const`, the walk values and `regionPtr` (bound `bh ≤ regionTop` in `spillAccessOk`) are away from it
  already; `stackPtr` is once `spHi ≤ TOP`. `purePtrBox` is not: its `Models` clause only says `frameLo ≤ w` and
  `w + n ≤ 2^64`, and needs `w + n ≤ TOP`.
- `spillAccessOk_disjoint` asks for a set below `frameLo`; it takes the cell as a second case.

Fails at the allocation itself: `stmtAccessSafe` (`ProgramEndToEnd.lean:1534`) is asked of every IR statement, and
the allocation loads the cell (in `D`) and stores it (in `Active`). An exception by the shape of the statement would
also admit a user's store of that shape. So the allocation should be one IR statement, `alloc dst size`, which only
`stackAlloc` produces; the access condition is about spills only for it. The price is a case in the matches on
`Stmt` (85 lines that name `stackAddr`, in 35 files).

The optimizer leaves the "bytes used" form alone (fixture: the buffer is addressed as `[cell - used + k]`, nothing
folded into the loaded count).

### The premise

    /-- The loader gives each instruction a stack region of zeros. -/
    stackZero : ∀ a : UInt64, 0x200000000 ≤ a.toNat → a.toNat < 0x200040000 → s.mem a = 0

in `RuntimeInputContract`. `serializeMem` satisfies it (zero below `ACC_MEM_LO`); the VM was probed (also a second
instruction and a self-CPI).

## Step 3a: `alloc` as its own statement

`Stmt.alloc dst size` is the lowering of `stackAlloc`, and nothing else produces it. Meaning (`evalIRStmt`):
`total = mem[cell] + size; mem[cell] = total; dst = cell - total`. The emitted instructions are the five of step 2. A
spilled destination borrows `r1` through its own slot (`r5` may hold a value). `Validate` requires `0 <= size`, a
multiple of 8.

* The simulation is proved (`emitStmt_alloc_sound`, and the cases in `LowerProofs` and `ProgramRefinement`).
* It is not one of the stores (`stmtIsStore`): it also reads the cell, so the cell must be outside the dirty bytes, not
  only outside the live spills.
* The trace check has one rule: `top := top - size`, the frames are not reached, `dst` points
  into `[top, old top)`. Any other store to the cell's address is refused like a store to any constant address.
* The kernel-path spill analysis refuses `alloc`, and its checker refuses a whole program that has one.
* Every program that allocates is refused by `--certify` until the replay rule (3c).
* Still open: the loop refusal is in the lowering and twice in the trace check, not one check on the IR.

### The access check (lowering)

`stackEscapeAnalysis` sees each `alloc` buffer as one more slot below the frame, so offsets, syscall ranges and CPI and
slice descriptors are checked against the buffer's size in a plain build too. A buffer may leave its helper only as the
direct result, which carries its size to the caller (`EscSummary.retAlloc`). Still refused, because the caller could not
know the size: a pointer stored outside the frame, held in a returned buffer, returned in the error slot or inside a
larger value, or joined with a pointer that is no buffer.

## Step 3b: the model's stack and the cell

`STACK_MEM_HI = 0x20003FFF8`: the model's buffers are at the program's addresses, and the cell is outside the
backend-private region, so it is never dirty. `checkFrameLayout` allows one frame fewer, since the VM's last frame
ends on the cell.

`cellOf p` is the cell's eight bytes in a program that has an `alloc`, and nothing in one that has none.
It is asked for in two places: `stmtAccessSafe` (loads and stores), and `SyscallAdmissible` (writes of a host call).
`stmtAccessSafe.cell_kept` and `SyscallAdmissible.cell_kept` are what the relation to the source will use. A call does
not leave the cell as it was: the callee's `alloc`s stay. That the cell after a call is the cell before plus those
belongs to the soundness of the replay nodes (3c). `ReplaySpills` discharges both for programs with `alloc`; the kernel
path only for programs without.

A host call that reads the cell is not covered. No allocating program can have one today: `ReplaySyscall.check`, the
only discharge for them, admits `sol_log_64_` and the clock and rent sysvars, none of which reads a range the caller
names. A reading call admitted there must keep its range off the cell (the source reads 0 there, the program the count).

For 3c: a negative test with a store, a load and a host-call write aimed at the cell through a pointer that is no
buffer, each refused.

* With 3c: `--certify` also runs `checkFrameLayout` (frames at most 4096 bytes). The gate does not run it yet.
* The loop refusal is one check on the IR, `AllocBound.checkAllocBound`, run by every compile before the trace check.
* A `stackAlloc` pointer may now leave the helper that made it: nothing is given back.

## Calls without frame slots (after the cell)

A fallible helper's result and error go back in r0 (tag) and r1 (word); arguments six and seven of a call go in r6
and r7. Both rest on two facts about the VM, tested by `svm-runner/tests/call_registers.rs` at call depth 1 and 3:
a caller reads r1 after the callee's `exit`, and a callee reads its caller's r6 and r7 at entry. In solana-sbpf
0.23.0, the version inside the runner's LiteSVM:

- `interpreter.rs:138-145`: `push_frame` copies r6..r9 into the frame and changes none;
- `interpreter.rs:588-603`: `exit` puts back r10 and r6..r9 only;
- `jit.rs:1565-1600`: the call prologue stores r6..r9 and moves r10;
- `jit.rs:851-865`: `exit` counts the depth down and returns;
- `jit.rs:1164-1168`: the caller pops r10 and r6..r9.

LiteSVM runs the compiled code only on x86-64. The compiled cases were run once (2026-12-25) in an x86-64 build under
qemu-user 6.2, not on x86-64 hardware; a validator may run another solana-sbpf version.
