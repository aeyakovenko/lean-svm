# What a human has to read

Lean's kernel checks every proof. Nobody has to read a proof, the compiler, its optimizers, its checkers or its
certificates. A kernel cannot check that a statement says what you want it to say, or that what it assumes about
Solana is true. That is the part for a human.

## Start here: what is proved about one program

[`LeanSVM/Svm/ElfStep.lean`](LeanSVM/Svm/ElfStep.lean), about 190 lines, statements only.

- `CertifiedElf so entry`: on every instruction, and whatever the called programs do, what the Lean program does with
  success the bytes of `so` do too, with the same account memory and the same calls; when the program refuses, the
  bytes do not succeed.
- `ElfStepSoundStatement` and its neighbours say what this carries over to the promises of a program (they are proved
  once, in [`ElfStepProof.lean`](LeanSVM/Svm/ElfStepProof.lean)): the ELF does nothing that the program does not do, and
  does all that it does.
- `elf_carries` ([`ElfCarries.lean`](LeanSVM/Svm/ElfCarries.lean)) says it for the words that promises use. Where
  `Reached`, `Later`, `InRow`, a step, an `Attempt` or `Deployed` is about the Lean program, the same word with the bytes
  run by the machine implies it, so a promise proved about the program holds of its `.so`, and a program's repository
  needs only the hash. A call that succeeds in the model succeeds on the bytes if the called programs see only the call
  and no account grew by more than 10240 bytes (which follows for a call that makes no calls). It is one theorem about
  words, not one statement per promise, and it says nothing about a sentence on the program's text or on a function
  inside it.

`lake exe lean-svm certify <Module> <Entry> --kernel-proof` writes a theorem `CertifiedElf` for the bytes of the `.so`
and has the Lean kernel check it. It does so also for programs that call other programs, within the limits under
"Not covered". `--certify` alone runs checks while compiling and states no theorem about the program.

## Then: what is assumed

The theorem speaks about a model. Each of these is trusted, not proved, and differentially tested at most.

| Assumption | Where it is said |
|---|---|
| The sBPF v3 machine runs the instructions as the model does | [`SBPF/RawDecoder.lean`](LeanSVM/SBPF/RawDecoder.lean), [`SBPF/IsaSemantics.lean`](LeanSVM/SBPF/IsaSemantics.lean), `RawMachineHalts` in [`SBPF/AssembleSound.lean`](LeanSVM/SBPF/AssembleSound.lean) |
| The loader maps the two segments, passes the input in `r1`, sets the first frame pointer | `elfText`, `elfRodata`, `elfInput` in `ElfStep.lean`; [`SBPF/ElfReadback.lean`](LeanSVM/SBPF/ElfReadback.lean) |
| The stack is all zero when an instruction starts, also a nested one (`stackAlloc` keeps a count in it) | `RuntimeInputContract.stackZero` in [`Compiler/RuntimeContractCore.lean`](LeanSVM/Compiler/RuntimeContractCore.lean); tested by `svm-runner/tests/stack_region.rs` |
| Accounts are serialized into the input as Agave does it, and written back as it does; a call checks each account against the record made then (place, key, first length), not against input bytes the program can overwrite; a program account is always the recorded one, whatever info is passed for it | `serializeTx`, `commitIx` in [`Verify/World.lean`](LeanSVM/Verify/World.lean) |
| Syscalls (logs, sysvars, hashes, return data) do what the model says | [`Runtime.lean`](LeanSVM/Runtime.lean), [`Compiler/SyscallSemantics.lean`](LeanSVM/Compiler/SyscallSemantics.lean) |
| A called program obeys the ownership, lamport and privilege rules, and sees the call, not the caller's memory | `SolanaFacts` in `ElfStep.lean`; [`Verify/CpiPolicyNested.lean`](LeanSVM/Verify/CpiPolicyNested.lean) |
| SPL Token and the System program call no further program that writes accounts of others | `SolanaFacts` in `ElfStep.lean`, `PinnedUnlinked` |
| A call to SPL Token passes as writable every account the instruction can change, also for amount 0 or a transfer to the same account | The model refuses the call otherwise; Solana runs some of these. "Accepted only if" sentences are about calls that pass them as writable |
| The program never stores into the data of an account that it may not change, not even the bytes that are already there | Not checked: the model runs such a store and compares at the end; Solana stops there. A theorem that an instruction succeeds, or fails with a given code, holds only for programs that do not; "if it succeeds, then" is unaffected |
| The runtime's checks at the end of an instruction (lengths, owners) pass | `accepted` in `ElfStep.lean`, [`Verify/EndAccepted.lean`](LeanSVM/Verify/EndAccepted.lean) |
| A transaction has at most 255 accounts and fits the input | `AgaveTxBounds` in [`Verify/CommitLift.lean`](LeanSVM/Verify/CommitLift.lean) |
| Another program's instruction changes only what `AgaveExternalIxStep` allows, token accounts as the token program does | [`Verify/MessageLayer.lean`](LeanSVM/Verify/MessageLayer.lean) |
| A history starts with no account of the program; time only moves forward; accounts without lamports are removed | `StartsNew`, `HistoryPath` in [`Verify/PromiseHistory.lean`](LeanSVM/Verify/PromiseHistory.lean) |
| Only the keys that the `Deployment` allows sign, and no one has a private key to a program address | `Deployment`, `ExtendedSignerOk` |

The model of those two programs also says this:

- burn: "Anyone can burn tokens whose owner is the incinerator or the System program. The token program asks for no
  signature and no permission."
- "A transfer of 0 lamports also succeeds from an account that belongs to another program."
- changing a token account's authority: "An instruction with extra bytes at the end is accepted too."

Where the sources say Agave without a version, they mean 4.3.2, the crates in `svm-runner/Cargo.lock`, with the
features active on mainnet on 2026-12-31: `syscall_parameter_address_restrictions`,
`virtual_address_space_adjustments`, `account_data_direct_mapping` and `replace_spl_token_with_p_token` on (p-token
replaced the old token program); `raise_cpi_nesting_limit_to_8` off.

A program's own theorems may assume more, and name it:

- `TokenProgramRule` ([`Verify/TokenRule.lean`](LeanSVM/Verify/TokenRule.lean)): a classic SPL token account changes
  only as the token program changes it. Read from `p-token@v1.0.0`, not proved from its bytecode. Token-2022 and SPL
  multisig are modelled only in part.
- `CalleeKeepsTokenRule` ([`Verify/CallTokens.lean`](LeanSVM/Verify/CallTokens.lean)): the same of a called program
  that nobody has described, with all that it calls.
- `AnswersIfRuns` ([`Verify/CalleeAnswers.lean`](LeanSVM/Verify/CalleeAnswers.lean)): if the deployed program would
  succeed on these accounts, the call succeeds. Compute budget and call depth are assumed to suffice.
- `Deployed` ([`Verify/CalleeDeployed.lean`](LeanSVM/Verify/CalleeDeployed.lean)): a given program is at a given
  address.

Where the model differs from the chain:

- Its memory is total, while on chain a load or store outside the mapped regions faults, a read past an account's
  `data_len` among them (SIMD-0460). A promise that something succeeds holds only for a program that reads inside the
  data (`dsl_bounded`, [`Verify/Simd0460.lean`](LeanSVM/Verify/Simd0460.lean)).
- After a successful call Solana clears the bytes behind `data_len` of an account that the program owns and passes
  writable. The model keeps them. It says something false about a hand-written program that stores there and reads
  after a call; nothing in the DSL does that (`lean-svm#237`).
- The model refuses some calls that Solana runs, and there the theorem's claim that the ELF cannot succeed does not
  hold: an account info that resizes an account which the caller hands to another owner in the same call; an
  account info that is not among the metas and says a length more than 10240 bytes over the recorded one; a called
  program that adds lamports to a program account passed writable. The DSL makes none of these calls
  (`lean-svm#267`).

A theorem with premises that nothing satisfies says nothing. Look for the witness that goes with a promise.

## Not covered

- `--kernel-proof` refuses programs with stack buffers that call anything but the log, clock, rent and compute-unit
  syscalls and, as follows, other programs. It certifies a call to another program only if the call's account infos lie
  in a stack buffer of the program, and a lemma tagged `calls_clear_lemma` shows what the
  call reads. A program with
  read-only data that calls other programs is not supported yet. Calls:
  see [#267](https://github.com/aeyakovenko/lean-svm/issues/267).
- `--kernel-proof` refuses a program that nests more than 32 calls. The buffers of `stackAlloc` start above the
  frames of 32 calls: one call of the program may take 126,968 bytes of them, and `certify` refuses a program that may
  take more.
- A program with `.rodata` gets the theorem `ChainRefines`
  ([`Svm/Chain.lean`](LeanSVM/Svm/Chain.lean)) in place of `CertifiedElf`.
- `--certify` runs its checks as native code and the kernel checks nothing about that one program.
- The read-bounds check (`--require-read-bounds`, and a status line of `certify`) is an additional check and no part of
  `CertifiedElf`. It refuses programs that hash, copy or compare memory, or derive an address, by a host call.
- A `build` without `--certify` also runs a peephole pass that nothing checks.
- Compute units, the size of the transaction, and whether the deployed bytes are these bytes and stay so (compare them, below).
- A program that overwrites the owner, lamports or data of a program account in its own input before a call and
  restores them afterwards: Solana shows the called program the original bytes, the model the overwritten ones
  (`lean-svm#267`).

### Reads at address zero ([#304](https://github.com/aeyakovenko/lean-svm/issues/304))

For the strict v3 emitter, an empty pool has no read-only segment. Otherwise the file maps
eight zero bytes, the pool and enough zeros to reach a multiple of eight bytes. The source
and raw machine use the invocation’s mapped length for SHA-256, Keccak and BLAKE3 slice
inputs starting at zero and for return data. An empty input needs no mapping. A nonempty
one must fit, and the 1024-byte return-data limit still applies. A hash result at zero
is refused. The error codes in the model abstract over loader and VM errors.

An image-free harness or `instrStart` has no such segment. Use `serializeTxWithRodata` with
the program’s own bytes. A linked callee needs its own `serializeCalleeWithRodata` wrapper.
The generic linked handler cannot infer a pool from a function, and the callee composition
obligation in `ChainCallee` remains. `StartIndependent` still requires agreement between
image-free and image-aware execution. A successful image-aware test supplies no certificate.

The model still uses total memory for other addresses. It does not generally enforce
read-only writes or prove that arbitrary writes preserve the segment prefix and padding.
It still refuses nonempty hash descriptor tables at zero and retains separate null checks
for secp, PDA and CPI. These local library checks say nothing about a live cluster.

## Go on only as far as you need

| Your question | Read |
|---|---|
| What is one step of a program on a chain? | `EntryStep` in [`Verify/Transaction.lean`](LeanSVM/Verify/Transaction.lean) |
| What may another program's instruction change? | `AgaveExternalIxStep` in [`Verify/MessageLayer.lean`](LeanSVM/Verify/MessageLayer.lean) |
| What is a call? | [`CPI.lean`](LeanSVM/CPI.lean) and `Runtime.lean` |
| Where is every module of the model? | [`LeanSVM/Svm/Spec/README.md`](LeanSVM/Svm/Spec/README.md) |

## How to check

```bash
LEAN_ABORT_ON_PANIC=1 lake build --wfail
# Axioms and statement hygiene: only propext, Classical.choice, Quot.sound.
# No proof uses bv_decide or native_decide, which trust the compiler.
python3 scripts/check_tactics.py
LEAN_ABORT_ON_PANIC=1 lake build --wfail LeanSVM.Verify.HygieneCheck LeanSVM.Svm.CheckerTest
# Replay the .olean files in the kernel (lake build does not check imported ones again), with every proof of a
# name that several modules have: leanchecker takes one per name.
./scripts/check-kernel.sh LeanSVM.Svm.CheckerDeclTest LeanSVM.Svm.CheckerTest LeanSVM.Verify.DslCheckedResultTest
# The theorem about the bytes of supported programs, and the programs it must refuse.
./scripts/check-certify-kernel.sh
./scripts/check-certify-examples.sh
./scripts/build-and-test.sh
```

To compare a deployed program with the source:

```bash
lake exe lean-svm build <Module> <Entry> -o program.so --certify
solana program dump -u mainnet-beta <PROGRAM_ID> mainnet.so
cmp program.so mainnet.so
```
