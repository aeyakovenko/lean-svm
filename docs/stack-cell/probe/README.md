# Probes behind `../DESIGN.md`. Records, not part of any build.

* `Gen.lean` writes a hand-assembled sBPF v3 ELF: `lake env lean --run Gen.lean stack.so`.
* `stack_region_tests.rs` runs it under LiteSVM 0.18.2. Put it in `svm-runner/src` of a crate with the dependencies of
  lean-svm's or percolator-lean's `svm-runner`, add `mod stack_region_tests;`, then
  `STACK_SO=/path/to/stack.so cargo test --release stack_region -- --nocapture`.
* `Bytes.lean` prints, for a compiled entrypoint, the bytes `stackAlloc` takes per function and every loop that
  allocates. It imports `CertDump`, `ReturnDataDischarge`, `ClockDischarge` and `CertKernel` of lean-svm and runs from
  a checkout with the program's module built: `Bytes <Module> <Entry>`.
* `Env.lean` scans the compiled form (mono LCNF) of every module given for a recursion that calls something which
  allocates: `lake env lean --run Env.lean <Module>...`.
* `LoopCtl.lean` is its positive control and the four loop shapes of `../DESIGN.md` ("What a user loses").
* `Depth.lean` is the frame bound lemma: `lake env lean Depth.lean`.
* `stack_cell_spike_tests.rs` runs the ELF of `Examples/StackCellSpike.lean` under LiteSVM, the same way, with
  `SPIKE_SO=/path/to/spike.so`.
* `Ret2.lean` and `ret2_tests.rs` (`RET2_SO=...`): a caller reads what its callee left in `r0..r5`. It does, on
  LiteSVM 0.18.2 (solana-sbpf 0.23.0, interpreter, aarch64). The x86_64 JIT was not run; its source restores only
  `r6..r9` and `r10` after a call (`jit.rs`, `emit_internal_call`).
