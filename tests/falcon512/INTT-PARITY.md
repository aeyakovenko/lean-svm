# Inverse NTT source-level validation (issue #43)

Scope: PR #37 head cfa7ec14906b7ced3ad022f05ec13127862e9703. The reported issue concerns a different nested-recursion implementation. PR #37 uses explicitly parameterized gsInner / gsBlocks / inttLevels and a scratch buffer. This is not proof of compiler immunity.

Commands from repository root:

```sh
python3 tests/falcon512/intt_oracle.py
lake build
lake env lean --run tests/falcon512/InttParity.lean
```

A local Python transcription of the pure model and direct inverse oracle agreed on 38 polynomials / 19,456 coefficients (zero mismatches). The Lean file and its headroom proof are candidates pending actual kernel execution; Python does not check Lean elaboration or compiled sBPF. The existing PR's all-input NTT/spec equivalence and program/spec refinement remain open.

Release gate: independently compare the actual compiled program's coefficient output with the checked source model and retain exact compiler revision and artifact hashes. Signature verdict tests alone are not coefficient parity. Do not declare issue #43 false, close it, or promote the verifier to deployment-ready from these tests.
