#!/usr/bin/env bash
set -euo pipefail

echo "=== 0. Every module that the tests compile is built by lake build ==="
python3 -B scripts/check_reach.py
python3 -B scripts/check_docs.py
python3 -B scripts/check_tactics.py
python3 -B -m unittest discover -s scripts -p test_flash_harness_v2.py

echo "=== 1. Build Lean 4 SDK, compiler, and formal proofs ==="
lake build

echo "=== 1a. Static proof-hygiene gate (verify_gate.py, lean-svm#130) ==="
./scripts/test-verify-gate.sh
python3 -B scripts/verify_gate.py \
  LeanSVM/Svm/Checker.lean \
  LeanSVM/Svm/CheckerDeclTest.lean \
  LeanSVM/Svm/CheckerTest.lean \
  LeanSVM/Verify/DslCheckedResultTest.lean

echo "=== 1b. Independent Lean 4 kernel replay (leanchecker --fresh, lean-svm#130) ==="
./scripts/test-check-copies.sh
./scripts/check-kernel.sh \
  LeanSVM.Svm.CheckerDeclTest \
  LeanSVM.Svm.CheckerTest \
  LeanSVM.Verify.DslCheckedResultTest

echo "=== 2. Compile all 8 Lean 4 programs directly to Solana sBPF ELF64 (.so) ==="
mkdir -p build
lake exe lean-svm build Examples.Noop         Examples.Noop.entrypoint         -o build/noop.so
lake exe lean-svm build Examples.Counter      Examples.Counter.entrypoint      -o build/counter.so
lake exe lean-svm build Examples.Vault        Examples.Vault.entrypoint        -o build/vault.so
lake exe lean-svm build Examples.HashCheck    Examples.HashCheck.entrypoint    -o build/hashcheck.so
lake exe lean-svm build Examples.Amm          Examples.Amm.entrypoint          -o build/amm.so
lake exe lean-svm build Examples.Lending      Examples.Lending.entrypoint      -o build/lending.so
lake exe lean-svm build Examples.DutchAuction Examples.DutchAuction.entrypoint -o build/dutch_auction.so
lake exe lean-svm build Examples.BondingCurve Examples.BondingCurve.entrypoint -o build/bonding_curve.so
lake exe lean-svm build Examples.CompilerRegression Examples.CompilerRegression.entrypoint -o build/compiler_regression.so
./scripts/check-certify-examples.sh
lake exe lean-svm build Examples.CompilerRegression Examples.CompilerRegression.keccak256Entry -o build/keccak256.so --certify
lake exe lean-svm build Examples.PdaReturnData Examples.PdaReturnData.entrypoint -o build/pda_return_data.so --certify
lake exe lean-svm build LeanSVM.Verify.DslCheckedResultTest LeanSVM.Verify.DslCheckedResultTest.depositEntry -o build/dsl_deposit.so --certify
lake exe lean-svm build Examples.VaultWithdraw Examples.VaultWithdraw.entry -o build/dsl_transfer.so --certify
lake exe lean-svm build LeanSVM.Svm.CheckerCloseFixtures.Program LeanSVM.Svm.CheckerCloseFixtures.Program.closeEntry -o build/dsl_close.so --certify

echo "=== 2a. Generate deterministic LeanSVM.Keccak256 parity vectors (0..=1029) ==="
lake env lean --run scripts/gen_keccak_vectors.lean > build/keccak_vectors.txt

echo "=== 2b. Verify bit-for-bit reproducible compiler builds (independent invocations) ==="
REPRO_DIR=$(mktemp -d)
trap 'rm -rf "$REPRO_DIR"' EXIT
for pair in "Examples.Counter:Examples.Counter.entrypoint:counter.so:" \
            "Examples.Amm:Examples.Amm.entrypoint:amm.so:" \
            "Examples.CompilerRegression:Examples.CompilerRegression.entrypoint:compiler_regression.so:" \
            "Examples.CompilerRegression:Examples.CompilerRegression.keccak256Entry:keccak256.so:--certify" \
            "Examples.CompilerRegression:Examples.CompilerRegression.rentEntrypoint:rent.so:--certify"; do
  IFS=':' read -r mod entry outf extra_flag <<< "$pair"
  if [ -n "$extra_flag" ]; then
    lake exe lean-svm build "$mod" "$entry" -o "$REPRO_DIR/$outf" "$extra_flag" >/dev/null
  else
    lake exe lean-svm build "$mod" "$entry" -o "$REPRO_DIR/$outf" >/dev/null
  fi
  cmp -s "build/$outf" "$REPRO_DIR/$outf" || {
    echo "FAIL: non-deterministic compiler output for $outf!" >&2
    exit 1
  }
  sha=$(sha256sum "build/$outf" | awk '{print $1}')
  echo "  [REPRO OK] build/$outf  sha256=$sha"
done

echo "=== 2c. lean-svm#89 fast-path scaling regression (early-stop runners, linear assemble/verify) ==="
lake env lean --run scripts/perf89_scaling.lean

echo "=== 3. Compile hand-rolled #![no_std] Rust baselines (if Solana platform-tools installed) ==="
SOLANA_TOOLS="${SOLANA_TOOLS:-$HOME/.cache/solana/v1.58/platform-tools}"
if [ -x "$SOLANA_TOOLS/rust/bin/rustc" ]; then
  mkdir -p build/rust
  for name in noop counter vault dutch_auction; do
    dir="benchmarks/rust-${name//_/-}"
    "$SOLANA_TOOLS/rust/bin/rustc" \
      --crate-type cdylib --target sbpf-solana-solana \
      -C opt-level=3 -C lto=fat -C panic=abort -C strip=symbols \
      -C linker="$SOLANA_TOOLS/llvm/bin/ld.lld" \
      -C link-arg=--Bdynamic -C link-arg=-shared -C link-arg=--entry=entrypoint \
      -C link-arg=--no-rosegment -C link-arg=-z -C link-arg=notext \
      "$dir/src/lib.rs" -o "build/rust/rust_${name}.so"
  done
fi

echo "=== 4. Execute all sBPF v3 programs & benchmarks on real LiteSVM 0.18 (Agave 4.x) ==="
cargo run --manifest-path svm-runner/Cargo.toml --release
