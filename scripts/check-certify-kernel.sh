#!/usr/bin/env bash
# End-to-end check of `lean-svm certify` (lean-svm#173). Run from the repository root.
#   1. `--kernel-proof` passes on a 480-byte ELF and fails on the same ELF with one bit flipped.
#   2. The `--dump-cert` output for each dynamic-pointer syscall compiles.
set -euo pipefail

lake build lean-svm LeanSVM.Compiler.FrontendDischarge LeanSVM.Svm.RealBytesChainProg \
  LeanSVM.Svm.CertSyscallProg

bin=.lake/build/bin/lean-svm
work=.lake/build/check-certify-kernel
rm -rf "$work"
mkdir -p "$work"

mod=LeanSVM.Svm.RealBytesChainProg
entry=$mod.helperCertFixtureEntry
lake env "$bin" build "$mod" "$entry" -o "$work/good.so" --certify >/dev/null
lake env "$bin" certify "$mod" "$entry" --so "$work/good.so" --kernel-proof

python3 -I - "$work/good.so" "$work/bad.so" <<'PY'
import sys
data = bytearray(open(sys.argv[1], 'rb').read())
data[200] ^= 1
open(sys.argv[2], 'wb').write(data)
PY
if lake env "$bin" certify "$mod" "$entry" --so "$work/bad.so" --kernel-proof >"$work/bad.log" 2>&1; then
  echo "FAIL: the flipped .so was accepted"
  exit 1
fi
grep -q "decide (fullCert.elfBytes = suppliedElf)" "$work/bad.log" || {
  echo "FAIL: the flipped .so was rejected for the wrong reason (see $work/bad.log)"
  exit 1
}
echo "flipped .so rejected by the kernel: OK"

sys=LeanSVM.Svm.CertSyscallProg
for name in returnDataEntry sha256Entry invokeEntry; do
  lake env "$bin" certify "$sys" "$sys.$name" --dump-cert "$work/$name.lean" "Cert_$name" >/dev/null
  lake env lean -R "$work" "$work/$name.lean" >/dev/null
  echo "certificate for $name compiles: OK"
done
