#!/usr/bin/env bash
# End-to-end check of `lean-svm certify` (lean-svm#173). Run from the repository root.
#   1. `--kernel-proof` passes on a 480-byte ELF and fails on the same ELF with one bit flipped.
#      Programs without stack buffers and `.rodata` get `CertifiedElf`, the rest `ChainRefines`.
#   2. Programs outside the supported class are refused.
#      `returnDataEntry` (`sol_set_return_data`), `log64Entry` (`sol_log_64_`), `sha256Entry` and `clockSlotAndTsEntry`
#      (`sol_get_clock_sysvar` into an entry-frame buffer) pass with no premise.
#      `clockHelperEntry` reads `Clock` in a helper frame and is refused.
#      `branches16Entry` (864 bytes) passes at Lean's default recursion depth.
#      `eightNoClock` (DSL handler, SDK account walk and key comparison, eight stores) passes with no symbolic run.
#      `Examples.Counter` is refused twice over. The spill read check rejects the loads through
#      the account-skipping loop's cursor (first `load.b1 [v25 + 0]`, then the instruction data
#      at `v25 + 8 + len`), and `svm_safe_exec` would also need a loop lemma that `certify` does
#      not generate.
#   3. Source modules written to mislead the certificate are refused (lean-svm#175):
#      `Examples.ShadowCert` shadows names, `Examples.ShadowCertMacro` rewrites the theorem.
#   4. A program with a refusing path (`sol_set_return_data` of 2000 bytes) gets `CertifiedElf` with no premise, from
#      its dumped certificate and the hand proof in `check-certify-kernel/Refusal.lean`.
#   5. The `--dump-cert` output for each dynamic-pointer syscall compiles without warnings.
#      So does the output for `clockSlotAndTsEntry` and `clockHelperEntry`, which read `Clock`
#      offsets 0 and 32 from the entry frame and from a helper frame.
set -euo pipefail

lake build lean-svm LeanSVM.Compiler.FrontendDischarge LeanSVM.Compiler.MeaningTcb \
  LeanSVM.Verify.DslStoresTest LeanSVM.Verify.MeaningHelperTest LeanSVM.Verify.MeaningLoopTest LeanSVM.Svm.RealBytesChainProg \
  LeanSVM.Verify.MeaningArithTest LeanSVM.Verify.MeaningMemTest LeanSVM.Verify.MeaningRefusalTest \
  LeanSVM.Svm.CertSyscallProg LeanSVM.Svm.CertScaleProg LeanSVM.Svm.ElfStepNoAlloc Examples.Counter Examples.ShadowCert \
  Examples.ShadowCertMacro

bin=.lake/build/bin/lean-svm
work=.lake/build/check-certify-kernel
rm -rf "$work"
mkdir -p "$work"

mod=LeanSVM.Svm.RealBytesChainProg
entry=$mod.helperCertFixtureEntry
lake env "$bin" build "$mod" "$entry" -o "$work/good.so" --certify >/dev/null
# The third argument is the theorem that must have been checked.
passes() {
  local log="$work/$2.log"
  lake env "$bin" certify "$1" "$2" "${@:4}" --kernel-proof | tee "$log"
  grep -q "kernel-proof PASS: LsvmKernelCert_[0-9a-f]*\.$3 " "$log" || {
    echo "FAIL: $2 did not get $3 (see $log)"
    exit 1
  }
}
passes "$mod" "$entry" certifiedElf_so --so "$work/good.so"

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
grep -q "decide (fullCert.elfBytes.data.toList = suppliedElf.data.toList)" "$work/bad.log" || {
  echo "FAIL: the flipped .so was rejected for the wrong reason (see $work/bad.log)"
  exit 1
}
echo "flipped .so rejected by the kernel: OK"

sys=LeanSVM.Svm.CertSyscallProg
# Programs outside the supported class must fail, each for its own reason.
refused() {
  local module=$1 decl=$2 reason=$3 log="$work/$2.log"
  if timeout 900 lake env "$bin" certify "$module" "$decl" --kernel-proof >"$log" 2>&1; then
    echo "FAIL: $decl was accepted"
    exit 1
  fi
  grep -q "$reason" "$log" || {
    echo "FAIL: $decl was not refused with '$reason' (see $log)"
    exit 1
  }
  echo "$decl refused: OK"
}
passes "$sys" "$sys.returnDataEntry" certifiedElf_so
passes "$sys" "$sys.sha256Entry" certifiedElf_so
passes "$sys" "$sys.log64Entry" certifiedElf_so
passes "$sys" "$sys.clockSlotAndTsEntry" chainRefines_so
scale=LeanSVM.Svm.CertScaleProg
passes "$scale" "$scale.branches16Entry" certifiedElf_so
# DSL layers, the SDK's account walk and key comparison, stores: the lowered code read back as a function.
dsl=LeanSVM.Verify.DslStoresTest
passes "$dsl" "$dsl.eightNoClock" certifiedElf_so
# Functions of the program's own that stay calls in compiled code.
own=LeanSVM.Verify.MeaningHelperTest
passes "$own" "$own.joinEntry" certifiedElf_so
# Functions that call themselves, one shape of counter each.
loop=LeanSVM.Verify.MeaningLoopTest
passes "$loop" "$loop.loopsEntry" certifiedElf_so
passes "$loop" "$loop.searchEntry" certifiedElf_so
# Types of arguments and results, arithmetic, then loads, stores and `Bool` operations.
# The older path must not be what passed.
arith=LeanSVM.Verify.MeaningArithTest
mem=LeanSVM.Verify.MeaningMemTest
for d in "$own.viewEntry" "$own.valueEntry" "$own.boolEntry" "$own.lambdaEntry" "$own.doneEntry" "$own.flagEntry" "$own.tellEntry" "$own.keyEntry" "$own.roundedEntry" "$own.quoteEntry" "$own.boolJoinEntry" "$arith.entry" "$mem.entry"; do
  passes "${d%.*}" "$d" certifiedElf_so
  if grep -q "read-back not available" "$work/$d.log"; then
    echo "FAIL: $d was not read back"
    exit 1
  fi
done
refused "$sys" "$sys.clockHelperEntry" "entry-frame Clock buffers only"
refused "$sys" "$sys.invokeEntry" "unsupported syscall"
# A syscall that can be refused (`tailEntry`), the program's own failure with the same code, and a
# program that goes on after the syscall's error, which the machine does not.
ret=LeanSVM.Verify.MeaningRefusalTest
for d in "$ret.tailEntry" "$ret.failEntry"; do
  passes "$ret" "$d" certifiedElf_so
  if grep -q "read-back not available" "$work/$d.log"; then
    echo "FAIL: $d was not read back"
    exit 1
  fi
done
refused "$ret" "$ret.catchEntry" "unsupported recovery from a hardware syscall error"
# A helper with a loop: the older path could not do it, so it must be read back.
passes "$mod" "$mod.miniMatcherEntry" certifiedElf_so
if grep -q "read-back not available" "$work/$mod.miniMatcherEntry.log"; then
  echo "FAIL: $mod.miniMatcherEntry was not read back"
  exit 1
fi
# Past the spill check since the walk rule; the certificate is still too large for Lean.
refused Examples.Counter Examples.Counter.entrypoint "Lean rejected"

# `lean-svm#175`: a 440-byte ELF adding 10, and the same ELF with byte 164 changed to add 11.
shadow=Examples.ShadowCert
lake env "$bin" build "$shadow" "$shadow.entry" -o "$work/shadow-good.so" --certify >/dev/null
lake env "$bin" certify "$shadow" "$shadow.entry" --so "$work/shadow-good.so" --kernel-proof \
  | tee "$work/shadow-good.log"
python3 -I - "$work/shadow-good.so" "$work/shadow-bad.so" <<'PY'
import hashlib, sys
data = bytearray(open(sys.argv[1], 'rb').read())
data[164] = 11
# The hash `Examples/ShadowCert.lean` forges. If codegen moves, update both.
want = '0f26f121d9fff902eb0c8b71a89e9ae409250711b3e677508620fb66aaeecfed'
assert hashlib.sha256(data).hexdigest() == want, 'the ShadowCert attack no longer matches the ELF'
open(sys.argv[2], 'wb').write(data)
PY
if lake env "$bin" certify "$shadow" "$shadow.entry" --so "$work/shadow-bad.so" --kernel-proof \
    >"$work/shadow-bad.log" 2>&1; then
  echo "FAIL: the changed .so was accepted under shadowed names"
  exit 1
fi
grep -q "decide (fullCert.elfBytes.data.toList = suppliedElf.data.toList)" "$work/shadow-bad.log" || {
  echo "FAIL: the changed .so was rejected for the wrong reason (see $work/shadow-bad.log)"
  exit 1
}
echo "changed .so rejected under shadowed names: OK"
# The driver's kernel check on its own: the certificate accepted above must be rejected as a
# statement about the changed bytes.
cert=$(sed -n 's/^certificate : //p' "$work/shadow-good.log")
mod_name=$(basename "$cert" .lean)
cat >"$work/statement.lean" <<EOF
import LeanSVM.Compiler.CertKernel
open Lean LeanSVM.Compiler.CertKernel
#eval show IO Unit from do
  initSearchPath (← findSysroot)
  searchPathRef.modify (["$(dirname "$cert")", ".lake/build/lib/lean"].map System.FilePath.mk ++ ·)
  let env ← importModules #[{ module := \`$mod_name }] {}
  for (file, want) in [("shadow-good.so", true), ("shadow-bad.so", false)] do
    let so ← IO.FS.readBinFile ("$work/" ++ file)
    let res := checkStatement env \`$mod_name.certifiedElf_so so \`$shadow.entry
    unless res.toOption.isSome == want do
      throw (IO.userError s!"checkStatement gave the wrong verdict for {file}")
EOF
lake env lean "$work/statement.lean"
echo "driver kernel check rejects the changed .so: OK"
refused Examples.ShadowCertMacro Examples.ShadowCertMacro.entry "the kernel rejects"

for name in returnDataEntry log64Entry sha256Entry invokeEntry clockSlotAndTsEntry clockHelperEntry; do
  lake env "$bin" certify "$sys" "$sys.$name" --dump-cert "$work/$name.lean" "Cert_$name" >/dev/null
  lake env lean -DwarningAsError=true -R "$work" "$work/$name.lean" >/dev/null
  echo "certificate for $name compiles: OK"
done

lake env "$bin" certify "$sys" "$sys.refusingReturnDataEntry" --dump-cert "$work/Cert_refusing.lean" Cert_refusing \
  >/dev/null
lake env lean -R "$work" "$work/Cert_refusing.lean" -o "$work/Cert_refusing.olean" >/dev/null
lake env sh -c "LEAN_PATH='$work':\$LEAN_PATH lean -DwarningAsError=true scripts/check-certify-kernel/Refusal.lean" \
  | tee "$work/refusal.log"
grep -qF "'certifiedElf_refusing' depends on axioms: [propext, Classical.choice, Quot.sound]" "$work/refusal.log" || {
  echo "FAIL: the refusing program did not get CertifiedElf"
  exit 1
}
echo "certifiedElf_refusing checked: OK"
