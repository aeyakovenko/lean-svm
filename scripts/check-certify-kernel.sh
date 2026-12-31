#!/usr/bin/env bash
# End-to-end check of `lean-svm certify` (lean-svm#173). Run from the repository root.
# With `--native` every `--kernel-proof` below is given it.
#   1. `--kernel-proof` passes on a 480-byte ELF and fails on the same ELF with one bit flipped.
#      Programs without `.rodata` get `CertifiedElf`, the rest `ChainRefines`.
#   2. Programs outside the supported class are refused.
#      `returnDataEntry` (`sol_set_return_data`), `log64Entry` (`sol_log_64_`), `sha256Entry`, `sha256PairEntry` (two slices)
#      and `clockSlotAndTsEntry` (`sol_get_clock_sysvar` into a stack buffer) pass with no premise, as does
#      `clockHelperEntry`, which reads `Clock` in a helper.
#      `branches16Entry` (864 bytes) passes at Lean's default recursion depth.
#      `joins20Entry` (more than sixteen join points in scope at once) passes.
#      `eightNoClock` (DSL handler, SDK account walk and key comparison, eight stores) passes.
#      `Examples.Counter` (a loop over the accounts) passes.
#   3. Source modules written to mislead the certificate are refused (lean-svm#175):
#      `Examples.ShadowCert` shadows names, `Examples.ShadowCertMacro` rewrites the theorem.
#   4. A program with a refusing path (`sol_set_return_data` of 2000 bytes) gets `CertifiedElf` with no premise.
#   5. The `--dump-cert` output for each dynamic-pointer syscall compiles without warnings.
#      So does the output for `clockSlotAndTsEntry` and `clockHelperEntry`, which read `Clock`
#      offsets 0 and 32 in the entry function and in a helper.
#   6. The joins of the parts of a check over a function's blocks take a list of 1000 (`cert-join-test.lean`).
set -euo pipefail

[[ $# -eq 0 || $* == --native ]] || { echo "usage: $0 [--native]" >&2; exit 2; }
native=("$@")

lake build lean-svm \
  LeanSVM.Verify.DslStoresTest LeanSVM.Verify.MeaningHelperTest LeanSVM.Verify.MeaningLoopTest LeanSVM.Svm.RealBytesChainProg \
  LeanSVM.Verify.MeaningArithTest LeanSVM.Verify.MeaningJoinTest LeanSVM.Verify.MeaningMemTest LeanSVM.Verify.MeaningRefusalTest LeanSVM.Verify.ReadBackSharingTest LeanSVM.Verify.RootReturnTest \
  LeanSVM.Svm.CertSyscallProg LeanSVM.Svm.CertCpiProg LeanSVM.Svm.CertPdaProg LeanSVM.Svm.CertScaleProg LeanSVM.Svm.ElfStepBridge Examples.Counter Examples.ShadowCert \
  Examples.ShadowCertMacro LeanSVM.Compiler.InputAddrTest LeanSVM.Verify.WalkKeepTest \
  LeanSVM.Verify.HandlerClosesTest LeanSVM.Verify.TransactionHandlerSignedTest Examples.ClockReplay

bin=.lake/build/bin/lean-svm
work=.lake/build/check-certify-kernel
rm -rf "$work"
mkdir -p "$work"

# The generator's joins over the blocks of a function, on a list longer than any program below has.
lake env lean --run scripts/cert-join-test.lean > "$work/join.lean"
lake env lean "$work/join.lean"

mod=LeanSVM.Svm.RealBytesChainProg
entry=$mod.helperCertFixtureEntry
lake env "$bin" build "$mod" "$entry" -o "$work/good.so" --certify >/dev/null
# The third argument is the theorem that must have been checked.
passes() {
  local log="$work/$2.log"
  lake env "$bin" certify "$1" "$2" "${@:4}" --kernel-proof "${native[@]}" | tee "$log"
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
# The comparison of the certificate's bytes with the supplied ones, and nothing else, is what is false.
rejected_bytes() {
  grep -A1 -x '  elfBytes.data.toList = suppliedElf.data.toList' "$1" | grep -qx 'is false'
}
if lake env "$bin" certify "$mod" "$entry" --so "$work/bad.so" --kernel-proof "${native[@]}" >"$work/bad.log" 2>&1; then
  echo "FAIL: the flipped .so was accepted"
  exit 1
fi
rejected_bytes "$work/bad.log" || {
  echo "FAIL: the flipped .so was rejected for the wrong reason (see $work/bad.log)"
  exit 1
}
echo "flipped .so rejected by the kernel: OK"

sys=LeanSVM.Svm.CertSyscallProg
# Programs outside the supported class must fail, each for its own reason.
refused() {
  local module=$1 decl=$2 reason=$3 log="$work/$2.log"
  if timeout 900 lake env "$bin" certify "$module" "$decl" --kernel-proof "${native[@]}" >"$log" 2>&1; then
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
passes "$sys" "$sys.sha256PairEntry" certifiedElf_so
passes "$sys" "$sys.log64Entry" certifiedElf_so
# A syscall that can be refused, on one side of a branch.
passes "$sys" "$sys.refusingReturnDataEntry" certifiedElf_so
passes "$sys" "$sys.clockSlotAndTsEntry" certifiedElf_so
# The two program-address calls, with the seed table in a stack buffer.
pda=LeanSVM.Svm.CertPdaProg
passes "$pda" "$pda.createEntry" certifiedElf_so
passes "$pda" "$pda.findEntry" certifiedElf_so
# The call in a helper, whose program id is its parameter.
passes "$pda" "$pda.helperEntry" certifiedElf_so
scale=LeanSVM.Svm.CertScaleProg
passes "$scale" "$scale.branches16Entry" certifiedElf_so
# More than sixteen join points in scope at once.
passes "$scale" "$scale.joins20Entry" certifiedElf_so
# DSL layers, the SDK's account walk and key comparison, stores: the lowered code read back as a function.
dsl=LeanSVM.Verify.DslStoresTest
passes "$dsl" "$dsl.eightNoClock" certifiedElf_so
# Functions of the program's own that stay calls in compiled code.
own=LeanSVM.Verify.MeaningHelperTest
passes "$own" "$own.joinEntry" certifiedElf_so
# The entry ignores its argument, so the helper is called from a copy without a source (lean-svm#269).
passes Examples.ClockReplay Examples.ClockReplay.slotEntrypoint certifiedElf_so
# Functions that call themselves, one shape of counter each.
loop=LeanSVM.Verify.MeaningLoopTest
passes "$loop" "$loop.loopsEntry" certifiedElf_so
passes "$loop" "$loop.searchEntry" certifiedElf_so
passes "$loop" "$loop.pairsEntry" certifiedElf_so
passes "$loop" "$loop.seekEntry" certifiedElf_so
passes "$loop" "$loop.manyWaysEntry" certifiedElf_so
refused "$loop" "$loop.seekZeroEntry" "FAIL .*which it fails with, is 0"
# Types of arguments and results, arithmetic, then loads, stores, `Bool` operations, logs and hashes.
arith=LeanSVM.Verify.MeaningArithTest
join=LeanSVM.Verify.MeaningJoinTest
mem=LeanSVM.Verify.MeaningMemTest
for d in "$own.viewEntry" "$own.valueEntry" "$own.boolEntry" "$own.lambdaEntry" "$own.doneEntry" "$own.flagEntry" "$own.tellEntry" "$own.keyEntry" "$own.roundedEntry" "$own.quoteEntry" "$own.boolJoinEntry" "$join.capEntry" "$join.ageEntry" "$join.noteEntry" "$join.bandEntry" "$join.leftEntry" "$join.choiceEntry" "$join.quotientEntry" "$join.zeroStrideEntry" "$join.codeJoinEntry" "$arith.entry" "$mem.entry" "$own.twoWaysEntry" "$own.logEntry" "$own.hashEntry"; do
  passes "${d%.*}" "$d" certifiedElf_so
done
passes "$sys" "$sys.clockHelperEntry" certifiedElf_so
# The same error refused in the entry function and in a function inlined into it.
root=LeanSVM.Verify.RootReturnTest
passes "$root" "$root.entry" certifiedElf_so
# A call to another program with one account and no `calls_clear` lemma.
refused "$sys" "$sys.invokeEntry" "is not shown to read only memory the program may show"
# A call with no account and no seed is, from the program's `calls_clear` lemma.
cpi=LeanSVM.Svm.CertCpiProg
passes "$cpi" "$cpi.callEntry" certifiedElf_so
# A call with an account that signs by a signer seed, every premise proved.
passes "$cpi" "$cpi.signedEntry" certifiedElf_so
# A DSL handler whose call is signed by the program: a token transfer out of its vault.
closes=LeanSVM.Verify.HandlerClosesTest
passes "$closes" "$closes.redeemEntry" certifiedElf_so
# The same with `Handler.signedEntry`: the address check gives the signer, and the call is declared next to the handler.
signed=LeanSVM.Verify.TransactionHandlerSignedTest
passes "$signed" "$signed.startEpochEntry" certifiedElf_so
# `Handler.signedClosesEntry`: a record is closed after the call.
passes "$signed" "$signed.lastEpochEntry" certifiedElf_so
# The same program passing four bytes of its own stack frame to the call: no lemma fits, and the certificate fails.
refused "$cpi" "$cpi.leakEntry" "is not shown to read only memory the program may show"
# A syscall that can be refused (`tailEntry`), the program's own failure with the same code, and a
# program that goes on after the syscall's error, which the machine does not.
ret=LeanSVM.Verify.MeaningRefusalTest
for d in "$ret.tailEntry" "$ret.failEntry"; do
  passes "$ret" "$d" certifiedElf_so
done
# Named accounts read after the walk over the remaining ones, with a stack buffer.
passes LeanSVM.Verify.WalkKeepTest LeanSVM.Verify.WalkKeepTest.keptEntry certifiedElf_so
refused "$ret" "$ret.catchEntry" "unsupported recovery from a hardware syscall error"
refused "$ret" "$ret.deepEntry" "the program nests more than 32 calls, the certifier supports 32"
# The Rent sysvar into the stack, and into the account data, where the certificate cannot show that it is accepted.
passes "$ret" "$ret.rentEntry" certifiedElf_so
refused "$ret" "$ret.rentRefusedEntry" "syscall pointer arguments are not ones the witness scans can prove"
for d in sha256InputPointerEntry sha256InputLengthEntry sha256OverwrittenEntry; do
  refused "$sys" "$sys.$d" "a .sol_sha256. call needs a constant count"
done
# A helper with a loop.
passes "$mod" "$mod.miniMatcherEntry" certifiedElf_so
# A whole program.
passes Examples.Counter Examples.Counter.entrypoint certifiedElf_so

# A load through an address read from data: with `inputAddr` it is certified, without it the checker refuses.
addr=LeanSVM.Compiler.InputAddrTest
passes "$addr" "$addr.load" certifiedElf_so
refused "$addr" "$addr.uncheckedLoad" "failed checkSpillProgFrame"

# `lean-svm#175`: a 440-byte ELF adding 10, and the same ELF with byte 164 changed to add 11.
shadow=Examples.ShadowCert
lake env "$bin" build "$shadow" "$shadow.entry" -o "$work/shadow-good.so" --certify >/dev/null
lake env "$bin" certify "$shadow" "$shadow.entry" --so "$work/shadow-good.so" --kernel-proof "${native[@]}" \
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
if lake env "$bin" certify "$shadow" "$shadow.entry" --so "$work/shadow-bad.so" --kernel-proof "${native[@]}" \
    >"$work/shadow-bad.log" 2>&1; then
  echo "FAIL: the changed .so was accepted under shadowed names"
  exit 1
fi
rejected_bytes "$work/shadow-bad.log" || {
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

for name in returnDataEntry log64Entry sha256Entry clockSlotAndTsEntry clockHelperEntry; do
  lake env "$bin" certify "$sys" "$sys.$name" --dump-cert "$work/$name.lean" "Cert_$name" >/dev/null
  lake env lean -DwarningAsError=true -R "$work" "$work/$name.lean" >/dev/null
  echo "certificate for $name compiles: OK"
done

