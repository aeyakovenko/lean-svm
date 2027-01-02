#!/usr/bin/env bash
# End-to-end check of `lean-svm certify` (lean-svm#173). Run from the repository root.
# With `--native` every `--kernel-proof` below is given it.
# At most PARALLEL programs run at a time. Another one starts beside a running one only with MIN_GB of memory available.
# A failure does not stop the others; the script fails at the end and names every program that failed.
#   1. `--kernel-proof` passes on a 480-byte ELF and fails on the same ELF with one bit flipped.
#      Programs without `.rodata` get `CertifiedElf`, the rest `ChainRefines`.
#      `--write-only` proves nothing and says so; `--written` proves its modules, and refuses a changed or added file.
#   2. Programs outside the supported class are refused.
#      `returnDataEntry` (`sol_set_return_data`), `log64Entry` (`sol_log_64_`), `logUnitsEntry`
#      (`sol_log_compute_units_`), `memInputEntry` and the entries after it (`sol_memset_`, `sol_memcpy_`,
#      `sol_memcmp_`), `sha256Entry`, `sha256PairEntry` (two slices)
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
PARALLEL="${PARALLEL:-3}"
MIN_GB="${MIN_GB:-40}"

# the native library is built here, once: the programs that run side by side find it built
lake build lean-svm ${native:+LeanSVM:shared} \
  LeanSVM.Verify.DslStoresTest LeanSVM.Verify.MeaningHelperTest LeanSVM.Verify.MeaningLoopTest LeanSVM.Svm.RealBytesChainProg \
  LeanSVM.Verify.MeaningArithTest LeanSVM.Verify.MeaningJoinTest LeanSVM.Verify.MeaningMemTest LeanSVM.Verify.MeaningRefusalTest LeanSVM.Verify.ReadBackSharingTest LeanSVM.Verify.RootReturnTest \
  LeanSVM.Svm.CertSyscallProg LeanSVM.Svm.CertCpiProg LeanSVM.Svm.CertPdaProg LeanSVM.Svm.CertScaleProg LeanSVM.Svm.ElfStepBridge Examples.Counter Examples.ShadowCert \
  Examples.ShadowCertMacro LeanSVM.Compiler.InputAddrTest LeanSVM.Verify.WalkKeepTest \
  LeanSVM.Verify.HandlerClosesTest LeanSVM.Verify.TransactionHandlerSignedTest LeanSVM.Verify.DslPassedTest \
  LeanSVM.Svm.CheckerWalkFixtures.Program Examples.MatcherTrade LeanSVM.Svm.CheckerPromiseFixtures.Program \
  LeanSVM.Svm.CheckerCreateFixtures.Program LeanSVM.Svm.CheckerPdaFixtures.Program LeanSVM.Verify.SignedEntryWithTest \
  LeanSVM.Verify.CreateTokenHandlerTest LeanSVM.Verify.OfferCallTest LeanSVM.Verify.OfferCallDirectTest \
  Examples.ClockReplay Examples.CertifySyscalls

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

# also after a failure below, no program is left running
trap wait EXIT
available_gb() { awk '/^MemAvailable:/ { print int($2 / 1048576) }' /proc/meminfo; }
# Run a check in the background, when there is room for it.
start() {
  local running
  while running="$(jobs -rp | wc -l)"
      [ "$running" -ge "$PARALLEL" ] || { [ "$running" -gt 0 ] && [ "$(available_gb)" -lt "$MIN_GB" ]; }; do
    sleep 1
  done
  "$@" </dev/null &
}
failed() { echo "FAIL: $1" | tee -a "$work/failed"; }

# The third argument is the theorem that must have been checked.
passes() { start certified "$@"; }
certified() {
  local log="$work/$2.log" begun=$SECONDS
  lake env "$bin" certify "$1" "$2" "${@:4}" --kernel-proof "${native[@]}" >"$log" 2>&1 || true
  if grep -q "kernel-proof PASS: LsvmKernelCert_[0-9a-f]*\.$3 " "$log"; then
    echo "$2: $3, $((SECONDS - begun)) s"
  else
    failed "$2 did not get $3 (see $log)"
  fi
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

# Written first, proved later.
written="$work/written"
status=0
lake env "$bin" certify "$mod" "$entry" --kernel-proof --write-only "$written" >"$work/write-only.log" 2>&1 || status=$?
if [ "$status" != 3 ] || ! tail -n1 "$work/write-only.log" | grep -q '^written, NOT proved: ' ||
    grep -q "kernel-proof PASS" "$work/write-only.log" || compgen -G "$written/*.olean" >/dev/null; then
  echo "FAIL: --write-only did not stop after the writing (see $work/write-only.log)"
  exit 1
fi
# The folder, the reason of the refusal
written_refused() {
  local log="$1.log"
  if lake env "$bin" certify "$mod" "$entry" --kernel-proof --written "$1" "${native[@]}" >"$log" 2>&1 ||
      ! grep -q "FAIL .*$2" "$log"; then
    echo "FAIL: $1 was not refused with '$2' (see $log)"
    exit 1
  fi
}
cp -r "$written" "$work/written-changed"
echo >>"$(compgen -G "$work/written-changed/*_base.lean")"
written_refused "$work/written-changed" "is not what this compiler writes"
cp -r "$written" "$work/written-added"
mkdir "$work/written-added/LeanSVM"
written_refused "$work/written-added" "does not belong to the certificate"
if lake env "$bin" certify "$mod" "$entry" --kernel-proof --write-only "$written" >"$work/write-twice.log" 2>&1 ||
    ! grep -q "FAIL .*takes a new folder" "$work/write-twice.log"; then
  echo "FAIL: --write-only took a folder that exists (see $work/write-twice.log)"
  exit 1
fi
lake env "$bin" certify "$mod" "$entry" --kernel-proof --written "$written" "${native[@]}" >"$work/written.log" 2>&1 || true
grep -q 'kernel-proof PASS: LsvmKernelCert_[0-9a-f]*\.certifiedElf_so ' "$work/written.log" || {
  echo "FAIL: the written certificate was not proved (see $work/written.log)"
  exit 1
}
echo "written first, proved later: OK"

sys=LeanSVM.Svm.CertSyscallProg
# Programs outside the supported class must fail, each for its own reason.
refused() { start refuses "$@"; }
refuses() {
  local module=$1 decl=$2 reason=$3 log="$work/$2.log"
  if timeout 900 lake env "$bin" certify "$module" "$decl" --kernel-proof "${native[@]}" >"$log" 2>&1; then
    failed "$decl was accepted"
  elif grep -q "$reason" "$log"; then
    echo "$decl refused: OK"
  else
    failed "$decl was not refused with '$reason' (see $log)"
  fi
}
passes "$sys" "$sys.returnDataEntry" certifiedElf_so
passes "$sys" "$sys.sha256Entry" certifiedElf_so
passes "$sys" "$sys.sha256PairEntry" certifiedElf_so
passes "$sys" "$sys.log64Entry" certifiedElf_so
passes "$sys" "$sys.logUnitsEntry" certifiedElf_so
# Memory filled, copied and compared: in the input, in stack buffers, in a helper, before the accounts are parsed, from
# a checked address, on one side of a branch, and beside the clock and a program address.
for d in memInputEntry memBufferEntry memHelperEntry memBeforeWalkEntry memCheckedEntry memBranchEntry memMixedEntry; do
  passes "$sys" "$sys.$d" certifiedElf_so
done
for d in copy compare units; do
  passes Examples.CertifySyscalls "Examples.CertifySyscalls.$d" certifiedElf_so
done
# A source or a length that the program has not bounded, and the stack cell as a source: `build --certify` accepts them.
# It refuses the targets itself; `SpillAllocTest` has them for this check.
for d in memcpyInputPointerEntry memcpyCellEntry memcmpInputPointerEntry memcmpInputLengthEntry; do
  refused "$sys" "$sys.$d" "statement .*syscall sol_mem"
done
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
# A call that hands on the accounts after the declared ones, unsigned and signed: loops up over a counted number of them.
passed=LeanSVM.Verify.DslPassedTest
passes "$passed" "$passed.unsignedEntry" certifiedElf_so
passes "$passed" "$passed.signedForward" certifiedElf_so
# `PassedWalk.Walk.entry`: a walk over the accounts after the declared ones. It makes no call.
walk=LeanSVM.Svm.CheckerWalkFixtures.Program
passes "$walk" "$walk.entry" certifiedElf_so
# `AskHandler.entry`: a program that asks another one and reads its answer, behind `CheckedDispatch.upTo`.
passes Examples.MatcherTrade Examples.MatcherTrade.entry certifiedElf_so
# Two instructions chosen by the first data byte; one transfers tokens that the program signs for.
promise=LeanSVM.Svm.CheckerPromiseFixtures.Program
passes "$promise" "$promise.entry" certifiedElf_so
# `Handler.createEntry`: a new record at an address derived from seeds.
create=LeanSVM.Svm.CheckerCreateFixtures.Program
passes "$create" "$create.entry" certifiedElf_so
# `Handler.entryPda`: the address is checked in front of the handler.
pda=LeanSVM.Svm.CheckerPdaFixtures.Program
passes "$pda" "$pda.giveEntry" certifiedElf_so
# `Handler.signedEntryWith`: a signed call that is only made under a condition.
with=LeanSVM.Verify.SignedEntryWithTest
passes "$with" "$with.storeBumpEntry" certifiedElf_so
# `Handler.createAccountEntry`: a new token account at an address derived from seeds.
token=LeanSVM.Verify.CreateTokenHandlerTest
passes "$token" "$token.initPoolEntry" certifiedElf_so
# `OfferCall`: an order that asks a program for each price, and one that reads the prices itself.
passes LeanSVM.Verify.OfferCallTest LeanSVM.Verify.OfferCall.Test.entry certifiedElf_so
passes LeanSVM.Verify.OfferCallDirectTest LeanSVM.Verify.OfferCall.DirectTest.entry certifiedElf_so
# `callEntry` passing four bytes of its own stack frame to the call: no lemma fits, and the certificate fails.
refused "$cpi" "$cpi.leakEntry" "is not shown to read only memory the program may show"
# A syscall that can be refused (`tailEntry`), the program's own failure with the same code, and a
# program that goes on after the syscall's error, which the machine does not.
ret=LeanSVM.Verify.MeaningRefusalTest
for d in "$ret.tailEntry" "$ret.failEntry"; do
  passes "$ret" "$d" certifiedElf_so
done
# Named accounts read after the walk over the remaining ones, with a stack buffer.
keep=LeanSVM.Verify.WalkKeepTest
passes "$keep" "$keep.keptEntry" certifiedElf_so
# Two and three accounts: the compiler writes the steps from one account to the next in place.
passes "$keep" "$keep.twoEntry" certifiedElf_so
passes "$keep" "$keep.threeEntry" certifiedElf_so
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

wait
if [ -e "$work/failed" ]; then
  cat "$work/failed"
  exit 1
fi
echo "all programs: OK"
