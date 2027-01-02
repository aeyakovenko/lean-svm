#!/usr/bin/env bash
# Run after lake build. Certify the example programs and run the layout and spill checks, without a validator.
# What the compiled bytes do on the VM is tested in svm-runner/tests/helper_walk.rs.
set -euo pipefail
mkdir -p build
lake env .lake/build/bin/lean-svm build Examples.CompilerRegression \
  Examples.CompilerRegression.rentEntrypoint -o build/rent.so --certify
lake env .lake/build/bin/lean-svm certify Examples.CompilerRegression Examples.CompilerRegression.rentEntrypoint \
  --check-frame-layout build/rent.so
lake env .lake/build/bin/lean-svm certify Examples.CompilerRegression Examples.CompilerRegression.rentEntrypoint \
  --check-spill build/rent.so >build/rent.spill.log
grep -Fq "Whole-program spill frame check passed" build/rent.spill.log
lake env .lake/build/bin/lean-svm build Examples.Counter Examples.Counter.entrypoint -o build/counter.cert.so --certify
# A file that is not the compiler's output is refused.
python3 - <<'PY'
from pathlib import Path
elf = bytearray(Path("build/counter.cert.so").read_bytes())
elf[-1] ^= 1
Path("build/mismatch.so").write_bytes(elf)
PY
if lake env .lake/build/bin/lean-svm certify Examples.Counter Examples.Counter.entrypoint \
    --check-frame-layout build/mismatch.so >build/mismatch.log 2>&1; then
  echo "Unexpected acceptance of a modified ELF" >&2
  exit 1
fi
grep -Fq "differs from strict compiler output" build/mismatch.log
# Ordinary stack allocation and clock results.
lake env .lake/build/bin/lean-svm build Examples.CompilerRegression Examples.CompilerRegression.inlinedStackHelper \
  -o build/stack.so --certify
for name in clockEntrypoint slotEntrypoint bufferEntrypoint betweenEntrypoint; do
  lake env .lake/build/bin/lean-svm build Examples.ClockReplay "Examples.ClockReplay.$name" -o "build/$name.so" --certify
done
# Compiled helper-walk shapes (#110 Stage 2G/2H).
for name in shapeADirect shapeA shapeB shapeBClock parseIxRead parseIxNextAccWrite matcherShape pubkeyEqShape \
    dynamicAccOffsetShape callerBoxShape cleanPresShape multiAccShape callerBoxSretShape cleanHeaderSyscallShape \
    callerBoxSlotsShape dataWriteHelperWalkShape zeroWordsWalkShape; do
  decl="Examples.HelperWalkReplay.${name}Entrypoint"
  elf="build/${name}Entrypoint.so"
  lake env .lake/build/bin/lean-svm build Examples.HelperWalkReplay "$decl" -o "$elf" --certify
  lake env .lake/build/bin/lean-svm certify Examples.HelperWalkReplay "$decl" \
    --check-frame-layout "$elf" >"$elf.frame.log"
  lake env .lake/build/bin/lean-svm certify Examples.HelperWalkReplay "$decl" \
    --check-spill "$elf" >"$elf.spill.log"
  grep -Fq "Whole-program spill frame check passed" "$elf.spill.log"
done
# A store that overwrites half of a pointer in a stack buffer: the spill check must refuse the loaded pointer.
decl=Examples.HelperWalkReplay.callerBoxOverwrittenEntrypoint
elf=build/callerBoxOverwritten.so
lake env .lake/build/bin/lean-svm build Examples.HelperWalkReplay "$decl" -o "$elf" --certify
if lake env .lake/build/bin/lean-svm certify Examples.HelperWalkReplay "$decl" \
    --check-spill "$elf" >"$elf.spill.log" 2>&1; then
  echo "callerBoxOverwritten passed --check-spill" >&2
  exit 1
fi
grep -Fq "spill check failed" "$elf.spill.log"
# Takes a few seconds. Without the remembered join slot kinds it takes minutes.
timeout 60 lake env .lake/build/bin/lean-svm build Examples.BoolJoinReplay Examples.BoolJoinReplay.entrypoint \
  -o build/bool_join.so --certify
# A four-word struct returned by a load that cannot fail.
lake env .lake/build/bin/lean-svm build Examples.StructReturnReplay Examples.StructReturnReplay.entry \
  -o build/struct_return.so --certify
# `||` in `require`, and a record chosen by an `if`.
lake env .lake/build/bin/lean-svm build Examples.JoinConstantReplay Examples.JoinConstantReplay.entry \
  -o build/join_constant.so --certify
# A record chosen by an `if` and used after it.
lake env .lake/build/bin/lean-svm build Examples.RecordJoinProgramReplay Examples.RecordJoinProgramReplay.entry \
  -o build/record_join.so --certify
# A pair from `Scalar.ite`, and more steps after a branch that reads, or calls an out-of-line helper, on each side (lean-svm#244).
for name in offsetsEntry mayFailEntry callsEntry sameHelperEntry pairEntry; do
  lake env .lake/build/bin/lean-svm build Examples.CertifyBranchShapes "Examples.CertifyBranchShapes.$name" \
    -o "build/$name.so" --certify
done
# `--certify` does not check loads (lean-svm#273): it writes a program that loads through an unchecked address, and
# `--check-spill` refuses it and names the place.
for name in load uncheckedLoad; do
  lake env .lake/build/bin/lean-svm build LeanSVM.Compiler.InputAddrTest "LeanSVM.Compiler.InputAddrTest.$name" \
    -o "build/$name.so" --certify
done
lake env .lake/build/bin/lean-svm certify LeanSVM.Compiler.InputAddrTest LeanSVM.Compiler.InputAddrTest.load \
  --check-spill build/load.so >build/load.spill.log
grep -Fq "Whole-program spill frame check passed" build/load.spill.log
if lake env .lake/build/bin/lean-svm certify LeanSVM.Compiler.InputAddrTest \
    LeanSVM.Compiler.InputAddrTest.uncheckedLoad --check-spill build/uncheckedLoad.so >build/uncheckedLoad.log 2>&1; then
  echo "Unexpected acceptance of a load through an unchecked address" >&2
  exit 1
fi
grep -Fq "first refused in function" build/uncheckedLoad.log
# `sol_memcpy_`, `sol_memcmp_` and `sol_log_compute_units_`, and stack ranges that stay refused.
for name in copy compare units; do
  lake env .lake/build/bin/lean-svm build Examples.CertifySyscalls "Examples.CertifySyscalls.$name" \
    -o "build/syscall_$name.so" --certify
  lake env .lake/build/bin/lean-svm certify Examples.CertifySyscalls "Examples.CertifySyscalls.$name" \
    --check-spill "build/syscall_$name.so" >"build/syscall_$name.spill.log"
  grep -Fq "Whole-program spill frame check passed" "build/syscall_$name.spill.log"
done
for name in copyTooLong compareTooLong compareResultOutside; do
  if lake env .lake/build/bin/lean-svm build Examples.CertifySyscallsRefused "Examples.CertifySyscallsRefused.$name" \
      -o "build/$name.so" --certify >"build/$name.log" 2>&1; then
    echo "Unexpected acceptance of $name" >&2
    exit 1
  fi
  grep -Fq "not provably inside its stackAlloc buffer" "build/$name.log"
done
for name in copyToCell compareResultToCell copyToCellNoAlloc; do
  if lake env .lake/build/bin/lean-svm build Examples.CertifySyscallsRefused "Examples.CertifySyscallsRefused.$name" \
      -o "build/$name.so" --certify >"build/$name.log" 2>&1; then
    echo "Unexpected acceptance of $name" >&2
    exit 1
  fi
  grep -Fq "TraceSpillSafe violation" "build/$name.log"
done
# Read bounds of programs that copy, fill and compare memory (lean-svm#332).
for name in copyAndCompare copyTwoAccounts helperCopy; do
  lake env .lake/build/bin/lean-svm certify Examples.MemoryCallsReadBounds "Examples.MemoryCallsReadBounds.$name"     --require-read-bounds >"build/read_bounds_$name.log" 2>&1 || { cat "build/read_bounds_$name.log"; exit 1; }
  grep -Fq "read-bounds  : PASS" "build/read_bounds_$name.log"
done
for name in copyAndCompareShort helperCopyShort; do
  if lake env .lake/build/bin/lean-svm certify Examples.MemoryCallsReadBounds "Examples.MemoryCallsReadBounds.$name"       --require-read-bounds >"build/read_bounds_$name.log" 2>&1; then
    echo "Unexpected read-bounds acceptance of $name" >&2
    exit 1
  fi
  grep -Fq "read-bounds" "build/read_bounds_$name.log"
done
