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
for name in clockEntrypoint slotEntrypoint bufferEntrypoint; do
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
  # The spill check does not yet follow values through a stack buffer (lean-svm#266): the refusal is expected.
  if [[ $name == callerBoxSlotsShape ]]; then
    if lake env .lake/build/bin/lean-svm certify Examples.HelperWalkReplay "$decl" \
        --check-spill "$elf" >"$elf.spill.log" 2>&1; then
      echo "$name now passes --check-spill: remove it from the expected refusals" >&2
      exit 1
    fi
    grep -Fq "spill check failed" "$elf.spill.log"
    continue
  fi
  lake env .lake/build/bin/lean-svm certify Examples.HelperWalkReplay "$decl" \
    --check-spill "$elf" >"$elf.spill.log"
  grep -Fq "Whole-program spill frame check passed" "$elf.spill.log"
done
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
# Outlined call of `Math.mulDiv64Ceil` reusing the `SvmStep` scrutinee on the `ok` branch (lean-svm#225).
lake env .lake/build/bin/lean-svm build Examples.MulDivCeilReplay Examples.MulDivCeilReplay.out \
  -o build/muldiv64_ceil.so --certify
