#!/usr/bin/env bash
# Run after lake build. Exercise the compiler checks without needing a validator.
set -euo pipefail
mkdir -p build
lake env .lake/build/bin/lean-svm build Examples.CompilerRegression \
  Examples.CompilerRegression.rentEntrypoint -o build/rent.so --certify
lake env .lake/build/bin/lean-svm certify Examples.CompilerRegression Examples.CompilerRegression.rentEntrypoint \
  --check-frame-layout build/rent.so
lake env .lake/build/bin/lean-svm build Examples.Counter Examples.Counter.entrypoint -o build/counter.cert.so --certify
lake env .lake/build/bin/lean-svm certify Examples.Counter Examples.Counter.entrypoint --check-cursor build/counter.cert.so
# A writable eight-byte counter and a one-byte increment instruction.
python3 - <<'PYINPUT'
from pathlib import Path
from struct import pack
owner = bytes([9]) * 32
slot = pack("<BBBBI32s32sQQ", 255, 0, 1, 0, 0, bytes([3]) * 32, owner, 1_000_000, 8)
for name, count in [("counter", 99), ("overflow", 2**64 - 1)]:
    image = pack("<Q", 1) + slot + pack("<Q", count) + bytes(10240 + 8) + pack("<QB", 1, 1) + owner
    Path(f"build/{name}.input").write_bytes(image)
Path("build/truncated.input").write_bytes(image[:-1])
Path("build/noaccounts.input").write_bytes(pack("<QQ", 0, 0) + owner)
elf = bytearray(Path("build/counter.cert.so").read_bytes())
elf[-1] ^= 1
Path("build/mismatch.so").write_bytes(elf)
PYINPUT
counter_replay() {
  lake env .lake/build/bin/lean-svm certify Examples.Counter Examples.Counter.entrypoint \
    --check-input "${3:-build/counter.cert.so}" "build/$1.input" "$2"
}
counter_replay counter 1000 >build/counter.input.log
grep -Fq "Program return code = 0." build/counter.input.log
counter_replay overflow 1000 >build/overflow.input.log
grep -Fq "Program return code = $((0x1800000000))." build/overflow.input.log
reject_replay() {
  if counter_replay "$1" "$2" >build/counter.reject.log 2>&1; then
    echo "Unexpected replay acceptance for $1 with $2 steps" >&2
    exit 1
  fi
  grep -Fq "input replay rejected" build/counter.reject.log
}
reject_replay counter 1
reject_replay truncated 1000
if counter_replay counter 1000 build/mismatch.so >build/mismatch.log 2>&1; then
  echo "Unexpected replay acceptance for a modified ELF" >&2
  exit 1
fi
grep -Fq "differs from strict compiler output" build/mismatch.log
if lake env .lake/build/bin/lean-svm certify Examples.CompilerRegression Examples.CompilerRegression.rentEntrypoint \
    --check-cursor build/rent.so >build/rent.cursor.log 2>&1; then
  echo "Unexpected cursor acceptance for a stack-allocating program" >&2
  exit 1
fi
grep -Fq "rejected the allocation-free bundle" build/rent.cursor.log
# Exercise ordinary stack allocation and a fixed-size sysvar output.
stack=Examples.CompilerRegression.inlinedStackHelper
lake env .lake/build/bin/lean-svm build Examples.CompilerRegression "$stack" -o build/stack.so --certify
lake env .lake/build/bin/lean-svm certify Examples.CompilerRegression "$stack" \
  --check-input build/stack.so build/counter.input 1000 >build/stack.input.log
grep -Fq "Program return code = 0." build/stack.input.log
lake env .lake/build/bin/lean-svm certify Examples.CompilerRegression Examples.CompilerRegression.rentEntrypoint \
  --check-input build/rent.so build/counter.input 1000 >build/rent.input.log
grep -Fq "Program return code = 0." build/rent.input.log
# A helper whose entire frame is a clock buffer can be called from either depth.
clock=Examples.ClockReplay.clockEntrypoint
lake env .lake/build/bin/lean-svm build Examples.ClockReplay "$clock" -o build/clock.so --certify
for image in counter noaccounts; do
  lake env .lake/build/bin/lean-svm certify Examples.ClockReplay "$clock" \
    --check-input build/clock.so "build/$image.input" 1000 >"build/$image.clock.log"
  grep -Fq "Program return code = 0." "build/$image.clock.log"
done
