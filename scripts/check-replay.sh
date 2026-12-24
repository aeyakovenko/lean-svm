#!/usr/bin/env bash
# Run after lake build. Exercise the compiler checks without needing a validator.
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
lake env .lake/build/bin/lean-svm certify Examples.Counter Examples.Counter.entrypoint --check-cursor build/counter.cert.so
# Takes a few seconds. Without the remembered join slot kinds it takes minutes.
timeout 60 lake env .lake/build/bin/lean-svm build Examples.BoolJoinReplay Examples.BoolJoinReplay.entrypoint \
  -o build/bool_join.so --certify
# A four-word struct returned by a load that cannot fail.
lake env .lake/build/bin/lean-svm build Examples.StructReturnReplay Examples.StructReturnReplay.entry \
  -o build/struct_return.so --certify
# `||` in `require`, and a record chosen by an `if`.
lake env .lake/build/bin/lean-svm build Examples.JoinConstantReplay Examples.JoinConstantReplay.entry \
  -o build/join_constant.so --certify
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
# A second occurrence of account 0 uses the eight-byte duplicate descriptor.
Path("build/twoaccounts.input").write_bytes(pack("<Q", 2) + image[8:-41] + bytes(8) + image[-41:])
# Account 0 with 24-byte data and an 80-byte instruction payload for parseIxOnly + ix.ptr loads.
slot24 = pack("<BBBBI32s32sQQ", 255, 0, 1, 0, 0, bytes([3]) * 32, owner, 1_000_000, 24)
ix80 = bytes(24) + pack("<QBB", 42, 0, 1) + bytes(14) + pack("<QQQ", 10, 500, 505) + bytes(8)
Path("build/ix80.input").write_bytes(pack("<Q", 1) + slot24 + bytes(24 + 10240 + 8) + pack("<Q", 80) + ix80 + owner)
# Two non-dup accounts (account 0 has attackMode = 7 at data[48]) + 80-byte ix for nextCursor write replay.
slot64 = pack("<BBBBI32s32sQQ", 255, 0, 1, 0, 0, bytes([3]) * 32, owner, 1_000_000, 64)
d0 = bytes(48) + bytes([7]) + bytes(15)
slot_extra = pack("<BBBBI32s32sQQ", 255, 0, 1, 0, 0, bytes([4]) * 32, owner, 1_000_000, 8)
Path("build/ix80_two.input").write_bytes(
    pack("<Q", 2) + slot64 + d0 + bytes(10240 + 8) + slot_extra + bytes(8 + 10240 + 8) +
    pack("<Q", 80) + ix80 + owner
)
# Matching ix[0..32] == acc1.key (bytes([4])*32) for pubkeyEqShapeEntrypoint positive/negative test.
ix80_match = bytes([4]) * 32 + ix80[32:]
Path("build/ix80_two_match.input").write_bytes(
    pack("<Q", 2) + slot64 + d0 + bytes(10240 + 8) + slot_extra + bytes(8 + 10240 + 8) +
    pack("<Q", 80) + ix80_match + owner
)
# Dynamic account-data offset payload (400B acc1, curIdx=1, count=2, U16 itemOff=260 > 255)
# for dynamicAccOffsetShapeEntrypoint ok/bad tag replay.
slot400 = pack("<BBBBI32s32sQQ", 255, 0, 1, 0, 0, bytes([4]) * 32, owner, 1_000_000, 400)
for name, tag in [("dyn_acc_ok", 23), ("dyn_acc_bad", 22)]:
    d1 = bytearray(400)
    d1[0:6] = pack("<HHH", 2, 8, 260)
    d1[260:262] = pack("<H", 2)
    d1[328:360] = bytes([4]) * 32
    d1[362] = tag
    d1[398:400] = pack("<H", 1)
    Path(f"build/{name}.input").write_bytes(
        pack("<Q", 2) + slot64 + d0 + bytes(10240 + 8) + slot400 + bytes(d1) + bytes(10240 + 8) +
        pack("<Q", 80) + ix80_match + owner
    )
# Individual negative fixtures for callerBoxShapeEntrypoint (ok1=101, ok2=102, ok3=103).
slot_bad1 = pack("<BBBBI32s32sQQ", 255, 0, 1, 0, 0, bytes([5]) * 32, owner, 1_000_000, 8)
slot_bad0 = pack("<BBBBI32s32sQQ", 255, 0, 1, 0, 0, bytes([6]) * 32, owner, 1_000_000, 64)
Path("build/callerbox_bad2.input").write_bytes(
    pack("<Q", 2) + slot64 + d0 + bytes(10240 + 8) + slot_bad1 + bytes(8 + 10240 + 8) +
    pack("<Q", 80) + ix80_match + owner
)
Path("build/callerbox_bad3.input").write_bytes(
    pack("<Q", 2) + slot_bad0 + d0 + bytes(10240 + 8) + slot_extra + bytes(8 + 10240 + 8) +
    pack("<Q", 80) + ix80_match + owner
)
# Fixtures for cleanPresShapeEntrypoint (0 = ok, 200 = dup acc1, 201 = bad owner, 203 = bad magic).
d0_magic = pack("<II", 0x4C525647, 0) + bytes(56)
d1_magic = pack("<II", 0x4C525647, 0)
d1_badmagic = pack("<II", 0xDEADBEEF, 0)
slot_badowner = pack("<BBBBI32s32sQQ", 255, 0, 1, 0, 0, bytes([4]) * 32, bytes([8]) * 32, 1_000_000, 8)
slot_dup0 = pack("<Q", 0)
Path("build/cleanpres_ok.input").write_bytes(
    pack("<Q", 2) + slot64 + d0_magic + bytes(10240 + 8) + slot_extra + d1_magic + bytes(10240 + 8) +
    pack("<Q", 80) + ix80_match + owner
)
Path("build/cleanpres_dup.input").write_bytes(
    pack("<Q", 2) + slot64 + d0_magic + bytes(10240 + 8) + slot_dup0 +
    pack("<Q", 80) + ix80_match + owner
)
Path("build/cleanpres_badowner.input").write_bytes(
    pack("<Q", 2) + slot64 + d0_magic + bytes(10240 + 8) + slot_badowner + d1_magic + bytes(10240 + 8) +
    pack("<Q", 80) + ix80_match + owner
)
Path("build/cleanpres_badmagic.input").write_bytes(
    pack("<Q", 2) + slot64 + d0_magic + bytes(10240 + 8) + slot_extra + d1_badmagic + bytes(10240 + 8) +
    pack("<Q", 80) + ix80_match + owner
)
# Fixtures for multiAccShapeEntrypoint (3 accounts: 0 = ok, 200 = dup acc2, 206 = mismatched tag).
slot_extra2 = pack("<BBBBI32s32sQQ", 255, 0, 1, 0, 0, bytes([5]) * 32, owner, 1_000_000, 8)
d2_badtag = pack("<II", 0x4C525647, 99)
Path("build/multiacc_ok.input").write_bytes(
    pack("<Q", 3) + slot64 + d0_magic + bytes(10240 + 8) + slot_extra + d1_magic + bytes(10240 + 8) +
    slot_extra2 + d1_magic + bytes(10240 + 8) + pack("<Q", 80) + ix80_match + owner
)
Path("build/multiacc_dup2.input").write_bytes(
    pack("<Q", 3) + slot64 + d0_magic + bytes(10240 + 8) + slot_extra + d1_magic + bytes(10240 + 8) +
    slot_dup0 + pack("<Q", 80) + ix80_match + owner
)
Path("build/multiacc_badpair.input").write_bytes(
    pack("<Q", 3) + slot64 + d0_magic + bytes(10240 + 8) + slot_extra + d1_magic + bytes(10240 + 8) +
    slot_extra2 + d2_badtag + bytes(10240 + 8) + pack("<Q", 80) + ix80_match + owner
)
Path("build/multiacc_badowner2.input").write_bytes(
    pack("<Q", 3) + slot64 + d0_magic + bytes(10240 + 8) + slot_extra + d1_magic + bytes(10240 + 8) +
    slot_badowner + d1_magic + bytes(10240 + 8) + pack("<Q", 80) + ix80_match + owner
)
Path("build/multiacc_badmagic2.input").write_bytes(
    pack("<Q", 3) + slot64 + d0_magic + bytes(10240 + 8) + slot_extra + d1_magic + bytes(10240 + 8) +
    slot_extra2 + d1_badmagic + bytes(10240 + 8) + pack("<Q", 80) + ix80_match + owner
)
slot64_badowner = pack("<BBBBI32s32sQQ", 255, 0, 1, 0, 0, bytes([3]) * 32, bytes([8]) * 32, 1_000_000, 64)
d0_badmagic = pack("<II", 0xDEADBEEF, 0) + bytes(56)
Path("build/multiacc_badowner0.input").write_bytes(
    pack("<Q", 3) + slot64_badowner + d0_magic + bytes(10240 + 8) + slot_extra + d1_magic + bytes(10240 + 8) +
    slot_extra2 + d1_magic + bytes(10240 + 8) + pack("<Q", 80) + ix80_match + owner
)
Path("build/multiacc_badmagic0.input").write_bytes(
    pack("<Q", 3) + slot64 + d0_badmagic + bytes(10240 + 8) + slot_extra + d1_magic + bytes(10240 + 8) +
    slot_extra2 + d1_magic + bytes(10240 + 8) + pack("<Q", 80) + ix80_match + owner
)
# Fixtures for zeroWordsWalkShapeEntrypoint (acc1 has 40B account data so acc1+96..127 is in-bounds data).
slot_extra40 = pack("<BBBBI32s32sQQ", 255, 0, 1, 0, 0, bytes([4]) * 32, owner, 1_000_000, 40)
d1_magic40 = d1_magic + bytes(32)
Path("build/zerowords_ok.input").write_bytes(
    pack("<Q", 3) + slot64 + d0_magic + bytes(10240 + 8) + slot_extra40 + d1_magic40 + bytes(10240 + 8) +
    slot_extra2 + d1_magic + bytes(10240 + 8) + pack("<Q", 80) + ix80_match + owner
)
Path("build/zerowords_dup2.input").write_bytes(
    pack("<Q", 3) + slot64 + d0_magic + bytes(10240 + 8) + slot_extra40 + d1_magic40 + bytes(10240 + 8) +
    slot_dup0 + pack("<Q", 80) + ix80_match + owner
)
Path("build/zerowords_badowner2.input").write_bytes(
    pack("<Q", 3) + slot64 + d0_magic + bytes(10240 + 8) + slot_extra40 + d1_magic40 + bytes(10240 + 8) +
    slot_badowner + d1_magic + bytes(10240 + 8) + pack("<Q", 80) + ix80_match + owner
)
Path("build/zerowords_badmagic2.input").write_bytes(
    pack("<Q", 3) + slot64 + d0_magic + bytes(10240 + 8) + slot_extra40 + d1_magic40 + bytes(10240 + 8) +
    slot_extra2 + d1_badmagic + bytes(10240 + 8) + pack("<Q", 80) + ix80_match + owner
)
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
# Unpacked and directly returned clock results, then an ordinary shared allocation.
check_helper() {
  local decl="Examples.ClockReplay.$1"
  local elf="build/$1.so"
  shift
  lake env .lake/build/bin/lean-svm build Examples.ClockReplay "$decl" -o "$elf" --certify
  for image in "$@"; do
    lake env .lake/build/bin/lean-svm certify Examples.ClockReplay "$decl" \
      --check-input "$elf" "build/$image.input" 1000 >"$elf.$image.log"
    grep -Fq "Program return code = 0." "$elf.$image.log"
  done
}
check_helper clockEntrypoint counter noaccounts
check_helper slotEntrypoint counter
check_helper bufferEntrypoint counter
# Once the deeper frame is actually entered, the allocation must still match its source pointer.
if lake env .lake/build/bin/lean-svm certify Examples.ClockReplay Examples.ClockReplay.bufferEntrypoint \
    --check-input build/bufferEntrypoint.so build/twoaccounts.input 1000 >build/buffer.reject.log 2>&1; then
  echo "Unexpected replay acceptance for a displaced ordinary allocation" >&2
  exit 1
fi
grep -Fq "input replay rejected" build/buffer.reject.log
# Compiled helper-walk shapes (#110 Stage 2G/2H):
# Shape A (entry -> fn_0_ loop helper), Shape B (entry -> fn_0_ loop -> fn_1_ step helper),
# and Shape B + post-walk clock/log syscalls.
check_walk() {
  local decl="Examples.HelperWalkReplay.$1"
  local elf="build/$1.so"
  local cursor="$2"
  shift 2
  lake env .lake/build/bin/lean-svm build Examples.HelperWalkReplay "$decl" -o "$elf" --certify
  lake env .lake/build/bin/lean-svm certify Examples.HelperWalkReplay "$decl" \
    --check-frame-layout "$elf" >"$elf.frame.log"
  lake env .lake/build/bin/lean-svm certify Examples.HelperWalkReplay "$decl" \
    --check-spill "$elf" >"$elf.spill.log"
  grep -Fq "Whole-program spill frame check passed" "$elf.spill.log"
  if [ "$cursor" = "cursor" ]; then
    lake env .lake/build/bin/lean-svm certify Examples.HelperWalkReplay "$decl" \
      --check-cursor "$elf" >"$elf.cursor.log"
  fi
  for image in "$@"; do
    lake env .lake/build/bin/lean-svm certify Examples.HelperWalkReplay "$decl" \
      --check-input "$elf" "build/$image.input" 1000 >"$elf.$image.log"
    grep -Fq "Program return code = 0." "$elf.$image.log"
  done
}
check_walk shapeADirectEntrypoint cursor counter twoaccounts noaccounts
check_walk shapeAEntrypoint cursor counter twoaccounts noaccounts
check_walk shapeBEntrypoint cursor counter twoaccounts noaccounts
check_walk shapeBClockEntrypoint nocursor counter twoaccounts noaccounts
check_walk parseIxReadEntrypoint nocursor ix80
check_walk parseIxNextAccWriteEntrypoint nocursor ix80_two
check_walk matcherShapeEntrypoint nocursor ix80_two
check_walk pubkeyEqShapeEntrypoint nocursor ix80_two_match
# Mismatching ix[0..32] != acc1.key must return non-zero (Err.invalidAccountData = 4 << 32).
lake env .lake/build/bin/lean-svm certify Examples.HelperWalkReplay \
  Examples.HelperWalkReplay.pubkeyEqShapeEntrypoint \
  --check-input build/pubkeyEqShapeEntrypoint.so build/ix80_two.input 1000 \
  >build/pubkeyEqShapeEntrypoint.mismatch.log
grep -Fq "Program return code = $((0x400000000))." build/pubkeyEqShapeEntrypoint.mismatch.log
check_walk dynamicAccOffsetShapeEntrypoint nocursor dyn_acc_ok
# Wrong tag at dynamic offset must return non-zero (Err.invalidAccountData = 4 << 32).
lake env .lake/build/bin/lean-svm certify Examples.HelperWalkReplay \
  Examples.HelperWalkReplay.dynamicAccOffsetShapeEntrypoint \
  --check-input build/dynamicAccOffsetShapeEntrypoint.so build/dyn_acc_bad.input 1000 \
  >build/dynamicAccOffsetShapeEntrypoint.bad.log
grep -Fq "Program return code = $((0x400000000))." build/dynamicAccOffsetShapeEntrypoint.bad.log
check_walk_neg() {
  local name="$1"
  local decl="Examples.HelperWalkReplay.$name"
  local elf="build/$name.so"
  shift
  for pair in "$@"; do
    local img="${pair%%:*}"
    local code="${pair##*:}"
    lake env .lake/build/bin/lean-svm certify Examples.HelperWalkReplay "$decl" \
      --check-input "$elf" "build/$img.input" 1000 >"build/$name.$img.log"
    grep -Fq "Program return code = $code." "build/$name.$img.log"
  done
}
check_walk callerBoxShapeEntrypoint nocursor ix80_two_match
# Test ok1 (101), ok2 (102), and ok3 (103) individually so removing any single check fails replay.
check_walk_neg callerBoxShapeEntrypoint ix80_two:101 callerbox_bad2:102 callerbox_bad3:103
check_walk cleanPresShapeEntrypoint nocursor cleanpres_ok
check_walk_neg cleanPresShapeEntrypoint cleanpres_dup:200 cleanpres_badowner:201 cleanpres_badmagic:203
check_walk multiAccShapeEntrypoint nocursor multiacc_ok
check_walk_neg multiAccShapeEntrypoint multiacc_dup2:200 multiacc_badpair:206
check_walk callerBoxSretShapeEntrypoint nocursor cleanpres_ok
check_walk_neg callerBoxSretShapeEntrypoint cleanpres_dup:200 cleanpres_badowner:201 cleanpres_badmagic:203
check_walk cleanHeaderSyscallShapeEntrypoint nocursor cleanpres_ok
check_walk_neg cleanHeaderSyscallShapeEntrypoint cleanpres_dup:200 cleanpres_badowner:201 cleanpres_badmagic:203
check_walk callerBoxSlotsShapeEntrypoint nocursor multiacc_ok
check_walk_neg callerBoxSlotsShapeEntrypoint multiacc_dup2:200 \
  multiacc_badowner0:201 multiacc_badmagic0:203 multiacc_badowner2:201 multiacc_badmagic2:203
check_walk dataWriteHelperWalkShapeEntrypoint nocursor multiacc_ok
check_walk_neg dataWriteHelperWalkShapeEntrypoint multiacc_dup2:200 \
  multiacc_badowner2:201 multiacc_badmagic2:203
check_walk zeroWordsWalkShapeEntrypoint nocursor zerowords_ok
check_walk_neg zeroWordsWalkShapeEntrypoint zerowords_dup2:200 \
  zerowords_badowner2:201 zerowords_badmagic2:203
# A record chosen by an `if` and used after it.
lake env .lake/build/bin/lean-svm build Examples.RecordJoinProgramReplay Examples.RecordJoinProgramReplay.entry \
  -o build/record_join.so --certify
