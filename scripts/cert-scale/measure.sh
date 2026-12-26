#!/usr/bin/env bash
# `measure.lean` over every module of one certificate directory (as `certify` leaves it, so
# that the imported modules are already compiled). The third argument is
# the directory of the program's own `.olean` (`.lake/build/cert-scale` or `cert-series`).
# Usage: measure.sh <dir> <out-file> <program-dir>.
set -euo pipefail
dir=$1
out=$2
prog=$3
: >"$out"
for f in "$dir"/*.lean; do
  echo "== $(basename "$f" .lean)" >>"$out"
  LEAN_PATH="$dir:$prog" lake env lean -D maxRecDepth=4000 --run scripts/cert-scale/measure.lean "$f" >>"$out" 2>&1
done
