#!/usr/bin/env bash
# `scripts/verify_gate.py` without file names checks every changed and every new Lean file of a repository.
set -euo pipefail
gate="$(cd "$(dirname "$0")" && pwd)/verify_gate.py"
repo=$(mktemp -d)
trap 'rm -rf "$repo"' EXIT
cd "$repo"
git init -q
for name in Changed Old Gone; do echo "theorem $name : True := trivial" > "$name.lean"; done
git add .
git -c user.name=test -c user.email=test@example.invalid commit -q -m start

# A deleted file is not read and not counted.
mv Gone.lean .git/gone
python3 -B "$gate" | grep -qxF 'VERIFY GATE PASSED (0 lean file(s) checked)' || { echo "FAIL: deleted file"; exit 1; }

# The gate must name exactly the files given.
expect() {
  local found
  found=$(python3 -B "$gate" | sed -n "s/^  - \(.*\):1: forbidden token 'sorry'$/\1/p" | sort || true)
  [ "$found" = "$(printf '%s\n' "$@" | sort)" ] || { echo "FAIL: expected $*, the gate found: $found"; exit 1; }
}
bad='theorem bad : False := sorry'
echo "$bad" > Changed.lean
expect Changed.lean
mkdir -p New/Deep
echo "$bad" > New/Deep/File.lean
expect Changed.lean New/Deep/File.lean
echo "$bad" > 'With space.lean'
expect Changed.lean New/Deep/File.lean 'With space.lean'
git mv Old.lean Renamed.lean
echo "$bad" > Renamed.lean
expect Changed.lean New/Deep/File.lean 'With space.lean' Renamed.lean
echo "verify_gate.py finds changed, new and renamed files: OK"
