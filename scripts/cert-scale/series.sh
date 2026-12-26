#!/usr/bin/env bash
# `certify --kernel-proof` on the programs of `series.py`: CPU and wall time of the whole run
# and the largest resident size of one certificate module. Run from the repository root after
# `JOBS` (default 8) is passed as `--jobs`. After
# `lake build lean-svm LeanSVM.Compiler.CertKernel`, e.g. `scripts/cert-scale/series.sh 4 8`.
set -euo pipefail
out=.lake/build/cert-series
mkdir -p "$out"
python3 scripts/cert-scale/series.py "$out/Series.lean" 2 4 8 16 32
lake env lean -R "$out" -o "$out/Series.olean" "$out/Series.lean"
for n in "$@"; do
  LEAN_PATH="$out" /usr/bin/time -f "f$n user %Us sys %Ss wall %es" -o "$out/f$n.time" \
    scripts/cert-scale/mem.sh cert-cache -- \
    lake env .lake/build/bin/lean-svm certify Series "Series.f$n" --kernel-proof --jobs "${JOBS:-8}" \
    >"$out/f$n.log" 2>&1 || echo "f$n FAILED (see $out/f$n.log)"
  cat "$out/f$n.time"
  tail -1 "$out/f$n.log"
done
