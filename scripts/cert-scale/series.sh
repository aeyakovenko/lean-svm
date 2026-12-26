#!/usr/bin/env bash
# `certify --kernel-proof` on the programs of `series.py`: CPU and wall time of the whole run
# and the largest resident size of one certificate module. `JOBS` (default 8) is passed as
# `--jobs`. Run from the repository root after `lake build lean-svm LeanSVM.Compiler.CertKernel`,
# e.g. `scripts/cert-scale/series.sh f4 p8`.
set -euo pipefail
out=.lake/build/cert-series
mkdir -p "$out"
python3 scripts/cert-scale/series.py "$out/Series.lean" 1 2 4 8 16 32
lake env lean -R "$out" -o "$out/Series.olean" "$out/Series.lean"
# An argument is a program name (`f4`, `p8`); a bare number means `fN`.
for n in "$@"; do
  case $n in f*|p*) ;; *) n=f$n ;; esac
  LEAN_PATH="$out" /usr/bin/time -f "$n user %Us sys %Ss wall %es" -o "$out/$n.time" \
    scripts/cert-scale/mem.sh cert-cache -- \
    lake env .lake/build/bin/lean-svm certify Series "Series.$n" --kernel-proof --jobs "${JOBS:-8}" \
    >"$out/$n.log" 2>&1 || echo "$n FAILED (see $out/$n.log)"
  cat "$out/$n.time"
  tail -1 "$out/$n.log"
done
