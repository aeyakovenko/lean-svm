#!/usr/bin/env bash
# Time and peak memory of `certify --kernel-proof` on the synthetic programs of `Scale.lean`
# (`sN`: one check and N stores; `bN`: N loads with early returns). Run from the repository root
# after `lake build lean-svm LeanSVM.Compiler.CertKernel`, e.g. `scripts/cert-scale/run.sh b4 b16`.
# `b64` is too deep for Lean's default recursion depth as a source module, hence the option
# below; the certificate itself is compiled with the defaults.
# `measure.lean <file>` elaborates a generated certificate command by command and prints time,
# peak memory and kernel time of each: `lake env lean --run scripts/cert-scale/measure.lean f.lean`.
set -euo pipefail
out=.lake/build/cert-scale
mkdir -p "$out"
cp scripts/cert-scale/Scale.lean "$out/"
lake env lean -D maxRecDepth=4000 -R "$out" -o "$out/Scale.olean" "$out/Scale.lean"
for p in "$@"; do
  LEAN_PATH="$out" /usr/bin/time -f "$p user %Us sys %Ss wall %es %MkB" -o "$out/$p.time" \
    lake env .lake/build/bin/lean-svm certify Scale "Scale.$p" --kernel-proof >"$out/$p.log" 2>&1 ||
    echo "$p FAILED (see $out/$p.log)"
  cat "$out/$p.time"
done
