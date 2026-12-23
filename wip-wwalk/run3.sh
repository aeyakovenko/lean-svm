# bash run3.sh : builds, certifies and runs CoreSpike.lean (needs setup.sh once for the Percolator oleans)
R=$(cd $(dirname $0)/.. && pwd); W=/tmp/spike-c; mkdir -p $W/S; cp $R/wip-wwalk/CoreSpike.lean $W/S/
cd $R; LP=$W/S:$W/lib:$(lake env printenv LEAN_PATH)
T=$(lake env printenv LEAN_SYSROOT); export LEAN_SYSROOT=$T LD_LIBRARY_PATH=$T/lib/lean:$T/lib
s=$(date +%s); LEAN_PATH=$LP timeout 900 $T/bin/lean -R $W/S $W/S/CoreSpike.lean -o $W/S/CoreSpike.olean > $W/S/lean.log 2>&1 || { grep -A8 error $W/S/lean.log | head -30; exit 1; }
echo "elaborated $(( $(date +%s)-s ))s"; s=$(date +%s)
LEAN_PATH=$LP timeout 1500 .lake/build/bin/lean-svm build CoreSpike CoreSpike.entry -o $W/S/core.so --certify > $W/S/entry.log 2>&1
echo "rc=$? $(( $(date +%s)-s ))s"; grep -E "compile error|refinement" $W/S/entry.log | cut -c1-600
