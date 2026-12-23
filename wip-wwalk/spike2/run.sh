# bash run.sh FULL|C   (C: one market, no loops)
D=$(cd "$(dirname "$0")" && pwd); W=/tmp/spike-c2; v=$1; mkdir -p $W/$v
(cd $D && python3 gen.py $v $W/$v) || exit 1
cd /home/ubuntu/lsvm-write-each; LP=$W/$v:$W/lib:$(lake env printenv LEAN_PATH)
T=$(lake env printenv LEAN_SYSROOT); export LEAN_SYSROOT=$T LD_LIBRARY_PATH=$T/lib/lean:$T/lib
s=$(date +%s); LEAN_PATH=$LP timeout 900 $T/bin/lean -R $W/$v $W/$v/CoreSpike.lean -o $W/$v/CoreSpike.olean > $W/$v/lean.log 2>&1 || { echo "$v LEAN FAIL"; grep -A12 error $W/$v/lean.log | head -60; exit 1; }
echo "$v elaborated $(( $(date +%s)-s ))s"; s=$(date +%s)
LEAN_PATH=$LP timeout 1500 .lake/build/bin/lean-svm build CoreSpike CoreSpike.entry -o $W/$v/entry.so --certify > $W/$v/entry.log 2>&1
echo "$v rc=$? $(( $(date +%s)-s ))s"; grep -E "compile error|refinement" $W/$v/entry.log | cut -c1-900
