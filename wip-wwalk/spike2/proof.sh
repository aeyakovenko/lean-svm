# bash proof.sh AskEq   (after run.sh FULL has built CoreSpike.olean)
D=$(cd "$(dirname "$0")" && pwd); W=/tmp/spike-c2; m=$1; cp $D/$m.lean $W/FULL/$m.lean
cd /home/ubuntu/lsvm-write-each; LP=$W/FULL:$W/lib:$(lake env printenv LEAN_PATH)
T=$(lake env printenv LEAN_SYSROOT); export LEAN_SYSROOT=$T LD_LIBRARY_PATH=$T/lib/lean:$T/lib
LEAN_PATH=$LP timeout 900 $T/bin/lean -R $W/FULL $W/FULL/$m.lean -o $W/FULL/$m.olean 2>&1 | head -${LINES_MAX:-60}
