# bash works.sh : check Op11Works.lean against the Op11Direct.olean that run.sh left in $W.
D=$(cd "$(dirname "$0")" && pwd); R=$(cd "$D/../.." && pwd); W=${W:-/tmp/op11}
cd $R
T=$(lake env printenv LEAN_SYSROOT); export LEAN_SYSROOT=$T LD_LIBRARY_PATH=$T/lib/lean:$T/lib
LEAN_PATH=$W/out:$W/lib:$(lake env printenv LEAN_PATH) timeout 900 nice $T/bin/lean -R $D $D/Op11Works.lean
