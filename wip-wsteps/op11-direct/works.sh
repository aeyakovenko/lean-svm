# bash works.sh : check the proofs against the Op11Direct.olean that run.sh left in $W.
D=$(cd "$(dirname "$0")" && pwd); R=$(cd "$D/../.." && pwd); W=${W:-/tmp/op11}
cd $R
T=$(lake env printenv LEAN_SYSROOT); export LEAN_SYSROOT=$T LD_LIBRARY_PATH=$T/lib/lean:$T/lib
export LEAN_PATH=$W/out:$W/lib:$(lake env printenv LEAN_PATH)
for m in Op11Works Op11Loops; do
  [ $m = ${FROM:-Op11Works} ] && go=1
  [ -n "$go" ] || continue
  timeout 900 nice $T/bin/lean -R $D $D/$m.lean -o $W/out/$m.olean || exit 1
done
