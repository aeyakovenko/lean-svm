# bash run.sh [check|proof|certify] : build the two Op 23 files of the Percolator worktree against this lean-svm and
# (certify) compile Percolator.Core.Impl.TradeWithMatcher.entry with --certify.
D=$(cd "$(dirname "$0")" && pwd); R=$(cd "$D/../.." && pwd); W=${W:-/tmp/op23}
P=${P:-/home/ubuntu/perc-wwalk-op23}; I=Percolator/Core/Impl
mkdir -p $W/lib/$I $W/out
cd $R
nice lake build LeanSVM.Verify.OfferCallRun LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.PassedWalkCommand \
  LeanSVM.Compiler.CertifyDriver lean-svm > $W/build.log 2>&1 || { tail -20 $W/build.log; exit 1; }
LP=$W/lib:$(lake env printenv LEAN_PATH)
T=$(lake env printenv LEAN_SYSROOT); export LEAN_SYSROOT=$T LD_LIBRARY_PATH=$T/lib/lean:$T/lib
for m in Percolator/Layout $I/Settle $I/Portfolio $I/TradeStep $I/TradeBook $I/TradeMoney $I/TradeSides $I/TradeFill \
  $I/TradeWithMatcher $I/TradeWithMatcherPointers; do
  [ $W/lib/$m.olean -nt $P/$m.lean ] && { [ "${m#*TradeWith}" = "$m" ] || [ "$1" = proof ]; } && continue
  s=$(date +%s)
  LEAN_PATH=$LP timeout 900 nice $T/bin/lean -R $P $P/$m.lean -o $W/lib/$m.olean > $W/lean.log 2>&1 \
    || { echo "LEAN FAIL $m"; grep -A12 error $W/lean.log | head -60; exit 1; }
  echo "$m $(( $(date +%s)-s ))s"
done
if [ "$1" = proof ]; then
  nice lake build LeanSVM.Verify.OfferCallAsk LeanSVM.Verify.OfferCallCopy LeanSVM.Verify.DslBranch \
    > $W/build.log 2>&1 || { tail -20 $W/build.log; exit 1; }
  mkdir -p $W/lib/Percolator/Core/Proofs
  m=Percolator/Core/Proofs/TradeWithMatcherAsk
  LEAN_PATH=$LP timeout 900 nice $T/bin/lean -R $P $P/$m.lean -o $W/lib/$m.olean 2>&1 | head -60
fi
[ "$1" = certify ] || exit 0
s=$(date +%s)
LEAN_PATH=$LP timeout 1800 nice .lake/build/bin/lean-svm build Percolator.Core.Impl.TradeWithMatcherPointers \
  Percolator.Core.Impl.TradeWithMatcher.entry -o $W/out/entry.so --certify > $W/entry.log 2>&1
echo "rc=$? $(( $(date +%s)-s ))s"; grep -E "compile error|refinement|certified" $W/entry.log | cut -c1-900
ls -l $W/out/entry.so
