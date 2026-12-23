# bash run.sh : compile Percolator's Impl modules of core-386-wmain once, then the spike, then certify.
D=$(cd "$(dirname "$0")" && pwd); R=$(cd "$D/.." && pwd); W=${W:-/home/ubuntu/percolator-wip-backup-20261223/wrepro-takeover-build}; REV=${REV:-73dd5dad}
P=${P:-/home/ubuntu/percolator-lean}
mkdir -p $W/pl/Percolator/Core/Impl $W/lib/Percolator/Core/Impl $W/out
M="Layout Records Core/Impl/Settle Core/Impl/Portfolio Core/Impl/TradeStep Core/Impl/TradeBook Core/Impl/TradeMoney
  Core/Impl/TradeSides Core/Impl/TradeFill Core/Impl/Takeover"
cd $R
nice lake build LeanSVM.Verify.OfferCallRun LeanSVM.Verify.OfferCallCopy LeanSVM.Verify.OfferCallDirect LeanSVM.Verify.PassedWalkCommand LeanSVM.Compiler.CertifyDriver \
  LeanSVM.Verify.TypedRecordForm lean-svm > $W/build.log 2>&1 || { tail -20 $W/build.log; exit 1; }
for m in $M; do
  [ -f $W/lib/Percolator/$m.olean ] && continue
  git -C $P show $REV:Percolator/$m.lean > $W/pl/Percolator/$m.lean
  nice lake env sh -c "LEAN_PATH=$W/lib:\$LEAN_PATH lean -R $W/pl $W/pl/Percolator/$m.lean \
    -o $W/lib/Percolator/$m.olean" || exit 1
done
cp $D/TakeoverDirect.lean $W/out/
LP=$W/out:$W/lib:$(lake env printenv LEAN_PATH)
T=$(lake env printenv LEAN_SYSROOT); export LEAN_SYSROOT=$T LD_LIBRARY_PATH=$T/lib/lean:$T/lib
s=$(date +%s)
LEAN_PATH=$LP timeout 900 nice $T/bin/lean -R $W/out $W/out/TakeoverDirect.lean -o $W/out/TakeoverDirect.olean > $W/lean.log 2>&1 \
  || { echo "LEAN FAIL"; grep -A12 error $W/lean.log | head -60; exit 1; }
echo "elaborated $(( $(date +%s)-s ))s"; s=$(date +%s)
LEAN_PATH=$LP timeout 1800 nice .lake/build/bin/lean-svm build TakeoverDirect TakeoverDirect.entry -o $W/out/entry.so \
  --certify > $W/entry.log 2>&1
echo "rc=$? $(( $(date +%s)-s ))s"; grep -E "compile error|refinement" $W/entry.log | cut -c1-900
