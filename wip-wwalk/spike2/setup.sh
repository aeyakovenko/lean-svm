# once per /tmp: Percolator's Impl modules of core-landing as oleans, and the lean-svm side
W=/tmp/spike-c2; REV=4597f68c; mkdir -p $W/pl/Percolator/Core/Impl $W/lib/Percolator/Core/Impl
M="Layout Core/Impl/Settle Core/Impl/Portfolio Core/Impl/TradeStep Core/Impl/TradeBook Core/Impl/TradeMoney Core/Impl/TradeSides Core/Impl/TradeFill"
for m in $M; do git -C /home/ubuntu/perc-iss-342 show $REV:Percolator/$m.lean > $W/pl/Percolator/$m.lean; done
cd /home/ubuntu/lsvm-write-each
lake build LeanSVM.Verify.OfferCallRun LeanSVM.Verify.PassedWalkCommand LeanSVM.Compiler.CertifyDriver lean-svm > $W/build.log 2>&1 || { tail -20 $W/build.log; exit 1; }
for m in $M; do lake env sh -c "LEAN_PATH=$W/lib:\$LEAN_PATH lean -R $W/pl $W/pl/Percolator/$m.lean -o $W/lib/Percolator/$m.olean" || exit 1; echo ok $m; done
