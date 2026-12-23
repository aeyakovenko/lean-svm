@[inline] def w (i : Ptr) (n : UInt64) : SolanaM UInt64 := loadU64 i (n * 8)
@[inline] def p (o : Ptr) (n v : UInt64) : SolanaM Unit := storeU64 o (n * 8) v
@[inline] def side (i : Ptr) (n : UInt64) : SolanaM Settle.Side := do return ⟨← w i n, ← w i (n+1), ← w i (n+2)⟩
@[inline] def pool (i : Ptr) (n : UInt64) : SolanaM Settle.Pool := do
  return ⟨← w i n, ← w i (n+1), ← w i (n+2), ← w i (n+3), ← w i (n+4), ← w i (n+5)⟩
@[inline] def trader (i : Ptr) (n : UInt64) : SolanaM Settle.Trader := do
  return ⟨← w i n, ← w i (n+1), ← w i (n+2), ← w i (n+3), 0, 0⟩
@[inline] def terms (i : Ptr) : SolanaM TradeStep.Terms := do
  return { mark := ← w i 40, imBps := ← w i 41, mmBps := ← w i 42, minMargin := ← w i 43, lendBps := ← w i 44
           active := (← w i 45) == 1, feeBps := ← w i 46, maxContracts := ← w i 47, maxMoveBps := ← w i 48
           premium := (← w i 49) == 1 }
@[inline] def book (i : Ptr) : SolanaM TradeFill.Book := do
  return ⟨← side i 0, ← side i 3, ← pool i 10, ← w i 16, ← w i 17, ← w i 18⟩
@[inline] def pos (i : Ptr) (n : UInt64) : SolanaM TradeFill.Position := do
  return ⟨← w i n, ← w i (n+1), ← w i (n+2), ← w i (n+3), ← w i (n+4), ← w i (n+5), ← w i (n+6)⟩
@[inline] def purse (i : Ptr) (n : UInt64) : SolanaM TradeFill.Purse := do
  return ⟨← w i n, ← w i (n+1), ← w i (n+2), ← w i (n+3), ⟨0, 0, 0, 0, false⟩⟩
@[inline] def putBook (o : Ptr) (m : TradeFill.Book) : SolanaM Unit := do
  p o 0 m.long.contracts; p o 1 m.long.units; p o 2 m.short.contracts; p o 3 m.short.units; p o 4 m.pool.cash
  p o 5 m.pool.insurance; p o 6 m.pool.owed; p o 7 m.pool.lent; p o 8 m.pool.lentEver; p o 9 m.pool.repaidEver
  p o 10 m.openLegs; p o 11 m.fees; p o 12 m.premium
@[inline] def putPos (o : Ptr) (n : UInt64) (x : TradeFill.Position) : SolanaM Unit := do
  p o n x.long; p o (n+1) x.short; p o (n+2) x.entryK; p o (n+3) x.unpaid; p o (n+4) x.mm; p o (n+5) x.im; p o (n+6) x.lock
@[inline, dsl_unroll] def body (i o : Ptr) : SolanaM Unit := do
  let (m, (a, n), (b, k)) ← (TradeFill.fill (← terms i) ⟨← w i 70, ← w i 71, ← w i 72⟩ (← book i) (← pos i 20) (← pos i 30)).run
  putBook o m; putPos o 20 a; putPos o 30 b
  p o 50 n.debt; p o 51 n.freed; p o 52 n.gets; p o 53 n.pays; p o 54 k.debt; p o 55 k.freed; p o 56 k.gets; p o 57 k.pays
  p o 58 (if n.adds then 1 else 0); p o 59 (if k.adds then 1 else 0)
  let cash := m.pool.cash; let ins := m.pool.insurance; let owed := m.pool.owed
  p o 60 (← (if owed == 0 then Scalar.pure 0 else mulDivFloor a.unpaid (Settle.least (cash + ins) owed) owed).run)
  p o 61 (← (if owed == 0 then Scalar.pure 0 else mulDivFloor b.unpaid (Settle.least (cash + ins) owed) owed).run)
@[noinline] def calcF (i o : Ptr) : SolanaM Unit := unroll_entry_flat [body, Percolator.Core.Impl.TradeFill.Purse.check, LeanSVM.Verify.DslArith.checkedAdd, Percolator.Core.Impl.TradeFill.topUp, Percolator.Core.Impl.Settle.least, Percolator.Core.Impl.TradeFill.Purse.settled, LeanSVM.Verify.DslArith.checkedSub, Percolator.Core.Impl.TradeFill.Purse.add, Percolator.Core.Impl.TradeFill.fillTaker, Percolator.Core.Impl.TradeFill.fill, Percolator.Core.Impl.TradeFill.place, Percolator.Core.Impl.Settle.setMargins, Percolator.Core.Impl.Settle.marginFor, Percolator.Core.Impl.Settle.greatest, Percolator.Core.Impl.Settle.shareOfValue, LeanSVM.Verify.DslArith.bpsCeil, LeanSVM.Verify.DslArith.mulDivCeil, Percolator.Core.Impl.Settle.contractsOf, Percolator.Core.Impl.TradeMoney.pay, Percolator.Core.Impl.TradeStep.movePremium, Percolator.Core.Impl.Settle.excess, Percolator.Core.Impl.TradeMoney.Split.charged, Percolator.Core.Impl.TradeMoney.Split.takenOff, Percolator.Core.Impl.TradeSides.move, LeanSVM.Verify.DslArith.mulDivFloor, Percolator.Core.Impl.TradeBook.bookBoth, Percolator.Core.Impl.TradeBook.payBoth, Percolator.Core.Impl.Settle.payGains, LeanSVM.Verify.DslArith.bpsFloor, Percolator.Core.Impl.Settle.most, Percolator.Core.Impl.TradeBook.book, Percolator.Core.Impl.Settle.collect, Percolator.Core.Impl.Settle.settle, Percolator.Core.Impl.Settle.shareUp, Percolator.Core.Impl.Settle.shareDown, Percolator.Core.Impl.TradeMoney.split, Percolator.Core.Impl.TradeFill.allowed, Percolator.Core.Impl.TradeFill.worth] (body i o)
