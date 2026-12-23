
/-! ### The instance -/

structure Read where
  (capT capM seq : UInt64)

structure St where
  (dT fT gT pT aT dM fM gM pM aM : UInt64)

structure Lock where
  (mm lock : UInt64)

structure Sums where
  (capT capM : UInt64)

structure Top where
  (lock : UInt64)
  s : St

@[inline, dsl_unroll] def saveRead (p : Ptr) (r : Read) : SolanaM Unit := do
  storeU64 p 0 r.capT
  storeU64 p 8 r.capM
  storeU64 p 16 r.seq
@[inline, dsl_unroll] def loadRead (p : Ptr) : SolanaM Read := return ⟨← loadU64 p 0, ← loadU64 p 8, ← loadU64 p 16⟩
@[inline, dsl_unroll] def saveSt (p : Ptr) (s : St) : SolanaM Unit := do
  storeU64 p 0 s.dT; storeU64 p 8 s.fT; storeU64 p 16 s.gT; storeU64 p 24 s.pT; storeU64 p 32 s.aT
  storeU64 p 40 s.dM; storeU64 p 48 s.fM; storeU64 p 56 s.gM; storeU64 p 64 s.pM; storeU64 p 72 s.aM
@[inline, dsl_unroll] def loadSt (p : Ptr) : SolanaM St := do
  return ⟨← loadU64 p 0, ← loadU64 p 8, ← loadU64 p 16, ← loadU64 p 24, ← loadU64 p 32,
    ← loadU64 p 40, ← loadU64 p 48, ← loadU64 p 56, ← loadU64 p 64, ← loadU64 p 72⟩
@[reducible] instance storedRead : Stored Read := ⟨saveRead, loadRead⟩
@[reducible] instance storedSt : Stored St := ⟨saveSt, loadSt⟩

def holdings (account : Fin 5) : Table 5 :=
  { acc := account, first := 40, size := 104, count := 8, used := 0, id := 8, key := 16, accId := 0 }

def reads : Reads 5 0 104 240 8 Read UInt64 UInt64 UInt64 where
  specs := [(0, { writable := true, owner := .program, minSize := 872 }),
            (1, { writable := true, owner := .program, minSize := 872 }),
            (3, { writable := true, minSize := 72 })]
  distinct := [(0, 1)]
  read := do
    Query.check (← Query.signer 4) Err.missingRequiredSignature
    Query.check (← Query.same (.owner 3) (.account 2)) Err.illegalOwner
    return ⟨← Query.word 0 0, ← Query.word 1 0, ← Query.word 3 0⟩
  market := { owner := .program, writable := true, minSize := 240 }
  taker := holdings 0
  maker := holdings 1
  row := View.u64 160            -- the mark price
  position := pure 0             -- no pass reads it (lean-svm#224); `Unit` here does not certify
  legFirst := 0
  leg := View.u64 0
  size units := units

def asks : Asks 5 0 8 Read UInt64 UInt64 UInt64 UInt64 Unit St (UInt64 × UInt64) where
  start _ _ := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  look s _ _ _ _ _ := Scalar.pure s
  offer _ _ units mark _ _ := Scalar.pure (mark, units)
  offerWords o := .put 0 o.1 <| .put 8 o.2 .nil
  headSize := 16
  offerSize := 16
  head a _ count := .put 0 count <| .put 8 (a.seq + 1) .nil
  program := 2
  accounts := [(3, true)]
  answerSpecs := [(3, { writable := true, minSize := 72 })]
  answer a := do
    Query.check ((← Query.word 3 0) == a.seq + 1) Err.invalidAccountData
  answers := 3
  answerFirst := 8
  record := View.u64 0

def perAnswer : PerAnswer Read UInt64 UInt64 UInt64 UInt64 Unit St Unit where
  step _ _ _ _ _ _ _ _ := Scalar.pure ()
  next _ := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  marketWords _ := .nil
  takerWords _ := .nil
  makerWords _ := .nil

def settleOne (cap debt freed gets pays : UInt64) : Scalar UInt64 := do
  let f ← checkedSub cap debt Err.insufficientFunds
  let f ← checkedAdd f freed
  let f ← checkedAdd f gets
  checkedSub f pays Err.insufficientFunds

def topUp : TopUp 104 St Lock Top where
  view := do return ⟨← View.u64 80, ← View.u64 96⟩
  compute maker s p := do
    let free := if maker then s.fM else s.fT
    let more := Settle.least (p.mm - p.lock) free
    Scalar.pure ⟨p.lock + more, ⟨s.dT, if maker then s.fT else s.fT - more, s.gT, s.pT, s.aT, s.dM,
      if maker then s.fM - more else s.fM, s.gM, s.pM, s.aM⟩⟩
  next t := t.s
  words t := .put 96 t.lock .nil
  empty _ := false

def atEnd : AtEnd 104 Read Lock Unit St Top Sums where
  settle s a _ := do
    let t ← settleOne a.capT s.dT s.fT s.gT s.pT
    let m ← settleOne a.capM s.dM s.fM s.gM s.pM
    return ⟨s.dT, t, s.gT, s.pT, s.aT, s.dM, m, s.gM, s.pM, s.aM⟩
  topUp := some topUp
  takerSums := [96, 80, 88]
  makerSums := [96, 80, 88]
  check s _ _ t m :=
    match t, m with
    | [lockT, mmT, imT], [lockM, mmM, imM] => do
      let free := lockT == mmT && lockM == mmM
      -- not `||`: that does not certify (join refused)
      if s.aT != 0 then Scalar.require free Err.insufficientFunds
      Scalar.require (imT ≤ s.fT + lockT) Err.insufficientFunds
      Scalar.require (imM ≤ s.fM + lockM) Err.insufficientFunds
      return ⟨s.fT, s.fM⟩
    | _, _ => Scalar.pure ⟨0, 0⟩
  takerHead c := .put 0 c.capT .nil
  makerHead c := .put 0 c.capM .nil

def core : OfferCall 5 0 8 104 240 8 Read UInt64 UInt64 UInt64 UInt64 Unit St (UInt64 × UInt64) Unit Top Sums Lock :=
  ⟨reads, asks, perAnswer, atEnd⟩

/-! ### The loops -/

@[noinline] def askOne (acc firstT firstM run i : UInt64) : SolanaM Unit :=
  unroll_reached core [askBody, zeroAt, stackSize, storedRead, storedSt, saveRead, loadRead, saveSt, loadSt]
    (askBody core acc firstT firstM run i)

@[inline, dsl_unroll] def stepRaw (acc firstT firstM run i : UInt64) : SolanaM Unit := do
  let acc : AccountView := acc
  AccountView.requireNonDup acc 1
  let qty ← loadU64 ((← loadU64 run 40) + i * 8) 0
  if qty == 0 then return ()
  let d := AccountView.dataPtr acc
  let used ← loadU64 run 32
  SolanaM.require (used < 8) 2
  let price ← loadU64 ((← loadU64 run 8) + 8 + used * 8) 0
  let id ← loadU64 d 0
  let rt ← placeAt core core.reads.taker firstT id acc
  let rm ← placeAt core core.reads.maker firstM id acc
  let buf ← stackAlloc 1104
  let inp := buf
  let out := buf + 600
--COPYIN
  storeU64 inp 560 4
  storeU64 inp 568 qty
  storeU64 inp 576 price
  calcF inp out
--BACK
--TALLY
  storeU64 run 32 (used + 1)

@[noinline] def stepOne (acc firstT firstM run i : UInt64) : SolanaM Unit :=
  unroll_reached core [stepRaw, placeAt, findAt, storedRead, storedSt] (stepRaw acc firstT firstM run i)

def askLoop (acc firstT firstM run i : UInt64) : SolanaM Unit := do
  if h : i ≥ 16 then return ()
  else
    if i ≥ (← loadU64 run 16) then return ()
    askOne acc firstT firstM run i
    askLoop (← AccountView.nextCursor acc) firstT firstM run (i + 1)
termination_by (16 - i).toNat
decreasing_by exact PassedWalk.up h

def stepLoop (acc firstT firstM run i : UInt64) : SolanaM Unit := do
  if h : i ≥ 16 then return ()
  else
    if i ≥ (← loadU64 run 16) then return ()
    stepOne acc firstT firstM run i
    stepLoop (← AccountView.nextCursor acc) firstT firstM run (i + 1)
termination_by (16 - i).toNat
decreasing_by exact PassedWalk.up h

@[noinline] def topOne (acc firstT firstM run i : UInt64) : SolanaM Unit :=
  unroll_reached core [topBody, topOneRun, legAt, findAt, storedRead, storedSt, saveRead, loadRead, saveSt, loadSt]
    (topBody topUp core acc firstT firstM run i)

def topLoop (acc firstT firstM run i : UInt64) : SolanaM Unit := do
  if h : i ≥ 16 then return ()
  else
    if i ≥ (← loadU64 run 16) then return ()
    topOne acc firstT firstM run i
    topLoop (← AccountView.nextCursor acc) firstT firstM run (i + 1)
termination_by (16 - i).toNat
decreasing_by exact PassedWalk.up h

@[noinline] def callQuoter (prog answers : AccountView) (data len : UInt64) : SolanaM Unit :=
  svm_invoke_signed prog { ptr := data, len := len }
    metas [(answers, 1, 0)]
    infos [answers]
    seeds 0 0

def entry (input : Ptr) : SolanaM Unit :=
  unroll_reached core [main, zeroAt, stackSize, words, LeanSVM.Verify.PassedWalk.sumAll,
      LeanSVM.Verify.PassedWalk.saveKeys, storedRead, storedSt, saveRead, loadRead, saveSt, loadSt]
    (main core askLoop stepLoop topLoop (fun slot data len => callQuoter (slot 2) (slot 3) data len)
      LeanSVM.getClockSlot input)

end CoreSpike
