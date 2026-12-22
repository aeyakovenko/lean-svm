import LeanSVM.Verify.DslTrailAndMatcher
import LeanSVM.Verify.Hygiene
import LeanSVM.Compiler.Driver

/-!
Non-vacuity, zero-heap `compileEntrypoint`, and hygiene test suite for
`LeanSVM.Verify.DslTrailAndMatcher` (`lean-svm#128` items #10, #11, #12):
- Concrete Op-23 `TradeWithMatcher` handler combining:
  (1) `dup_of` bilateral owner role (`lpOwner = dupOf takerOwner`, `takerPfl ≠ lpPfl`),
  (2) variable trailing oracle freshness walk (`trailAll (TrailCheck.requireFreshWord ...)`),
  (3) 2-phase untrusted matcher CPI-then-read (`MatcherCpiRead` + named `CounterpartySpec`).
- Live `#eval LeanSVM.Compiler.compileEntrypoint` gate asserting `heapBytes == 0` on the
  unrolled entrypoint anchored to the declarative spec by kernel `rfl`.
- Concrete positive & negative witnesses (same-owner bilateral trade, aliased portfolio reject,
  fresh vs stale trailing oracle + key lookup, non-executable matcher reject, adversarial
  matcher CPI isolation + validated post-CPI settlement writes).
- `Hygiene.auditNamespace` on BOTH `DslTrailAndMatcher.` and `DslTrailAndMatcherTest.`.
-/
namespace LeanSVM.Verify.DslTrailAndMatcherTest
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.DslEvent LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.DslTrailAndMatcher

/-! ### 1. Op-23 `TradeWithMatcher` Demo & Live 0-Heap `compileEntrypoint` Gate -/

/-- Six prefix slots: `0=takerOwner`, `1=lpOwner (dupOf 0)`, `2=takerPfl`, `3=lpPfl`,
    `4=matcherProg`, `5=matcherCtx`. -/
@[inline] def trade6Roles (i : Fin 6) : DupRole :=
  match i.val with
  | 1 => .dupOf 0
  | _ => .distinct

theorem trade6Roles_wf : DupRole.WellFormed trade6Roles := by
  intro i
  match i with
  | ⟨0, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ => exact trivial
  | ⟨1, _⟩ => exact ⟨Nat.zero_lt_one, rfl⟩

@[inline] def vec2 {α : Type} (a₀ a₁ : α) (i : Fin 2) : α :=
  match i.val with | 0 => a₀ | _ => a₁

/-- Named counterparty assumption for the untrusted matcher's fill quote. -/
def demoCounterpartySpec : CounterpartySpec MatcherQuote where
  label := "UntrustedMatcherFillQuote"
  quoteRel := fun _ _ q => 0 < q.size ∧ 0 < q.price

/-- Declarative 2-phase matcher CPI + quote validation + 2-portfolio settlement write. -/
def demoMatcher : MatcherCpiRead (Fin 6) 2
    (UInt64 × UInt64 × UInt64 × UInt64) (UInt64 × UInt64) where
  matcherProg := 4
  matcherCtx  := 5
  roSlots     := []
  reserve     := 112
  priceOff    := 0
  sizeOff     := 8
  targets     := vec2 2 3
  validate    := fun pre q => do
    let (cashTaker, cashLp, maxSize, limitPrice) := pre
    DslArith.requirePos q.size Err.invalidInstructionData
    DslArith.requireLe q.size maxSize Err.invalidInstructionData
    DslArith.requireLe q.price limitPrice Err.invalidInstructionData
    let notional ← DslArith.checkedMul q.price q.size Err.invalidInstructionData
    let cashTaker' ← DslArith.checkedSub cashTaker notional Err.invalidInstructionData
    let cashLp' ← DslArith.checkedAdd cashLp notional Err.invalidInstructionData
    return (cashTaker', cashLp')
  writes      := fun _ _ out =>
    vec2 (Writes.put 8 out.1 Writes.nil) (Writes.put 8 out.2 Writes.nil)
  event       := fun _ q out => DeclEvent.of 23 q.price q.size out.1 out.2
  err         := Err.invalidAccountData

/-- Declarative Op-23 entrypoint combining `withPrefixWithDup` + dynamic `getClockSlot`
    `trailAllFreshWord` + `MatcherCpiRead`. -/
@[inline] def demoTradeWithMatcherSpec (input : Ptr) : SolanaM Unit :=
  withPrefixWithDup 6 trade6Roles input Err.invalidAccountData
    fun accs trailStart trailCnt ix pid => do
      SolanaM.require (ix.len >= 16) Err.invalidInstructionData
      let maxSize ← loadU64 ix.ptr 0
      let limitPrice ← loadU64 ix.ptr 8
      let curSlot ← getClockSlot
      trailAllFreshWord trailStart trailCnt 8 curSlot 5 Err.invalidAccountData
      let cashTaker ← loadU64 (AccountView.dataPtr (accs 2)) 8
      let cashLp ← loadU64 (AccountView.dataPtr (accs 3)) 8
      demoMatcher.run1 (Query.Cursor.fixed accs ix pid) (cashTaker, cashLp, maxSize, limitPrice)

/-- Zero-allocation unrolled entrypoint anchored to `demoTradeWithMatcherSpec` by kernel `rfl`. -/
def demoTradeWithMatcherEntry (input : Ptr) : SolanaM Unit :=
  unroll_trail_matcher [demoTradeWithMatcherSpec, trade6Roles, demoMatcher, vec2]
    (demoTradeWithMatcherSpec input)

theorem demoTradeWithMatcherEntry_eq (input : Ptr) :
    demoTradeWithMatcherEntry input = demoTradeWithMatcherSpec input := rfl

/-- Dynamic parsed-key lookup entrypoint combining `withPrefixWithDup` + `trailFindByKeyPtr`
    against a key pointer extracted from parsed prefix slot `0`. -/
@[inline] def demoDynamicTrailFindSpec (input : Ptr) : SolanaM Unit :=
  withPrefixWithDup 6 trade6Roles input Err.invalidAccountData
    fun accs trailStart trailCnt _ _ => do
      let found ← trailFindByKeyPtr trailStart trailCnt (AccountView.keyPtr (accs 0))
      SolanaM.require (found != 0) Err.invalidAccountData

def demoDynamicTrailFindEntry (input : Ptr) : SolanaM Unit :=
  unroll_trail_matcher [demoDynamicTrailFindSpec, trade6Roles]
    (demoDynamicTrailFindSpec input)

theorem demoDynamicTrailFindEntry_eq (input : Ptr) :
    demoDynamicTrailFindEntry input = demoDynamicTrailFindSpec input := rfl

-- Live compiler regression gates: BOTH dynamic `getClockSlot` freshness walk + `dup_of` +
-- untrusted matcher CPI AND dynamic parsed-key `trailFindByKeyPtr` MUST compile with 0 heap bytes.
#eval show Lean.Elab.Command.CommandElabM Unit from do
  let env ← Lean.getEnv
  for nm in [``demoTradeWithMatcherEntry, ``demoDynamicTrailFindEntry] do
    match LeanSVM.Compiler.compileEntrypoint env nm with
    | .ok res =>
      if res.heapBytes != 0 then
        throwError "compileEntrypoint allocated {res.heapBytes} heap bytes on {nm}"
      Lean.logInfo m!"[compileEntrypoint PASSED] {nm}: {res.insnCount} insns, \
        {res.heapBytes} heap bytes"
    | .error err => throwError "compileEntrypoint failed on {nm}: {err}"

/-! ### 2. Concrete Fixtures & Positive / Negative Non-Vacuity Witnesses -/

private def mkRec16 (w0 w1 : UInt64) : ByteArray :=
  ByteArray.mk (u64ToLeBytes w0 ++ u64ToLeBytes w1).toArray

private def mkRec24 (w0 w1 w2 : UInt64) : ByteArray :=
  ByteArray.mk (u64ToLeBytes w0 ++ u64ToLeBytes w1 ++ u64ToLeBytes w2).toArray

private def kPid      : Pubkey := ⟨10, 0, 0, 0⟩
private def kOwner    : Pubkey := ⟨11, 0, 0, 0⟩
private def kTakerPfl : Pubkey := ⟨22, 0, 0, 0⟩
private def kLpPfl    : Pubkey := ⟨33, 0, 0, 0⟩
private def kMatcher  : Pubkey := ⟨44, 0, 0, 0⟩
private def kMatchCtx : Pubkey := ⟨55, 0, 0, 0⟩
private def kOracle1  : Pubkey := ⟨66, 0, 0, 0⟩
private def kOracle2  : Pubkey := ⟨77, 0, 0, 0⟩

private def mkAcct (key owner : Pubkey) (data : ByteArray) (ex : Bool := false) : ChainAcct where
  key        := key
  owner      := owner
  lamports   := 1000
  data       := data
  executable := ex

private def mkDemoChain (ts2 : UInt64) (matcherExec : Bool) : Chain where
  accts := fun k =>
    if k = kOwner then some (mkAcct kOwner systemProgId ByteArray.empty)
    else if k = kTakerPfl then some (mkAcct kTakerPfl kPid (mkRec24 0x504F525430303031 1000 0))
    else if k = kLpPfl then some (mkAcct kLpPfl kPid (mkRec24 0x504F525430303031 500 0))
    else if k = kMatcher then some (mkAcct kMatcher systemProgId ByteArray.empty matcherExec)
    else if k = kMatchCtx then some (mkAcct kMatchCtx kMatcher (mkRec16 0 0))
    else if k = kOracle1 then some (mkAcct kOracle1 kPid (mkRec16 0x4F52414330303031 98))
    else if k = kOracle2 then some (mkAcct kOracle2 kPid (mkRec16 0x4F52414330303031 ts2))
    else none
  slot := 100
  keysConsistent := by
    intro k a h
    by_cases h1 : k = kOwner
    · subst h1
      simp only [↓reduceIte, Option.some.injEq] at h
      subst h
      rfl
    · by_cases h2 : k = kTakerPfl
      · subst h2
        simp only [h1, ↓reduceIte, Option.some.injEq] at h
        subst h
        rfl
      · by_cases h3 : k = kLpPfl
        · subst h3
          simp only [h1, h2, ↓reduceIte, Option.some.injEq] at h
          subst h
          rfl
        · by_cases h4 : k = kMatcher
          · subst h4
            simp only [h1, h2, h3, ↓reduceIte, Option.some.injEq] at h
            subst h
            rfl
          · by_cases h5 : k = kMatchCtx
            · subst h5
              simp only [h1, h2, h3, h4, ↓reduceIte, Option.some.injEq] at h
              subst h
              rfl
            · by_cases h6 : k = kOracle1
              · subst h6
                simp only [h1, h2, h3, h4, h5, ↓reduceIte, Option.some.injEq] at h
                subst h
                rfl
              · by_cases h7 : k = kOracle2
                · subst h7
                  simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte, Option.some.injEq] at h
                  subst h
                  rfl
                · simp only [h1, h2, h3, h4, h5, h6, h7, ↓reduceIte] at h
                  cases h

private def chainFresh   : Chain := mkDemoChain 100 true
private def chainStale   : Chain := mkDemoChain 90 true
private def chainNonExec : Chain := mkDemoChain 100 false

/-- Same-owner bilateral metas: slot 0 = `kOwner`, slot 1 = `kOwner` (Agave dup stub of 0!),
    slots 2,3 = distinct portfolios, 4 = matcherProg, 5 = matcherCtx, 6,7 = trailing oracles. -/
private def sameOwnerMetas : List TxAccMeta :=
  [ ⟨kOwner,    false⟩
  , ⟨kOwner,    false⟩
  , ⟨kTakerPfl, true⟩
  , ⟨kLpPfl,    true⟩
  , ⟨kMatcher,  false⟩
  , ⟨kMatchCtx, true⟩
  , ⟨kOracle1,  false⟩
  , ⟨kOracle2,  false⟩ ]

/-- Bad metas: slot 3 (`lpPfl`, `.distinct`) aliased to slot 2 (`takerPfl`)! -/
private def aliasedPflMetas : List TxAccMeta :=
  [ ⟨kOwner,    false⟩
  , ⟨kOwner,    false⟩
  , ⟨kTakerPfl, true⟩
  , ⟨kTakerPfl, true⟩
  , ⟨kMatcher,  false⟩
  , ⟨kMatchCtx, true⟩ ]

private def demoIx : ByteArray := mkRec16 10 20

private theorem bounds_of_chain (c : Chain) (ms : List TxAccMeta)
    (hLen : ms.length ≤ 255)
    (hData : ∀ m ∈ ms, (c.acctOrEmpty m.key).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64)
    (hTot : ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c ms [kOwner]) + 8 +
      demoIx.size + 32 < 2 ^ 64) :
    AgaveTxBounds c ms [kOwner] demoIx := ⟨hLen, hData, hTot⟩

private theorem chainFresh_bounds : AgaveTxBounds chainFresh sameOwnerMetas [kOwner] demoIx := by
  refine bounds_of_chain chainFresh sameOwnerMetas (by decide) ?_ (by decide)
  intro m hm
  simp only [sameOwnerMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide

private theorem chainStale_bounds : AgaveTxBounds chainStale sameOwnerMetas [kOwner] demoIx := by
  refine bounds_of_chain chainStale sameOwnerMetas (by decide) ?_ (by decide)
  intro m hm
  simp only [sameOwnerMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide

private theorem aliasedPfl_bounds : AgaveTxBounds chainFresh aliasedPflMetas [kOwner] demoIx := by
  refine bounds_of_chain chainFresh aliasedPflMetas (by decide) ?_ (by decide)
  intro m hm
  simp only [aliasedPflMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide

/-- Witness 1 (Positive #10): same-owner bilateral trade (`takerOwner = lpOwner` via `.dupOf 0`,
    `takerPfl ≠ lpPfl` via `.distinct`) parses cleanly under `AgaveTxBounds` AND write frames
    preserve `kOwner` and every non-target account! -/
theorem witness_same_owner_bilateral_ok :
    let s0 := serializeTx chainFresh sameOwnerMetas [kOwner] demoIx kPid
    let specs := txAccSpecs chainFresh sameOwnerMetas [kOwner]
    ∃ accs trailStart trailCnt ixSl pid,
      parsePrefixWithDup 6 trade6Roles ACC_MEM_LO Err.invalidAccountData s0 =
        .ok (accs, trailStart, trailCnt, ixSl, pid) s0 ∧
      accs 0 = accPtr ACC_MEM_LO specs 0 ∧
      accs 1 = accPtr ACC_MEM_LO specs 0 ∧
      accs 2 = accPtr ACC_MEM_LO specs 2 ∧
      accs 3 = accPtr ACC_MEM_LO specs 3 ∧
      trailCnt = 2 ∧
      (contractN 2 (vec2 kTakerPfl kLpPfl) (vec2 [(8, 950)] [(8, 550)])).apply
        chainFresh.acctOrEmpty kOwner = chainFresh.acctOrEmpty kOwner := by
  let s0 := serializeTx chainFresh sameOwnerMetas [kOwner] demoIx kPid
  have hOk : (match parsePrefixWithDup 6 trade6Roles ACC_MEM_LO Err.invalidAccountData s0 with
    | .ok (accs, _, tc, _, _) _ =>
      decide (accs 0 = accPtr ACC_MEM_LO (txAccSpecs chainFresh sameOwnerMetas [kOwner]) 0 ∧
        accs 1 = accPtr ACC_MEM_LO (txAccSpecs chainFresh sameOwnerMetas [kOwner]) 0 ∧
        accs 2 = accPtr ACC_MEM_LO (txAccSpecs chainFresh sameOwnerMetas [kOwner]) 2 ∧
        accs 3 = accPtr ACC_MEM_LO (txAccSpecs chainFresh sameOwnerMetas [kOwner]) 3 ∧
        tc = 2)
    | .err _ _ => false) = true := by decide +kernel
  cases hP : parsePrefixWithDup 6 trade6Roles ACC_MEM_LO Err.invalidAccountData s0 with
  | err _ _ =>
    rw [hP] at hOk
    cases hOk
  | ok res s' =>
    rcases res with ⟨accs, ts, tc, ixSl, pid⟩
    rw [hP] at hOk
    obtain ⟨rfl, _, _, _, _, _, _⟩ :=
      parsePrefixWithDup_agave_ok chainFresh_bounds rfl (by decide) trade6Roles_wf hP
    obtain ⟨h0, h1, h2, h3, hTc2⟩ := of_decide_eq_true hOk
    refine ⟨accs, ts, tc, ixSl, pid, hP, h0, h1, h2, h3, hTc2, ?_⟩
    exact contractN_other fun i => match i with
      | ⟨0, _⟩ => by
        dsimp only [vec2]
        decide
      | ⟨1, _⟩ => by
        dsimp only [vec2]
        decide

/-- Witness 2 (Negative #10): aliased portfolios (`lpPfl = takerPfl` on `.distinct` slot 3)
    CANNOT pass `parsePrefixWithDup`! -/
theorem witness_aliased_portfolios_rejected :
    let s0 := serializeTx chainFresh aliasedPflMetas [kOwner] demoIx kPid
    ∀ res s', parsePrefixWithDup 6 trade6Roles ACC_MEM_LO Err.invalidAccountData s0 ≠ .ok res s' := by
  have h3 : (txAccSpecs chainFresh aliasedPflMetas [kOwner])[3].isDup = true := by decide
  intro s0 res s'
  have hv := aliasedPfl_bounds.valid_input kPid
  exact parsePrefixWithDup_not_ok_of_dup_distinct (by decide) trade6Roles_wf (i := 3) rfl hv
    (fun _ => h3)

/-- Witness 3 (Positive + Negative #11): 2 fresh trailing oracles pass `trailAll` AND `trailFind`
    locates `kOracle2` at step 1, while making `kOracle2` stale (`ts = 90` at slot `100`, `maxAge = 5`)
    rejects cleanly! -/
theorem witness_trailing_oracles_fresh_and_stale :
    let sFresh := serializeTx chainFresh sameOwnerMetas [kOwner] demoIx kPid
    let sStale := serializeTx chainStale sameOwnerMetas [kOwner] demoIx kPid
    let specsF := txAccSpecs chainFresh sameOwnerMetas [kOwner]
    let specsS := txAccSpecs chainStale sameOwnerMetas [kOwner]
    let tcF : TrailCursor := ⟨nthCursorAt ACC_MEM_LO specsF 6, 2⟩
    let tcS : TrailCursor := ⟨nthCursorAt ACC_MEM_LO specsS 6, 2⟩
    trailAll (TrailCheck.requireFreshWord 8 100 5 Err.invalidAccountData) tcF sFresh = .ok () sFresh ∧
    trailAll (TrailCheck.requireFreshWord 8 100 5 Err.invalidAccountData) tcS sStale =
      .err Err.invalidAccountData sStale ∧
    trailFind (TrailPred.keyEq (AccountView.keyPtr (nthCursorAt ACC_MEM_LO specsF 7))) tcF sFresh =
      .ok (some (nthCursorAt ACC_MEM_LO specsF 7)) sFresh := by
  refine ⟨?_, ?_, ?_⟩
  · have hv := chainFresh_bounds.valid_input kPid
    refine (trailAll_ok_iff hv (startIdx := 6) (rem := 2) (by decide) _).mpr ⟨rfl, fun j hj => ?_⟩
    have hj' : j = 0 ∨ j = 1 := by
      have h2 : (2 : UInt64).toNat = 2 := rfl
      omega
    rcases hj' with rfl | rfl
    · have h0 : (match (TrailCheck.requireFreshWord 8 100 5 Err.invalidAccountData).eval
          (txAccSpecs chainFresh sameOwnerMetas [kOwner])[6]
          (serializeTx chainFresh sameOwnerMetas [kOwner] demoIx kPid).mem
          (nthCursorAt ACC_MEM_LO (txAccSpecs chainFresh sameOwnerMetas [kOwner]) 6) with
        | .ok () => true | .error _ => false) = true := by decide +kernel
      cases hE : (TrailCheck.requireFreshWord 8 100 5 Err.invalidAccountData).eval
          (txAccSpecs chainFresh sameOwnerMetas [kOwner])[6]
          (serializeTx chainFresh sameOwnerMetas [kOwner] demoIx kPid).mem
          (nthCursorAt ACC_MEM_LO (txAccSpecs chainFresh sameOwnerMetas [kOwner]) 6) with
      | ok u =>
        cases u
        rfl
      | error _ =>
        rw [hE] at h0
        cases h0
    · have h1 : (match (TrailCheck.requireFreshWord 8 100 5 Err.invalidAccountData).eval
          (txAccSpecs chainFresh sameOwnerMetas [kOwner])[7]
          (serializeTx chainFresh sameOwnerMetas [kOwner] demoIx kPid).mem
          (nthCursorAt ACC_MEM_LO (txAccSpecs chainFresh sameOwnerMetas [kOwner]) 7) with
        | .ok () => true | .error _ => false) = true := by decide +kernel
      cases hE : (TrailCheck.requireFreshWord 8 100 5 Err.invalidAccountData).eval
          (txAccSpecs chainFresh sameOwnerMetas [kOwner])[7]
          (serializeTx chainFresh sameOwnerMetas [kOwner] demoIx kPid).mem
          (nthCursorAt ACC_MEM_LO (txAccSpecs chainFresh sameOwnerMetas [kOwner]) 7) with
      | ok u =>
        cases u
        rfl
      | error _ =>
        rw [hE] at h1
        cases h1
  · have hv := chainStale_bounds.valid_input kPid
    rw [trailAll_valid hv (startIdx := 6) (rem := 2) (by decide) _]
    have hErrB : (match evalTrailAll (TrailCheck.requireFreshWord 8 100 5 Err.invalidAccountData)
        ACC_MEM_LO (txAccSpecs chainStale sameOwnerMetas [kOwner])
        (serializeTx chainStale sameOwnerMetas [kOwner] demoIx kPid).mem 6 2 with
      | .error e => decide (e = Err.invalidAccountData) | .ok _ => false) = true := by
      decide +kernel
    change Query.result _ (evalTrailAll _ _ _ _ 6 2) = _
    cases hEv : evalTrailAll (TrailCheck.requireFreshWord 8 100 5 Err.invalidAccountData)
        ACC_MEM_LO (txAccSpecs chainStale sameOwnerMetas [kOwner])
        (serializeTx chainStale sameOwnerMetas [kOwner] demoIx kPid).mem 6 2 with
    | ok _ =>
      rw [hEv] at hErrB
      cases hErrB
    | error e =>
      rw [hEv] at hErrB
      rw [of_decide_eq_true hErrB]
      rfl
  · have hv := chainFresh_bounds.valid_input kPid
    have hOk : (match trailFind (TrailPred.keyEq (AccountView.keyPtr
        (nthCursorAt ACC_MEM_LO (txAccSpecs chainFresh sameOwnerMetas [kOwner]) 7)))
        ⟨nthCursorAt ACC_MEM_LO (txAccSpecs chainFresh sameOwnerMetas [kOwner]) 6, 2⟩
        (serializeTx chainFresh sameOwnerMetas [kOwner] demoIx kPid) with
      | .ok r _ => decide (r = some (nthCursorAt ACC_MEM_LO
          (txAccSpecs chainFresh sameOwnerMetas [kOwner]) 7))
      | .err _ _ => false) = true := by decide +kernel
    cases hF : trailFind (TrailPred.keyEq (AccountView.keyPtr
        (nthCursorAt ACC_MEM_LO (txAccSpecs chainFresh sameOwnerMetas [kOwner]) 7)))
        ⟨nthCursorAt ACC_MEM_LO (txAccSpecs chainFresh sameOwnerMetas [kOwner]) 6, 2⟩
        (serializeTx chainFresh sameOwnerMetas [kOwner] demoIx kPid) with
    | err _ _ =>
      rw [hF] at hOk
      cases hOk
    | ok res s' =>
      rw [hF] at hOk
      obtain ⟨rfl, _, _⟩ := trailFind_spec hv (startIdx := 6) (rem := 2) (by decide) _ hF
      rw [of_decide_eq_true hOk]

/-- Witness 4 (Negative #12): non-executable `matcherProg` is rejected by `checkMatcher`. -/
theorem witness_non_executable_matcher_rejected :
    let s0 := serializeTx chainNonExec sameOwnerMetas [kOwner] demoIx kPid
    let specs := txAccSpecs chainNonExec sameOwnerMetas [kOwner]
    checkMatcher (accPtr ACC_MEM_LO specs 4) (accPtr ACC_MEM_LO specs 5)
      (afterAccsPtr ACC_MEM_LO specs + 8 + 16) Err.invalidAccountData s0 =
      .err Err.invalidAccountData s0 := by
  apply checkMatcher_reject_nonExec
  decide +kernel

/-- Witness 5 (Positive #12 — Distinct Pre-CPI vs Post-CPI Quote Through Full Entrypoint +
    Untrusted Matcher Isolation + Named `CounterpartySpec`):
    Pre-CPI `matcherCtx` starts at `(0, 0)` (which would fail `requirePos q.size`). An adversarial
    `cpiHandler` writes quote `(price=7, size=4)` into `matcherCtx` while attempting to corrupt
    caller-owned `takerPfl` with `999999`. Running the FULL `demoTradeWithMatcherEntry` proves:
    pre-CPI quote is `(0, 0)`, CPI preserves `takerPfl = 1000`, post-CPI quote `(7, 4)` satisfies
    `demoCounterpartySpec`, and Phase-2 settles `cashTaker' = 972`, `cashLp' = 528`! -/
theorem witness_matcher_cpi_isolation_and_settle :
    let s0 := serializeTx chainFresh sameOwnerMetas [kOwner] demoIx kPid
    let specs := txAccSpecs chainFresh sameOwnerMetas [kOwner]
    let p : Query.Cursor (Fin 6) :=
      Query.Cursor.fixed (fun i => accPtr ACC_MEM_LO specs (if i.val = 1 then 0 else i.val))
       { ptr := afterAccsPtr ACC_MEM_LO specs + 8, len := 16 }
       (afterAccsPtr ACC_MEM_LO specs + 8 + 16)
    let evilHandler : (Ptr → UInt8) → CpiInvocation → UInt64 × (Ptr → UInt8) :=
      fun mem _ =>
        let m1 := memWriteU64 mem (AccountView.dataPtr (p.slot 5) + 0) 7
        let m2 := memWriteU64 m1  (AccountView.dataPtr (p.slot 5) + 8) 4
        let m3 := memWriteU64 m2  (AccountView.dataPtr (p.slot 2) + 8) 999999
        (0, m3)
    let sEvil : SvmState := { s0 with cpiHandler := evilHandler }
    readQuoteMem sEvil.mem (p.slot 5) 0 8 = ⟨0, 0⟩ ∧
    ∃ post mid,
      demoTradeWithMatcherEntry ACC_MEM_LO sEvil = .ok () post ∧
      invokeMatcher 112 (p.slot 4) (p.slot 5) [] p.ix sEvil = .ok () mid ∧
      mid.readU64 (AccountView.dataPtr (p.slot 2) + 8) = 1000 ∧
      readQuoteMem mid.mem (p.slot 5) 0 8 = ⟨7, 4⟩ ∧
      MatcherAssumption demoCounterpartySpec
        (fun mem => readQuoteMem mem (p.slot 5) 0 8) sEvil.mem mid.mem ∧
      post.readU64 (AccountView.dataPtr (p.slot 2) + 8) = 972 ∧
      post.readU64 (AccountView.dataPtr (p.slot 3) + 8) = 528 := by
  let s0 := serializeTx chainFresh sameOwnerMetas [kOwner] demoIx kPid
  let specs := txAccSpecs chainFresh sameOwnerMetas [kOwner]
  let p : Query.Cursor (Fin 6) :=
    Query.Cursor.fixed (fun i => accPtr ACC_MEM_LO specs (if i.val = 1 then 0 else i.val))
     { ptr := afterAccsPtr ACC_MEM_LO specs + 8, len := 16 }
     (afterAccsPtr ACC_MEM_LO specs + 8 + 16)
  let evilHandler : (Ptr → UInt8) → CpiInvocation → UInt64 × (Ptr → UInt8) :=
    fun mem _ =>
      let m1 := memWriteU64 mem (AccountView.dataPtr (p.slot 5) + 0) 7
      let m2 := memWriteU64 m1  (AccountView.dataPtr (p.slot 5) + 8) 4
      let m3 := memWriteU64 m2  (AccountView.dataPtr (p.slot 2) + 8) 999999
      (0, m3)
  let sEvil : SvmState := { s0 with cpiHandler := evilHandler }
  have hPreQuote : readQuoteMem sEvil.mem (p.slot 5) 0 8 = ⟨0, 0⟩ := by decide +kernel
  have hCheck :
      (match demoTradeWithMatcherEntry ACC_MEM_LO sEvil with
      | .ok () post =>
        decide (post.readU64 (AccountView.dataPtr (p.slot 2) + 8) = 972 ∧
          post.readU64 (AccountView.dataPtr (p.slot 3) + 8) = 528)
      | .err _ _ => false) = true := by decide +kernel
  cases hEntry : demoTradeWithMatcherEntry ACC_MEM_LO sEvil with
  | err _ _ =>
    rw [hEntry] at hCheck
    cases hCheck
  | ok u post =>
    cases u
    rw [hEntry] at hCheck
    have ⟨hPost2, hPost3⟩ := of_decide_eq_true hCheck
    have hHdrs : ∀ a ∈ matcherInfos (p.slot 5) ((demoMatcher.roSlots).map p.slot),
        ACC_MEM_LO.toNat ≤ a.toNat ∧ a.toNat + 88 ≤ 2 ^ 64 := by
      intro a ha
      simp only [demoMatcher, matcherInfos, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at ha
      subst ha
      decide +kernel
    have hRoom : StackRoom sEvil demoMatcher.reserve.toNat := by
      unfold StackRoom
      exact ⟨by decide +kernel, by decide +kernel⟩
    have hMidCheck :
        (match invokeMatcher 112 (p.slot 4) (p.slot 5) [] p.ix sEvil with
        | .ok () m =>
          decide (m.readU64 (AccountView.dataPtr (p.slot 2) + 8) = 1000 ∧
            readQuoteMem m.mem (p.slot 5) 0 8 = ⟨7, 4⟩ ∧
            0 < (readQuoteMem m.mem (p.slot 5) 0 8).size ∧
            0 < (readQuoteMem m.mem (p.slot 5) 0 8).price)
        | .err _ _ => false) = true := by decide +kernel
    cases hInv : invokeMatcher 112 (p.slot 4) (p.slot 5) [] p.ix sEvil with
    | err _ _ =>
      rw [hInv] at hMidCheck
      cases hMidCheck
    | ok u' mid =>
      cases u'
      rw [hInv] at hMidCheck
      obtain ⟨hMid2, hMidQ, hPosSz, hPosPr⟩ := of_decide_eq_true hMidCheck
      have _ := matcherCpi_frame ⟨by decide, by decide, hRoom, hHdrs, by simp [demoMatcher]⟩ hInv
      exact ⟨hPreQuote, post, mid, hEntry, hInv, hMid2, hMidQ, ⟨hPosSz, hPosPr⟩, hPost2, hPost3⟩

/-- Witness 6 (Negative #12 — Out-of-Limit Matcher Quote Rejected Through Full Entrypoint):
    An adversarial matcher writes quote `(price=21, size=4)` exceeding `limitPrice = 20` (and
    tries to corrupt `takerPfl`). The full `demoTradeWithMatcherEntry` rejects with
    `Err.invalidInstructionData` and leaves BOTH `takerPfl` (`1000`) and `lpPfl` (`500`) untouched. -/
theorem witness_invalid_quote_rejected_no_writes :
    let s0 := serializeTx chainFresh sameOwnerMetas [kOwner] demoIx kPid
    let specs := txAccSpecs chainFresh sameOwnerMetas [kOwner]
    let p2 := AccountView.dataPtr (accPtr ACC_MEM_LO specs 2) + 8
    let p3 := AccountView.dataPtr (accPtr ACC_MEM_LO specs 3) + 8
    let p5 := AccountView.dataPtr (accPtr ACC_MEM_LO specs 5)
    let badHandler : (Ptr → UInt8) → CpiInvocation → UInt64 × (Ptr → UInt8) :=
      fun mem _ =>
        let m1 := memWriteU64 mem (p5 + 0) 21
        let m2 := memWriteU64 m1  (p5 + 8) 4
        let m3 := memWriteU64 m2  p2 999999
        (0, m3)
    let sBad : SvmState := { s0 with cpiHandler := badHandler }
    ∃ sErr,
      demoTradeWithMatcherEntry ACC_MEM_LO sBad = .err Err.invalidInstructionData sErr ∧
      sErr.readU64 p2 = 1000 ∧ sErr.readU64 p3 = 500 := by
  let s0 := serializeTx chainFresh sameOwnerMetas [kOwner] demoIx kPid
  let specs := txAccSpecs chainFresh sameOwnerMetas [kOwner]
  let p2 := AccountView.dataPtr (accPtr ACC_MEM_LO specs 2) + 8
  let p3 := AccountView.dataPtr (accPtr ACC_MEM_LO specs 3) + 8
  let p5 := AccountView.dataPtr (accPtr ACC_MEM_LO specs 5)
  let badHandler : (Ptr → UInt8) → CpiInvocation → UInt64 × (Ptr → UInt8) :=
    fun mem _ =>
      let m1 := memWriteU64 mem (p5 + 0) 21
      let m2 := memWriteU64 m1  (p5 + 8) 4
      let m3 := memWriteU64 m2  p2 999999
      (0, m3)
  let sBad : SvmState := { s0 with cpiHandler := badHandler }
  have hCheck :
      (match demoTradeWithMatcherEntry ACC_MEM_LO sBad with
      | .err code sErr =>
        decide (code = Err.invalidInstructionData ∧ sErr.readU64 p2 = 1000 ∧ sErr.readU64 p3 = 500)
      | .ok _ _ => false) = true := by decide +kernel
  cases hEntry : demoTradeWithMatcherEntry ACC_MEM_LO sBad with
  | ok _ _ =>
    rw [hEntry] at hCheck
    cases hCheck
  | err code sErr =>
    rw [hEntry] at hCheck
    obtain ⟨rfl, hP2, hP3⟩ := of_decide_eq_true hCheck
    exact ⟨sErr, hEntry, hP2, hP3⟩

/-! ### 3. Hygiene & Axiom Audit (Both Modules) -/

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslTrailAndMatcher."
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslTrailAndMatcherTest."

end LeanSVM.Verify.DslTrailAndMatcherTest
