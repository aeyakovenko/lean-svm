import LeanSVM.Verify.DslMatcherCpi
import LeanSVM.Verify.DslArith
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.DslMatcherCpiTest

Non-vacuous test suite for `LeanSVM.Verify.DslMatcherCpi` (`lean-svm#128` `#12`):
- Concrete 3-slot `VerifiedMatcherCpiHandler` (`target`, `matcherProg`, `matcherCtx`) with:
  * declarative pre-CPI `Query` + `compute` (`MatcherPayload`) + non-trivial `preWrites` (pending flag),
  * declared `invokeMatcher` CPI with `CounterpartySpec MatcherQuote`,
  * post-CPI `QuoteReader.matcherQuote`, `validate`, `postWrites`, and `DeclEvent`.
- Witnesses exercising `performs_forward`, `performs_backward`, `verify_matcher_contract`,
  foreign-owner preservation, and `MatcherAssumption`-driven settlement.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslMatcherCpiTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward
open LeanSVM.Verify.DslEvent LeanSVM.Verify.DslArith LeanSVM.Verify.DslTrailAndMatcher
open LeanSVM.Verify.DslTrailAndMatcherExt LeanSVM.Verify.DslMatcherCpi

/-- Named counterparty assumption: matcher fills within positive bounded `(price, size)`. -/
def demoQuoteSpec : CounterpartySpec MatcherQuote where
  label    := "DemoMatcherBoundedFill"
  quoteRel := fun _ _ q => 0 < q.price ∧ q.price ≤ 100 ∧ 0 < q.size ∧ q.size ≤ 10

/-- Concrete declarative 3-slot `VerifiedMatcherCpiHandler`:
    slot `0` = writable program-owned target (`[pendingFlag: u64, cash: u64]`),
    slot `1` = executable matcher program, slot `2` = matcher-owned context (`[price: u64, size: u64]`). -/
def demoMatcherHandler : VerifiedMatcherCpiHandler (Fin 3) 16 (UInt64 × UInt64 × UInt64) UInt64 MatcherQuote where
  matcherProg  := 1
  matcherCtx   := 2
  roAccs       := []
  target       := 0
  reserve      := 112
  err          := Err.invalidAccountData
  read         := do
    let w ← Query.writable 0
    Query.check w Err.invalidAccountData
    let own ← Query.same (.owner 0) .program
    Query.check own Err.illegalOwner
    let sz ← Query.size 0
    Query.check (sz >= 16) Err.invalidAccountData
    let cash ← Query.word 0 8
    let maxSize ← Query.arg 0 (by decide)
    let limitPrice ← Query.arg 8 (by decide)
    Pure.pure (cash, maxSize, limitPrice)
  compute      := fun _ => Query.Scalar.pure ⟨0, 16⟩
  preWrites    := fun _ _ => Writes.put 0 1 Writes.nil
  counterparty := demoQuoteSpec
  quoteReader  := QuoteReader.matcherQuote 0 8 Err.invalidAccountData
  validate     := fun pre _ q => do
    let (cash, maxSize, limitPrice) := pre
    DslArith.requirePos q.size Err.invalidInstructionData
    DslArith.requireLe q.size maxSize Err.invalidInstructionData
    DslArith.requirePos q.price Err.invalidInstructionData
    DslArith.requireLe q.price limitPrice Err.invalidInstructionData
    let notional ← DslArith.checkedMul q.price q.size Err.invalidInstructionData
    DslArith.checkedSub cash notional Err.invalidInstructionData
  postWrites   := fun _ _ _ cash' => Writes.put 0 0 (Writes.put 8 cash' Writes.nil)
  event        := fun _ _ q cash' => DeclEvent.of 12 q.price q.size cash' 0

theorem demoMatcherHandler_bounded : demoMatcherHandler.Bounded := by
  intro x _
  simp only [demoMatcherHandler, Bind.bind, Query.bind, Query.writable, Query.check, Query.same,
    Query.size, Query.word, Query.arg, Query.Key.fits, Fits, AccountRegion.fits]
  refine ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨⟨trivial, trivial⟩, fun _ _ =>
    ⟨trivial, fun _ _ => ⟨trivial, fun sz hSzEq => ⟨trivial, fun _ hChk => ?_⟩⟩⟩⟩⟩⟩
  cases hSzEq
  by_cases hGeB : (16 : UInt64) ≤ UInt64.ofNat (x.acct 0).data.size
  · have hGe : (16 : UInt64).toNat ≤ (UInt64.ofNat (x.acct 0).data.size).toNat :=
      UInt64.le_iff_toNat_le.mp hGeB
    have h16 : (16 : UInt64).toNat = 16 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl
    exact ⟨by omega, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩⟩
  · simp [hGeB] at hChk

theorem demoMatcherHandler_safe : demoMatcherHandler.Safe := by
  intro x q a mp out preW postW hEv
  simp only [VerifiedMatcherCpiHandler.evalWithQuote, Bind.bind, Except.bind, Pure.pure, Except.pure] at hEv
  cases hPre : demoMatcherHandler.preEval x with
  | error _ =>
    rw [hPre] at hEv
    cases hEv
  | ok amp =>
    rw [hPre] at hEv
    rcases amp with ⟨a', mp'⟩
    dsimp only at hEv
    cases hVal : (demoMatcherHandler.validate a' mp' q).eval with
    | error _ =>
      rw [hVal] at hEv
      cases hEv
    | ok out' =>
      rw [hVal] at hEv
      cases hEv
      simp only [VerifiedMatcherCpiHandler.preEval, demoMatcherHandler, Bind.bind, Except.bind,
        Pure.pure, Except.pure, Query.bind, Query.writable, Query.check, Query.same, Query.size,
        Query.word, Query.arg, Query.pure, Query.Scalar.pure, Query.Key.get,
        throw, throwThe, MonadExceptOf.throw] at hPre
      split at hPre
      · cases hPre
      · split at hPre
        · cases hPre
        · rename_i hRead
          cases hPre
          split at hRead
          · cases hRead
          · rename_i hWr
            split at hWr
            · rename_i hWrT
              split at hRead
              · cases hRead
              · rename_i hOwn
                split at hOwn
                · rename_i hOwnT
                  split at hRead
                  · cases hRead
                  · rename_i hSz
                    split at hSz
                    · rename_i hSzT
                      have hGe : (16 : UInt64).toNat ≤ (UInt64.ofNat (x.acct 0).data.size).toNat :=
                        UInt64.le_iff_toNat_le.mp (of_decide_eq_true hSzT)
                      rw [UInt64.toNat_ofNat'] at hGe
                      have hMod := Nat.mod_le (x.acct 0).data.size (2 ^ 64)
                      have h16 : (16 : UInt64).toNat = 16 := rfl
                      have h8 : (8 : UInt64).toNat = 8 := rfl
                      have h0 : (0 : UInt64).toNat = 0 := rfl
                      refine ⟨hWrT, of_decide_eq_true hOwnT, fun f hf => ?_, fun f hf => ?_⟩
                      · simp only [demoMatcherHandler, Writes.put, Writes.nil, List.mem_singleton] at hf
                        subst hf
                        change (0 : UInt64).toNat + 8 ≤ (x.acct 0).data.size
                        omega
                      · simp only [demoMatcherHandler, Writes.put, Writes.nil, List.mem_cons,
                          List.not_mem_nil, or_false] at hf
                        rcases hf with rfl | rfl
                        · change (0 : UInt64).toNat + 8 ≤ (x.acct 0).data.size
                          omega
                        · change (8 : UInt64).toNat + 8 ≤ (x.acct 0).data.size
                          omega
                    · cases hSz
                · cases hOwn
            · cases hWr

/-! ### Concrete Non-Vacuous Forward, Backward & Contract Witnesses -/

private def testProgId : Pubkey := ⟨0x101, 0x102, 0x103, 0x104⟩
private def testTargetKey : Pubkey := ⟨0x201, 0x202, 0x203, 0x204⟩
private def testMatcherProgKey : Pubkey := ⟨0x301, 0x302, 0x303, 0x304⟩
private def testMatcherCtxKey : Pubkey := ⟨0x401, 0x402, 0x403, 0x404⟩

private def testTargetData : ByteArray :=
  ByteArray.mk (u64ToLeBytes 0 ++ u64ToLeBytes 1000).toArray

private def testMatcherCtxData : ByteArray :=
  ByteArray.mk (u64ToLeBytes 0 ++ u64ToLeBytes 0).toArray

private def testIx : ByteArray :=
  ByteArray.mk (u64ToLeBytes 10 ++ u64ToLeBytes 100).toArray

private def testChain : Chain where
  accts := fun k =>
    if k = testTargetKey then some ⟨testTargetKey, testProgId, 5000, testTargetData, false⟩
    else if k = testMatcherProgKey then some ⟨testMatcherProgKey, Pubkey.zero, 5000, ByteArray.empty, true⟩
    else if k = testMatcherCtxKey then some ⟨testMatcherCtxKey, testMatcherProgKey, 5000, testMatcherCtxData, false⟩
    else none
  keysConsistent := fun k a h => by
    split at h
    · cases h
      symm
      assumption
    · split at h
      · cases h
        symm
        assumption
      · split at h
        · cases h
          symm
          assumption
        · cases h

private def testMetas : List TxAccMeta :=
  [⟨testTargetKey, true⟩, ⟨testMatcherProgKey, false⟩, ⟨testMatcherCtxKey, true⟩]
private def testIndex : Fin 3 → Fin 3 := id
private theorem testMetas_nodup : (testMetas.map TxAccMeta.key).Nodup := by
  simp [testMetas, testTargetKey, testMatcherProgKey, testMatcherCtxKey]

private def testBundle : TxSlotBundle testChain testMetas [] testIx testProgId 3 :=
  TxBuilderAuto.mkBundle
    (c := testChain) (metas := testMetas) (signers := []) (ix := testIx) (pid := testProgId)
    testMetas_nodup (by decide) (by decide)
    (fun m hm => by
      simp only [testMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl
      · decide
      · decide
      · decide)

private def testInputs : Query.Inputs (Fin 3) := Query.inputs testChain testMetas [] testIx testProgId testIndex
private def testCursor : Query.Cursor (Fin 3) := Query.slotCursor testBundle testIndex
private theorem testNonDup : ∀ i : Fin 3, testBundle.nonDup (testIndex i) = true := fun i => by
  simp [testBundle, TxBuilderAuto.mkBundle, TxCommitFrame.AgaveConstructiveStep.ofBounds, testIndex]

theorem demo_preEval_concrete :
    demoMatcherHandler.preEval testInputs = .ok ((1000, 10, 100), ⟨0, 16⟩) := rfl

/-- For any counterparty-compliant quote `(price ∈ [1..100], size ∈ [1..10])` on `cash = 1000`,
    `demoMatcherHandler.validate` ALWAYS succeeds with `cash' = 1000 - price * size`! -/
theorem demo_validate_of_spec (preMem postMem : Ptr → UInt8) (q : MatcherQuote)
    (hRel : demoQuoteSpec.quoteRel preMem postMem q) :
    ∃ cash', (demoMatcherHandler.validate (1000, 10, 100) ⟨0, 16⟩ q).eval = .ok cash' ∧
      cash' = 1000 - q.price * q.size := by
  obtain ⟨hpPos, hpLe, hsPos, hsLe⟩ := hRel
  have hpPosN : 0 < q.price.toNat := UInt64.lt_iff_toNat_lt.mp hpPos
  have hsPosN : 0 < q.size.toNat := UInt64.lt_iff_toNat_lt.mp hsPos
  have hpLeN : q.price.toNat ≤ 100 := UInt64.le_iff_toNat_le.mp hpLe
  have hsLeN : q.size.toNat ≤ 10 := UInt64.le_iff_toNat_le.mp hsLe
  have hProd : q.price.toNat * q.size.toNat ≤ 1000 := Nat.mul_le_mul hpLeN hsLeN
  have hPNe : q.price ≠ 0 := fun h0 => by
    rw [h0] at hpPos
    exact absurd hpPos (by decide)
  have hSNe : q.size ≠ 0 := fun h0 => by
    rw [h0] at hsPos
    exact absurd hsPos (by decide)
  have h1 : (DslArith.requirePos q.size Err.invalidInstructionData).eval = .ok () :=
    (DslArith.requirePos_eval_ok_iff ..).mpr ⟨hSNe, hsPosN⟩
  have h2 : (DslArith.requireLe q.size 10 Err.invalidInstructionData).eval = .ok () :=
    (DslArith.requireLe_eval_ok_iff ..).mpr ⟨hsLe, hsLeN⟩
  have h3 : (DslArith.requirePos q.price Err.invalidInstructionData).eval = .ok () :=
    (DslArith.requirePos_eval_ok_iff ..).mpr ⟨hPNe, hpPosN⟩
  have h4 : (DslArith.requireLe q.price 100 Err.invalidInstructionData).eval = .ok () :=
    (DslArith.requireLe_eval_ok_iff ..).mpr ⟨hpLe, hpLeN⟩
  have hMulNat : (q.price * q.size).toNat = q.price.toNat * q.size.toNat := by
    rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (by omega)]
  have hMul : (DslArith.checkedMul q.price q.size Err.invalidInstructionData).eval = .ok (q.price * q.size) :=
    (DslArith.checkedMul_eval_ok_iff ..).mpr ⟨by omega, rfl, hMulNat⟩
  have h1000 : (1000 : UInt64).toNat = 1000 := rfl
  have hSubLe : q.price * q.size ≤ 1000 := UInt64.le_iff_toNat_le.mpr (by omega)
  have hSubNat : (1000 - q.price * q.size).toNat = (1000 : UInt64).toNat - (q.price * q.size).toNat :=
    UInt64.toNat_sub_of_le 1000 (q.price * q.size) hSubLe
  have hSub : (DslArith.checkedSub 1000 (q.price * q.size) Err.invalidInstructionData).eval =
      .ok (1000 - q.price * q.size) :=
    (DslArith.checkedSub_eval_ok_iff ..).mpr ⟨by omega, rfl, hSubNat⟩
  refine ⟨1000 - q.price * q.size, ?_, rfl⟩
  change (((DslArith.requirePos q.size Err.invalidInstructionData).eval >>= fun _ =>
    (DslArith.requireLe q.size 10 Err.invalidInstructionData).eval >>= fun _ =>
    (DslArith.requirePos q.price Err.invalidInstructionData).eval >>= fun _ =>
    (DslArith.requireLe q.price 100 Err.invalidInstructionData).eval >>= fun _ =>
    (DslArith.checkedMul q.price q.size Err.invalidInstructionData).eval >>= fun notional =>
    (DslArith.checkedSub 1000 notional Err.invalidInstructionData).eval) = .ok (1000 - q.price * q.size))
  rw [h1]
  simp only [Bind.bind, Except.bind, h2, h3, h4, hMul, hSub]

/-- **Forward Settlement Witness (`performs_forward`)**:
    Given ANY CPI execution `invokeMatcher ... sPreW = .ok () mid` satisfying `MatcherAssumption demoQuoteSpec`,
    `demoMatcherHandler.run` SUCCEEDS forward and settles `cash' = 1000 - q.price * q.size`! -/
theorem demo_performs_forward {s mid : SvmState}
    (hFrame : MemStackOr testBundle.sPre s (fun _ => False))
    (hExec : (Contract.writeWords (AccountView.dataPtr (testCursor.slot 0)) s [(0, 1)]).readU8
      (testCursor.slot 1 + ABI.accIsExecutableOffset) ≠ 0)
    (hNePid : readPubkey (Contract.writeWords (AccountView.dataPtr (testCursor.slot 0)) s [(0, 1)])
      (AccountView.keyPtr (testCursor.slot 1)) ≠
      readPubkey (Contract.writeWords (AccountView.dataPtr (testCursor.slot 0)) s [(0, 1)]) testCursor.pid)
    (hOwn : readPubkey (Contract.writeWords (AccountView.dataPtr (testCursor.slot 0)) s [(0, 1)])
      (AccountView.ownerPtr (testCursor.slot 2)) =
      readPubkey (Contract.writeWords (AccountView.dataPtr (testCursor.slot 0)) s [(0, 1)])
        (AccountView.keyPtr (testCursor.slot 1)))
    (hInv : invokeMatcher 112 (testCursor.slot 1) (testCursor.slot 2) [] (MatcherPayload.toSlice testCursor ⟨0, 16⟩)
      (Contract.writeWords (AccountView.dataPtr (testCursor.slot 0)) s [(0, 1)]) = .ok () mid)
    (hQOk : demoMatcherHandler.quoteReader.ok (testCursor.slot 2) mid.mem)
    (hAssume : MatcherAssumption demoQuoteSpec (demoMatcherHandler.quoteReader.eval (testCursor.slot 2))
      (Contract.writeWords (AccountView.dataPtr (testCursor.slot 0)) s [(0, 1)]).mem mid.mem) :
    let q := demoMatcherHandler.quoteReader.eval (testCursor.slot 2) mid.mem
    ∃ (cash' : UInt64) (post : SvmState),
      demoMatcherHandler.run testCursor s = .ok () post ∧
      cash' = 1000 - q.price * q.size ∧
      post = (DeclEvent.of 12 q.price q.size cash' 0).nextState
        (Contract.writeWords (AccountView.dataPtr (testCursor.slot 0)) mid [(0, 0), (8, cash')]) := by
  obtain ⟨out, post, hRun, _, hCash, hPost⟩ :=
    demoMatcherHandler.performs_forward demoMatcherHandler_bounded
      (fun _ _ q cash' => cash' = 1000 - q.price * q.size)
      testBundle.ixSlice_len_toNat
      (fun hLen => Query.decodeSlots testBundle testIndex testNonDup hFrame hLen)
      demo_preEval_concrete hExec hNePid hOwn hInv hQOk hAssume
      (fun q hRel => demo_validate_of_spec _ _ q hRel)
  exact ⟨out, post, hRun, hCash, hPost⟩

/-- **Foreign Owner Safety Witness**: `matcherContract` never mutates any account owned by another program. -/
theorem demo_matcherContract_foreign (q : MatcherQuote) (otherOwner : Pubkey) (hNe : testProgId ≠ otherOwner) :
    (demoMatcherHandler.matcherContract testInputs q).Foreign otherOwner testProgId :=
  demoMatcherHandler.matcherContract_foreign testInputs q hNe

/-- **Backward + Contract Witness (`verify_matcher_contract`)**: any successful `demoMatcherHandler.run`
    on `testCursor` under `MatcherAssumption` satisfies `matcherContract.Enabled` and exact target bytes. -/
theorem demo_verify_matcher_contract {s post : SvmState}
    (hFrame : MemStackOr testBundle.sPre s (fun _ => False))
    (hTargetNW : (AccountView.dataPtr (testCursor.slot 0)).toNat +
      (testChain.acctOrEmpty testTargetKey).data.size ≤ 2 ^ 64)
    (hTargetPre : ∀ off, off < (testChain.acctOrEmpty testTargetKey).data.size →
      s.mem (AccountView.dataPtr (testCursor.slot 0) + UInt64.ofNat off) =
        byteArrayRead (testChain.acctOrEmpty testTargetKey).data off)
    (hSetup : let sPreW := Contract.writeWords (AccountView.dataPtr (testCursor.slot 0)) s [(0, 1)]
      MatcherCpiSetup sPreW 112 (testCursor.slot 2) [])
    (hTargetOutCtx : let sPreW := Contract.writeWords (AccountView.dataPtr (testCursor.slot 0)) s [(0, 1)]
      ∀ off, off < (testChain.acctOrEmpty testTargetKey).data.size →
        OutsideMatcherCtx sPreW (testCursor.slot 2)
          (AccountView.dataPtr (testCursor.slot 0) + UInt64.ofNat off))
    (hAssume : ∀ mid,
      let sPreW := Contract.writeWords (AccountView.dataPtr (testCursor.slot 0)) s [(0, 1)]
      invokeMatcher 112 (testCursor.slot 1) (testCursor.slot 2) [] (MatcherPayload.toSlice testCursor ⟨0, 16⟩) sPreW =
        .ok () mid →
      MatcherAssumption demoQuoteSpec (demoMatcherHandler.quoteReader.eval (testCursor.slot 2)) sPreW.mem mid.mem)
    (hRun : demoMatcherHandler.run testCursor s = .ok () post) :
    ∃ (mid : SvmState) (cash' : UInt64),
      let sPreW := Contract.writeWords (AccountView.dataPtr (testCursor.slot 0)) s [(0, 1)]
      let q := demoMatcherHandler.quoteReader.eval (testCursor.slot 2) mid.mem
      invokeMatcher 112 (testCursor.slot 1) (testCursor.slot 2) [] (MatcherPayload.toSlice testCursor ⟨0, 16⟩) sPreW =
        .ok () mid ∧
      demoMatcherHandler.evalWithQuote testInputs q =
        .ok ((1000, 10, 100), ⟨0, 16⟩, cash', [(0, 1)], [(0, 0), (8, cash')]) ∧
      demoQuoteSpec.quoteRel sPreW.mem mid.mem q ∧
      (demoMatcherHandler.matcherContract testInputs q).Enabled (fun _ _ => False)
        ⟨testProgId, testMetas, []⟩ testChain.acctOrEmpty := by
  obtain ⟨a, mp, mid, out, hPre, hInv, hEvQ, hRel, hEn, _, _, _⟩ :=
    demoMatcherHandler.verify_matcher_contract
      (c := testChain) (ms := testMetas) (sg := []) (ix := testIx) (pid := testProgId)
      demoMatcherHandler_safe demoMatcherHandler_bounded testIndex
      testBundle.ixSlice_len_toNat
      (fun hLen => Query.decodeSlots testBundle testIndex testNonDup hFrame hLen)
      hTargetNW hTargetPre
      (fun _ _ hP => by
        cases demo_preEval_concrete.symm.trans hP
        exact hSetup)
      (fun _ _ hP => by
        cases demo_preEval_concrete.symm.trans hP
        exact hTargetOutCtx)
      (fun _ _ mid' hP hI => by
        cases demo_preEval_concrete.symm.trans hP
        exact hAssume mid' hI)
      hRun
  have hEq := demo_preEval_concrete.symm.trans hPre
  cases hEq
  exact ⟨mid, out, hInv, hEvQ, hRel, hEn⟩

end LeanSVM.Verify.DslMatcherCpiTest

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslMatcherCpiTest."
