import LeanSVM.Verify.DslTrailAndMatcherExt
import LeanSVM.Verify.DslArith
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.DslTrailAndMatcherExtTest

Non-vacuous end-to-end witnesses for Issue #128 Item #12 (`LeanSVM.Verify.DslTrailAndMatcherExt`):
1. Non-decorative **forward + backward** `MatcherAssumption` witness where `priceBandSpec`
   supplies `90 ≤ q.price` (not checked by `bandMatcherCpi.validate`) AND
   `bandMatcher_backward_settlement` preserves `invokeMatcher`, `validate`,
   `bandSettlementPost`, AND exact final-state writeback equality!
2. Genuine aliased `VerifiedHandlerN.entryWithDup` (`dup_of`) witness (`aliasAllowedHandler`,
   `distinct = [(0, 1)]`, slot 2 = `.dupOf 0`) with BOTH the universal backward theorem AND a
   live concrete Solana `serializeTx` execution where slot 2 literally aliases slot 0 and succeeds!
-/

set_option autoImplicit false

namespace LeanSVM.Verify.DslTrailAndMatcherExtTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
  LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslArith LeanSVM.Verify.DslEvent
  LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.DslTrailAndMatcher
  LeanSVM.Verify.DslTrailAndMatcherExt

/-! ### 1. Non-Decorative Forward + Backward `MatcherAssumption` Witness (#12) -/

/-- Named counterparty price-band assumption: the untrusted matcher always returns a quote
    with `90 ≤ price ≤ 110` and `1 ≤ size ≤ 50`. Notice `bandMatcherCpi.validate` ONLY checks
    upper bounds (`price ≤ maxPrice`, `size ≤ maxSize`) — the lower bound `90 ≤ price` comes
    strictly from `priceBandSpec`, making `MatcherAssumption` non-decorative in BOTH directions! -/
def priceBandSpec : CounterpartySpec MatcherQuote where
  label := "BandMatcher(90<=price<=110, 1<=size<=50)"
  quoteRel := fun _ _ q =>
    (90 : UInt64) ≤ q.price ∧ q.price ≤ 110 ∧ (1 : UInt64) ≤ q.size ∧ q.size ≤ 50

def bandMatcherCpi :
    MatcherCpiRead (Fin 4) 2 (UInt64 × UInt64 × UInt64 × UInt64) (UInt64 × UInt64 × UInt64) where
  matcherProg := 2
  matcherCtx  := 3
  roSlots     := []
  reserve     := 112
  priceOff    := 0
  sizeOff     := 8
  targets     := fun i => if i.val == 0 then 0 else 1
  validate pre q := do
    requireLe q.price pre.2.2.1 9001
    requireLe q.size pre.2.2.2 9002
    let notional ← checkedMul q.price q.size 9003
    let taker' ← checkedSub pre.1 notional 9004
    let lp' ← checkedAdd pre.2.1 notional 9005
    return (notional, taker', lp')
  writes _ _ out i :=
    if i.val == 0 then Writes.put 0 out.2.1 Writes.nil else Writes.put 0 out.2.2 Writes.nil
  event _ _ out := Event.mk 23 out.1 out.2.1 out.2.2 0
  err := 9000

def bandSettlementPost (pre : UInt64 × UInt64 × UInt64 × UInt64)
    (q : MatcherQuote) (out : UInt64 × UInt64 × UInt64) : Prop :=
  (90 : UInt64) ≤ q.price ∧
  out.1.toNat = q.price.toNat * q.size.toNat ∧
  90 ≤ out.1.toNat ∧ out.1.toNat ≤ 5500 ∧
  out.2.1.toNat + out.2.2.toNat = pre.1.toNat + pre.2.1.toNat

/-- **Forward Liveness & Settlement Witness (`matcherCpi_forward_with_assumption`)**. -/
theorem bandMatcher_forward_settlement (p : Query.Cursor (Fin 4)) {s mid : SvmState}
    (hExec : s.readU8 (p.slot 2 + ABI.accIsExecutableOffset) ≠ 0)
    (hNePid : readPubkey s (AccountView.keyPtr (p.slot 2)) ≠ readPubkey s p.pid)
    (hOwn : readPubkey s (AccountView.ownerPtr (p.slot 3)) = readPubkey s (AccountView.keyPtr (p.slot 2)))
    (hInv : invokeMatcher 112 (p.slot 2) (p.slot 3) [] p.ix s = .ok () mid)
    (hLenP : mid.readU64 (p.slot 3 + ABI.accDataLenOffset) ≥ 8)
    (hLenS : mid.readU64 (p.slot 3 + ABI.accDataLenOffset) ≥ 16)
    (hAssume : MatcherAssumption priceBandSpec (matcherReadQuote bandMatcherCpi p) s.mem mid.mem) :
    let pre : UInt64 × UInt64 × UInt64 × UInt64 := (10000, 2000, 110, 50)
    ∃ out post, bandMatcherCpi.run p pre s = .ok () post ∧
      bandSettlementPost pre (matcherReadQuote bandMatcherCpi p mid.mem) out := by
  let pre : UInt64 × UInt64 × UInt64 × UInt64 := (10000, 2000, 110, 50)
  obtain ⟨out, post, hRun, _, hPost, _⟩ :=
    matcherCpi_forward_with_assumption bandMatcherCpi priceBandSpec bandSettlementPost
      p pre hExec hNePid hOwn hInv hLenP hLenS hAssume (fun q ⟨hLoP, hHiP, hLoS, hHiS⟩ => by
        have hPN : 90 ≤ q.price.toNat ∧ q.price.toNat ≤ 110 :=
          ⟨UInt64.le_iff_toNat_le.mp hLoP, UInt64.le_iff_toNat_le.mp hHiP⟩
        have hSN : 1 ≤ q.size.toNat ∧ q.size.toNat ≤ 50 :=
          ⟨UInt64.le_iff_toNat_le.mp hLoS, UInt64.le_iff_toNat_le.mp hHiS⟩
        have hMulLe : q.price.toNat * q.size.toNat ≤ 5500 := by
          have := Nat.mul_le_mul hPN.2 hSN.2
          omega
        have hMulGe : 90 ≤ q.price.toNat * q.size.toNat := by
          have := Nat.mul_le_mul hPN.1 hSN.1
          omega
        have hMulLt : q.price.toNat * q.size.toNat < 2 ^ 64 := by omega
        have hNotEq : (q.price * q.size).toNat = q.price.toNat * q.size.toNat := by
          rw [UInt64.toNat_mul, Nat.mod_eq_of_lt hMulLt]
        have h10k : (10000 : UInt64).toNat = 10000 := rfl
        have h2k : (2000 : UInt64).toNat = 2000 := rfl
        have hSubEq : ((10000 : UInt64) - q.price * q.size).toNat = 10000 - (q.price * q.size).toNat :=
          UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
        have hAddEq : ((2000 : UInt64) + q.price * q.size).toNat = 2000 + (q.price * q.size).toNat := by
          rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega), h2k]
        have hVal : (bandMatcherCpi.validate pre q).eval =
            .ok (q.price * q.size, (10000 : UInt64) - q.price * q.size, (2000 : UInt64) + q.price * q.size) := by
          dsimp only [bandMatcherCpi, pre]
          have h1 := (requireLe_eval_ok_iff q.price 110 9001 ()).mpr ⟨hHiP, UInt64.le_iff_toNat_le.mp hHiP⟩
          have h2 := (requireLe_eval_ok_iff q.size 50 9002 ()).mpr ⟨hHiS, UInt64.le_iff_toNat_le.mp hHiS⟩
          have h3 := (checkedMul_eval_ok_iff q.price q.size 9003 _).mpr ⟨hMulLt, rfl, hNotEq⟩
          have h4 := (checkedSub_eval_ok_iff 10000 (q.price * q.size) 9004 _).mpr ⟨by omega, rfl, hSubEq⟩
          have h5 := (checkedAdd_eval_ok_iff 2000 (q.price * q.size) 9005 _).mpr ⟨by omega, rfl, hAddEq⟩
          simp only [Bind.bind, Scalar.bind, Pure.pure, Scalar.pure, Except.bind, h1, h2, h3, h4, h5]
        refine ⟨(q.price * q.size, (10000 : UInt64) - q.price * q.size,
                 (2000 : UInt64) + q.price * q.size), hVal, hLoP, hNotEq, ?_, ?_, ?_⟩
        · dsimp only
          omega
        · dsimp only
          omega
        · dsimp only [pre]
          rw [hSubEq, hAddEq, h10k, h2k]
          omega)
  exact ⟨out, post, hRun, hPost⟩

/-- **Backward Validation Witness (`matcherCpi_backward_with_assumption`)**:
    Preserves the invocation (`invokeMatcher`), quote validation (`validate`), joint settlement
    invariant (`bandSettlementPost`), AND exact final-state writeback equality! -/
theorem bandMatcher_backward_settlement (p : Query.Cursor (Fin 4))
    (pre : UInt64 × UInt64 × UInt64 × UInt64) {s post : SvmState}
    (hSetup : MatcherCpiSetup s 112 (p.slot 3) [])
    (hAssume : ∀ mid, invokeMatcher 112 (p.slot 2) (p.slot 3) [] p.ix s = .ok () mid →
      MatcherAssumption priceBandSpec (matcherReadQuote bandMatcherCpi p) s.mem mid.mem)
    (hRun : bandMatcherCpi.run p pre s = .ok () post) :
    ∃ (mid : SvmState) (out : UInt64 × UInt64 × UInt64),
      let q := matcherReadQuote bandMatcherCpi p mid.mem
      invokeMatcher 112 (p.slot 2) (p.slot 3) [] p.ix s = .ok () mid ∧
      (bandMatcherCpi.validate pre q).eval = .ok out ∧
      bandSettlementPost pre q out ∧
      post = (bandMatcherCpi.event pre q out).nextState
        (writeWordsN 2 (fun i => AccountView.dataPtr (p.slot (bandMatcherCpi.targets i)))
          (fun i => (bandMatcherCpi.writes pre q out i).words) mid) := by
  obtain ⟨_, _, _, mid, out, hInv, _, _, hVal, hPost, hFinal⟩ :=
    matcherCpi_backward_with_assumption bandMatcherCpi priceBandSpec bandSettlementPost
      p pre hSetup hAssume (fun _ q out ⟨hLoP, hHiP, hLoS, hHiS⟩ hVal => by
        unfold bandMatcherCpi at hVal
        dsimp only [Bind.bind, Scalar.bind, Pure.pure, Scalar.pure] at hVal
        obtain ⟨_, _, hVal⟩ := (succeeds_bind ..).mp hVal
        obtain ⟨_, _, hVal⟩ := (succeeds_bind ..).mp hVal
        obtain ⟨n, hMul, hVal⟩ := (succeeds_bind ..).mp hVal
        obtain ⟨t', hSub, hVal⟩ := (succeeds_bind ..).mp hVal
        obtain ⟨l', hAdd, hRet⟩ := (succeeds_bind ..).mp hVal
        obtain ⟨_, rfl, hNotEq⟩ := (checkedMul_eval_ok_iff q.price q.size 9003 n).mp hMul
        obtain ⟨_, rfl, hSubEq⟩ := (checkedSub_eval_ok_iff pre.1 (q.price * q.size) 9004 t').mp hSub
        obtain ⟨_, rfl, hAddEq⟩ := (checkedAdd_eval_ok_iff pre.2.1 (q.price * q.size) 9005 l').mp hAdd
        cases hRet
        have hPN : 90 ≤ q.price.toNat ∧ q.price.toNat ≤ 110 :=
          ⟨UInt64.le_iff_toNat_le.mp hLoP, UInt64.le_iff_toNat_le.mp hHiP⟩
        have hSN : 1 ≤ q.size.toNat ∧ q.size.toNat ≤ 50 :=
          ⟨UInt64.le_iff_toNat_le.mp hLoS, UInt64.le_iff_toNat_le.mp hHiS⟩
        have hGe : 90 ≤ (q.price * q.size).toNat := by
          have := Nat.mul_le_mul hPN.1 hSN.1
          omega
        have hLe : (q.price * q.size).toNat ≤ 5500 := by
          have := Nat.mul_le_mul hPN.2 hSN.2
          omega
        refine ⟨hLoP, hNotEq, hGe, hLe, ?_⟩
        rw [hSubEq, hAddEq]
        omega) hRun
  exact ⟨mid, out, hInv, hVal, hPost, hFinal⟩

/-! ### 2. Genuine Aliased `dup_of` Role Witness for `VerifiedHandlerN` (#10 / #12) -/

private def kPid : Pubkey := ⟨0x11, 0x12, 0x13, 0x14⟩
private def kA   : Pubkey := ⟨0x21, 0x22, 0x23, 0x24⟩
private def kB   : Pubkey := ⟨0x31, 0x32, 0x33, 0x34⟩

private def acctSpec3 : AccountSpec (Fin 3) :=
  { writable := true, owner := .program, minSize := 16 }

def dupRoles3 : Fin 3 → DupRole
  | ⟨0, _⟩ => .distinct
  | ⟨1, _⟩ => .distinct
  | ⟨2, _⟩ => .dupOf 0

theorem dupRoles3_wf : DupRole.WellFormed dupRoles3 := by
  intro i
  rcases i with ⟨v, hv⟩
  match v, hv with
  | 0, _ | 1, _ => trivial
  | 2, _ => exact ⟨show (0 : Nat) < 2 from by decide, rfl⟩

/-- 2-target, 3-slot `VerifiedHandlerN` where slot 2 is read-only and ALLOWED to alias slot 0
    (`distinct := [(0, 1)]` only!): checks `amt ≤ cap` (word 0 of slot 2) and transfers `amt`
    from slot 0 to slot 1. -/
def aliasAllowedHandler :
    VerifiedHandlerN 2 (Fin 3) 8 (UInt64 × UInt64 × UInt64 × UInt64) (UInt64 × UInt64) where
  targets := fun i => if i.val == 0 then 0 else 1
  specs := [(0, acctSpec3), (1, acctSpec3), (2, { owner := .program, minSize := 16 })]
  distinct := [(0, 1)]
  read := do
    let a ← Query.word 0 0
    let b ← Query.word 1 0
    let cap ← Query.word 2 0
    let amt ← Query.arg 0
    return (a, b, cap, amt)
  compute r _ := do
    requireLe r.2.2.2 r.2.2.1 8001
    let a' ← checkedSub r.1 r.2.2.2
    let b' ← checkedAdd r.2.1 r.2.2.2
    return (a', b')
  fields i _ _ res :=
    if i.val == 0 then Writes.put 0 res.1 Writes.nil else Writes.put 0 res.2 Writes.nil
  event _ _ res := Event.mk 4 res.1 res.2 0 0

/-- Universal backward theorem for `aliasAllowedHandler.entryWithDup dupRoles3`. -/
theorem aliasAllowed_entryWithDup_backward (bound : aliasAllowedHandler.toUpdateN.Bounded)
    {s w post : SvmState} {input : Ptr} {specs : List SerializedAccSpec} {ixLen dupErr : UInt64}
    {clock : SolanaM UInt64} {slot : UInt64}
    (hv : ValidSerializedInput s input specs ixLen) (time : clock s = .ok slot w)
    (hOk : aliasAllowedHandler.entryWithDup dupRoles3 clock dupErr input s = .ok () post) :
    ∃ (hn : 3 ≤ specs.length) (accs : Fin 3 → AccountView),
      let cur : Query.Cursor (Fin 3) :=
        Query.Cursor.fixed accs { ptr := afterAccsPtr input specs + 8, len := ixLen }
         (afterAccsPtr input specs + 8 + ixLen)
      aliasAllowedHandler.run clock cur s = .ok () post ∧
      (∀ i : Fin 3, ResolvedSlotOk input specs hn dupRoles3 i (accs i)) ∧
      ∀ (x : Query.Inputs (Fin 3)),
        cur.ix.len.toNat = x.ix.size →
        (8 ≤ x.ix.size → Query.Decodes 8 x cur s) →
        aliasAllowedHandler.PostSpec x slot w post
          (fun i => AccountView.dataPtr (cur.slot (aliasAllowedHandler.targets i))) :=
  verifiedHandlerN_entryWithDup_backward_ok aliasAllowedHandler bound (by decide) dupRoles3_wf
    hv time hOk

private def mkAcctData (bal : UInt64) : ByteArray :=
  ⟨(u64ToLeBytes bal ++ u64ToLeBytes 0).toArray⟩

private def dupAliasMetas : List TxAccMeta :=
  [⟨kA, true⟩, ⟨kB, true⟩, ⟨kA, false⟩]

private def dupAliasChain : Chain where
  accts := fun k =>
    if k == kA then some ⟨kA, kPid, 1000, mkAcctData 50, false⟩
    else if k == kB then some ⟨kB, kPid, 1000, mkAcctData 50, false⟩
    else none
  slot := 42
  keysConsistent := by
    intro k a h
    by_cases h1 : k == kA
    · simp only [h1, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact (beq_iff_eq.mp h1).symm
    · by_cases h2 : k == kB
      · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
        subst h
        exact (beq_iff_eq.mp h2).symm
      · simp [h1, h2] at h

private def dupAliasIx : ByteArray := ⟨(u64ToLeBytes 10).toArray⟩

/-- Live concrete aliased execution witness: slot 2 is a REAL Solana duplicate of slot 0
    (`isDup = true`, marker byte `= 0`), and `aliasAllowedHandler.entryWithDup dupRoles3`
    SUCCEEDS, writing `kA: 50 -> 40` and `kB: 50 -> 60`! -/
theorem aliasAllowed_live_aliased_succeeds :
    let s0 := serializeTx dupAliasChain dupAliasMetas [] dupAliasIx kPid
    let specs := txAccSpecs dupAliasChain dupAliasMetas []
    (specs[2]'(by decide)).isDup = true ∧
    match aliasAllowedHandler.entryWithDup dupRoles3 (pure 42) Err.invalidAccountData ACC_MEM_LO s0 with
    | .err _ _ => False
    | .ok () post =>
      post.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) = 40 ∧
      post.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) = 60 := by
  refine ⟨by decide, ?_⟩
  let s0 := serializeTx dupAliasChain dupAliasMetas [] dupAliasIx kPid
  let specs := txAccSpecs dupAliasChain dupAliasMetas []
  have hRun : (match aliasAllowedHandler.entryWithDup dupRoles3 (pure 42)
      Err.invalidAccountData ACC_MEM_LO s0 with
    | .err _ _ => false
    | .ok () post =>
      (post.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) == 40) &&
      (post.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) == 60)) = true := by
    decide +kernel
  cases h : aliasAllowedHandler.entryWithDup dupRoles3 (pure 42) Err.invalidAccountData ACC_MEM_LO s0 with
  | err _ _ =>
    rw [h] at hRun
    exact Bool.noConfusion hRun
  | ok u post =>
    cases u
    rw [h] at hRun
    simp only [Bool.and_eq_true, beq_iff_eq] at hRun
    exact hRun

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslTrailAndMatcherExt."
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslTrailAndMatcherExtTest."

end LeanSVM.Verify.DslTrailAndMatcherExtTest
