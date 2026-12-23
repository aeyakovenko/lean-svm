import LeanSVM.Verify.DslForLegs
import LeanSVM.Compiler.CertifyDriver
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.DslForLegsTest

Non-vacuous soundness, read-after-write, and strict 0-heap sBPF v3 certification tests for
`lean-svm#139` (`LeanSVM.Verify.DslForLegs`):
1. Core Op 7 `withdrawClock`-style `forLegsAll` with `TrailRole.trailMarket` (`key = leg.market`,
   owner, minSize, magic) + freshness check on active legs (skipping inactive legs).
2. Vault NAV-style `forLegsSum` (`List.foldl` sum over `List.range`), BOTH with
   `TrailRole.trailMarket` (`navSumQuery`) AND table-only (`navTableSumQuery`).
3. Mutating leg loop read-after-write (`writesForLegs_readAfterWrite` &
   `runForLegsWrite_eq_writeWords`), plus state-dependent sequential leg mutation
   (`runForLegsMut`, `runForLegsMut_inv_frame`, `runForLegsMutList_slot_preserves_other`,
   `runForLegsMutList_err_of_step_err`) with BOTH succeeding and rejecting paths.
4. Strict 0-heap certification (`compileEntrypointCertifiedStrict`, `heapBytes = 0`,
   `lowerValid = true`) for a `.trailMarket` `forLegsAll` handler, a `forLegsSum` handler,
   AND a state-dependent mutating `runForLegsMut` handler (`forLegsMutEntry`).
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslForLegsTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslLoop LeanSVM.Verify.DslEvent
open LeanSVM.Verify.DslBranch LeanSVM.Verify.DslForLegs

/-! ### 1. Shared 2-Leg Table + Trailing Market Layout -/

/-- 2-leg table in account 0 starting at byte 32, stride 48:
    - offset 0 (u64): `openFlag` (`1` = active, `0` = closed)
    - offset 8 (u64): `pnl` / `margin`
    - offset 16 (32B): `marketKey` -/
def legsTable2 : SlotTable (Fin 3) := SlotTable.mk' 0 32 48 2

def MKT_MAGIC : UInt64 := 0x4D4B543030303031

def pflSpec : AccountSpec (Fin 3) :=
  { writable := true, owner := .program, minSize := 128 }

def mktSpec : AccountSpec (Fin 3) :=
  { owner := .program, minSize := 24, magic := some (0, MKT_MAGIC) }

/-- Map leg 0 → trailing account 1, leg 1 → trailing account 2. -/
@[inline] def trailSlot2 (j : Fin 2) : Fin 3 :=
  match j.val with
  | 0 => 1
  | _ => 2

@[inline] def legMarketRole2 : TrailRole (Fin 3) 2 :=
  .trailMarket 16 trailSlot2 mktSpec 9001

@[inline] def isLegOpen (j : Fin 2) : Query (Fin 3) 8 Bool := do
  let flag ← legsTable2.word j 0
  return flag != 0

/-- Core Op 7-style freshness pre-stage: for each open leg `j`, verify trailing market account
    `trailSlot2 j` matches `leg.market`, has valid owner/size/magic, and has
    `market.lastSlot >= minSlot`. -/
@[inline] def freshLegsCheck (minSlot : UInt64) : Query (Fin 3) 8 Unit :=
  forLegsAll legsTable2 isLegOpen legMarketRole2 fun _ mRole =>
    match mRole with
    | none => Query.pure ()
    | some r => do
      let mktSlot ← Query.word r 8
      Query.check (mktSlot >= minSlot) 9002

/-- Vault NAV-style sum across active legs, reading each leg's `pnl` + its market's `bonus`. -/
@[inline] def navSumQuery : Query (Fin 3) 8 UInt64 :=
  forLegsSum legsTable2 isLegOpen legMarketRole2 fun j mRole =>
    match mRole with
    | none => Query.pure 0
    | some r => do
      let legPnl ← legsTable2.word j 8
      let mktBonus ← Query.word r 16
      return legPnl + mktBonus

/-- Pure table-only Vault NAV sum across active legs (zero trailing-account overhead). -/
@[inline] def navTableSumQuery : Query (Fin 3) 8 UInt64 :=
  forLegsSum legsTable2 isLegOpen .none fun j _ => legsTable2.word j 8

/-! ### 2. Concrete Non-Vacuous Soundness & Read-After-Write Witnesses -/

private def pkPfl : Pubkey := ⟨1, 0, 0, 0⟩
private def pkMkt0 : Pubkey := ⟨2, 0, 0, 0⟩
private def pkMkt1 : Pubkey := ⟨3, 0, 0, 0⟩
private def pkPid : Pubkey := ⟨99, 0, 0, 0⟩

private def wordByte (v : UInt64) (k : Nat) : UInt8 :=
  (v >>> UInt64.ofNat (k * 8)).toUInt8

private def pkByte (m : Pubkey) (k : Nat) : UInt8 :=
  if k < 8 then wordByte m.w0 k
  else if k < 16 then wordByte m.w1 (k - 8)
  else if k < 24 then wordByte m.w2 (k - 16)
  else wordByte m.w3 (k - 24)

private def mkPflData (f0 p0 : UInt64) (m0 : Pubkey) (f1 p1 : UInt64) (m1 : Pubkey) : ByteArray :=
  ByteArray.mk (Array.ofFn fun i : Fin 128 =>
    if i.val < 32 then 0
    else if i.val < 40 then wordByte f0 (i.val - 32)
    else if i.val < 48 then wordByte p0 (i.val - 40)
    else if i.val < 80 then pkByte m0 (i.val - 48)
    else if i.val < 88 then wordByte f1 (i.val - 80)
    else if i.val < 96 then wordByte p1 (i.val - 88)
    else pkByte m1 (i.val - 96))

private def mkMktData (lastSlot bonus : UInt64) : ByteArray :=
  ByteArray.mk (Array.ofFn fun i : Fin 24 =>
    if i.val < 8 then wordByte MKT_MAGIC i.val
    else if i.val < 16 then wordByte lastSlot (i.val - 8)
    else wordByte bonus (i.val - 16))

private def mkInputs (f0 p0 f1 p1 slot0 bonus0 slot1 bonus1 : UInt64) : Query.Inputs (Fin 3) :=
  let key : Fin 3 → Pubkey := fun i =>
    match i.val with | 0 => pkPfl | 1 => pkMkt0 | _ => pkMkt1
  let acct : Fin 3 → ChainAcct := fun i =>
    match i.val with
    | 0 => ⟨pkPfl, pkPid, 1000, mkPflData f0 p0 pkMkt0 f1 p1 pkMkt1, false⟩
    | 1 => ⟨pkMkt0, pkPid, 1000, mkMktData slot0 bonus0, false⟩
    | _ => ⟨pkMkt1, pkPid, 1000, mkMktData slot1 bonus1, false⟩
  ⟨key, acct, fun i => i.val == 0, fun _ => false, ByteArray.mk (u64ToLeBytes 50).toArray, pkPid, []⟩

private theorem byteArrayRead_ofFn {n : Nat} (f : Fin n → UInt8) (k : Nat) (hk : k < n) :
    byteArrayRead (ByteArray.mk (Array.ofFn f)) k = f ⟨k, hk⟩ := by
  unfold byteArrayRead
  have hSz : k < (ByteArray.mk (Array.ofFn f)).size := by simp [ByteArray.size, hk]
  rw [dite_eq_left hSz]
  exact Array.getElem_ofFn (h := by simp [hk])

private theorem readWord_ofFn {n : Nat} (f : Fin n → UInt8) (off : Nat) (v : UInt64)
    (hEnd : off + 8 ≤ n)
    (hBytes : ∀ j : Nat, (hj : j < 8) → f ⟨off + j, by omega⟩ = wordByte v j) :
    byteArrayReadU64 (ByteArray.mk (Array.ofFn f)) off = v := by
  let st := SvmState.empty.writeU64 0 v
  have hAt : ∀ j : Nat, j < 8 →
      byteArrayRead (ByteArray.mk (Array.ofFn f)) (off + j) = st.mem (UInt64.ofNat j) := by
    intro j hj
    have hM := DslStageCheckKit.writeU64_mem_at SvmState.empty 0 v hj
    rw [UInt64.zero_add] at hM
    exact ((byteArrayRead_ofFn f (off + j) (by omega)).trans (hBytes j hj)).trans hM.symm
  have h0 := hAt 0 (by omega)
  rw [Nat.add_zero] at h0
  have hEq : byteArrayReadU64 (ByteArray.mk (Array.ofFn f)) off = st.readU64 0 := by
    unfold byteArrayReadU64 byteArrayReadU32 SvmState.readU64 SvmState.readU32
    dsimp only
    rw [h0, hAt 1 (by omega), hAt 2 (by omega), hAt 3 (by omega),
      hAt 4 (by omega), show off + 4 + 1 = off + 5 by omega, hAt 5 (by omega),
      show off + 4 + 2 = off + 6 by omega, hAt 6 (by omega),
      show off + 4 + 3 = off + 7 by omega, hAt 7 (by omega)]
    rfl
  exact hEq.trans (readU64_writeU64_same' SvmState.empty 0 v)

private theorem readPflWord (f0 p0 f1 p1 : UInt64) (m0 m1 : Pubkey) :
    byteArrayReadU64 (mkPflData f0 p0 m0 f1 p1 m1) 32 = f0 ∧
    byteArrayReadU64 (mkPflData f0 p0 m0 f1 p1 m1) 40 = p0 ∧
    byteArrayReadU64 (mkPflData f0 p0 m0 f1 p1 m1) 80 = f1 ∧
    byteArrayReadU64 (mkPflData f0 p0 m0 f1 p1 m1) 88 = p1 ∧
    byteArrayReadPubkey (mkPflData f0 p0 m0 f1 p1 m1) 48 = m0 := by
  have hW : ∀ off v, off + 8 ≤ 128 →
      (∀ j : Nat, j < 8 →
        (if off + j < 32 then (0 : UInt8)
         else if off + j < 40 then wordByte f0 (off + j - 32)
         else if off + j < 48 then wordByte p0 (off + j - 40)
         else if off + j < 80 then pkByte m0 (off + j - 48)
         else if off + j < 88 then wordByte f1 (off + j - 80)
         else if off + j < 96 then wordByte p1 (off + j - 88)
         else pkByte m1 (off + j - 96)) = wordByte v j) →
      byteArrayReadU64 (mkPflData f0 p0 m0 f1 p1 m1) off = v :=
    fun off v hEnd hB => readWord_ofFn _ off v hEnd (fun j hj => hB j hj)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact hW 32 f0 (by omega) (fun j hj => by
      simp [show ¬ (32 + j < 32) by omega, show 32 + j < 40 by omega])
  · exact hW 40 p0 (by omega) (fun j hj => by
      simp [show ¬ (40 + j < 32) by omega, show ¬ (40 + j < 40) by omega,
        show 40 + j < 48 by omega])
  · exact hW 80 f1 (by omega) (fun j hj => by
      simp [show ¬ (80 + j < 32) by omega, show ¬ (80 + j < 40) by omega,
        show ¬ (80 + j < 48) by omega, show ¬ (80 + j < 80) by omega,
        show 80 + j < 88 by omega])
  · exact hW 88 p1 (by omega) (fun j hj => by
      simp [show ¬ (88 + j < 32) by omega, show ¬ (88 + j < 40) by omega,
        show ¬ (88 + j < 48) by omega, show ¬ (88 + j < 80) by omega,
        show ¬ (88 + j < 88) by omega, show 88 + j < 96 by omega])
  · unfold byteArrayReadPubkey
    cases m0 with
    | mk w0 w1 w2 w3 =>
      congr 1
      · exact hW 48 w0 (by omega) (fun j hj => by
          simp [pkByte, show ¬ (48 + j < 32) by omega, show ¬ (48 + j < 40) by omega,
            show ¬ (48 + j < 48) by omega, show 48 + j < 80 by omega, hj])
      · exact hW 56 w1 (by omega) (fun j hj => by
          simp [pkByte, show ¬ (56 + j < 32) by omega, show ¬ (56 + j < 40) by omega,
            show ¬ (56 + j < 48) by omega, show 56 + j < 80 by omega,
            show ¬ (56 + j - 48 < 8) by omega, show 56 + j - 48 < 16 by omega,
            show 56 + j - 48 - 8 = j by omega])
      · exact hW 64 w2 (by omega) (fun j hj => by
          simp [pkByte, show ¬ (64 + j < 32) by omega, show ¬ (64 + j < 40) by omega,
            show ¬ (64 + j < 48) by omega, show 64 + j < 80 by omega,
            show ¬ (64 + j - 48 < 8) by omega, show ¬ (64 + j - 48 < 16) by omega,
            show 64 + j - 48 < 24 by omega, show 64 + j - 48 - 16 = j by omega])
      · exact hW 72 w3 (by omega) (fun j hj => by
          simp [pkByte, show ¬ (72 + j < 32) by omega, show ¬ (72 + j < 40) by omega,
            show ¬ (72 + j < 48) by omega, show 72 + j < 80 by omega,
            show ¬ (72 + j - 48 < 8) by omega, show ¬ (72 + j - 48 < 16) by omega,
            show ¬ (72 + j - 48 < 24) by omega, show 72 + j - 48 - 24 = j by omega])

private theorem readMktWord (lastSlot bonus : UInt64) :
    byteArrayReadU64 (mkMktData lastSlot bonus) 0 = MKT_MAGIC ∧
    byteArrayReadU64 (mkMktData lastSlot bonus) 8 = lastSlot ∧
    byteArrayReadU64 (mkMktData lastSlot bonus) 16 = bonus := by
  refine ⟨readWord_ofFn _ 0 MKT_MAGIC (by omega) (fun j hj => by simp [hj]),
    readWord_ofFn _ 8 lastSlot (by omega) (fun j hj => by
      simp [show ¬ (8 + j < 8) by omega, show 8 + j < 16 by omega]),
    readWord_ofFn _ 16 bonus (by omega) (fun j hj => by
      simp [show ¬ (16 + j < 8) by omega, show ¬ (16 + j < 16) by omega])⟩

/-- Non-vacuous witness using `forLegsAll_eval_ok_iff`: `forLegsAll` succeeds when active leg 0
    is fresh (`slot0 = 60 >= 50`) even though inactive leg 1 has a stale market
    (`slot1 = 10 < 50`), AND rejects when active leg 0 is stale (`slot0 = 20 < 50`). -/
theorem witness_forLegsAll_fresh_and_stale :
    (freshLegsCheck 50).eval (mkInputs 1 100 0 999 60 25 10 77) = .ok () ∧
    (freshLegsCheck 50).eval (mkInputs 1 100 0 999 20 25 10 77) ≠ .ok () := by
  obtain ⟨hFlag0, _, hFlag1, _, hKey0⟩ := readPflWord 1 100 0 999 pkMkt0 pkMkt1
  obtain ⟨hMag60, hSlot60, _⟩ := readMktWord 60 25
  obtain ⟨_, hSlot20, _⟩ := readMktWord 20 25
  have hAct : ∀ s0 (j : Fin 2),
      (isLegOpen j).eval (mkInputs 1 100 0 999 s0 25 10 77) = .ok (j.val == 0) := by
    intro s0 j
    rcases j with ⟨k, hk⟩
    have hCases : k = 0 ∨ k = 1 := by omega
    rcases hCases with rfl | rfl
    · change Except.ok (byteArrayReadU64 (mkPflData 1 100 pkMkt0 0 999 pkMkt1) 32 != 0) = .ok true
      rw [hFlag0]
      rfl
    · change Except.ok (byteArrayReadU64 (mkPflData 1 100 pkMkt0 0 999 pkMkt1) 80 != 0) = .ok false
      rw [hFlag1]
      rfl
  constructor
  · rw [freshLegsCheck, forLegsAll_eval_ok_iff legsTable2 isLegOpen legMarketRole2 _
      (fun j => j.val == 0) _ (hAct 60)]
    intro j hj
    have hj0 : j = ⟨0, by decide⟩ := Fin.ext (eq_of_beq hj)
    subst hj0
    refine ⟨⟨hKey0, ?_⟩, ?_⟩
    · refine {
        writable := fun h => (by cases h), signer := fun h => (by cases h), owner := rfl
        minSize := fun _ => (by decide), magic := fun off exp hm => ?_, tag := fun _ _ ht => (by cases ht)
        lamports := (fun _ => by decide) }
      simp only [mktSpec, Option.some.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      exact hMag60
    · change (if byteArrayReadU64 (mkMktData 60 25) 8 >= 50 then Except.ok ()
        else Except.error 9002) = Except.ok ()
      rw [hSlot60]
      rfl
  · intro hOk
    rw [freshLegsCheck, forLegsAll_eval_ok_iff legsTable2 isLegOpen legMarketRole2 _
      (fun j => j.val == 0) _ (hAct 20)] at hOk
    have h0 := (hOk ⟨0, by decide⟩ rfl).2
    change (if byteArrayReadU64 (mkMktData 20 25) 8 >= 50 then Except.ok ()
      else Except.error 9002) = Except.ok () at h0
    rw [hSlot20] at h0
    cases h0

/-- Non-vacuous witness using `forLegsSum_eval`: `forLegsSum` folds active legs via `List.foldl`
    over `List.range 2` (leg 0 active: `100`, leg 1 active: `40`, total = `140`,
    and when leg 1 is inactive, total = `100`). -/
theorem witness_forLegsSum_nav :
    navTableSumQuery.eval (mkInputs 1 100 1 40 60 25 60 35) = .ok 140 ∧
    navTableSumQuery.eval (mkInputs 1 100 0 40 60 25 60 35) = .ok 100 := by
  obtain ⟨h10, h1p0, h11, h1p1, _⟩ := readPflWord 1 100 1 40 pkMkt0 pkMkt1
  obtain ⟨h00, h0p0, h01, _, _⟩ := readPflWord 1 100 0 40 pkMkt0 pkMkt1
  have hCnt : legsTable2.count = 2 := rfl
  constructor
  · rw [navTableSumQuery, forLegsSum_eval legsTable2 isLegOpen .none _ 0 _
      (fun _ => true) (fun j => if j == 0 then 100 else 40)]
    · rfl
    · intro j
      rcases j with ⟨k, hk⟩
      have hCases : k = 0 ∨ k = 1 := by omega
      rcases hCases with rfl | rfl
      · change Except.ok (byteArrayReadU64 (mkPflData 1 100 pkMkt0 1 40 pkMkt1) 32 != 0) = .ok true
        rw [h10]
        rfl
      · change Except.ok (byteArrayReadU64 (mkPflData 1 100 pkMkt0 1 40 pkMkt1) 80 != 0) = .ok true
        rw [h11]
        rfl
    · intro _ _
      trivial
    · intro j _
      rcases j with ⟨k, hk⟩
      have hCases : k = 0 ∨ k = 1 := by omega
      rcases hCases with rfl | rfl
      · change Except.ok (byteArrayReadU64 (mkPflData 1 100 pkMkt0 1 40 pkMkt1) 40) = .ok 100
        rw [h1p0]
      · change Except.ok (byteArrayReadU64 (mkPflData 1 100 pkMkt0 1 40 pkMkt1) 88) = .ok 40
        rw [h1p1]
  · rw [navTableSumQuery, forLegsSum_eval legsTable2 isLegOpen .none _ 0 _
      (fun j => j == 0) (fun _ => 100)]
    · rfl
    · intro j
      rcases j with ⟨k, hk⟩
      have hCases : k = 0 ∨ k = 1 := by omega
      rcases hCases with rfl | rfl
      · change Except.ok (byteArrayReadU64 (mkPflData 1 100 pkMkt0 0 40 pkMkt1) 32 != 0) = .ok true
        rw [h00]
        rfl
      · change Except.ok (byteArrayReadU64 (mkPflData 1 100 pkMkt0 0 40 pkMkt1) 80 != 0) = .ok false
        rw [h01]
        rfl
    · intro _ _
      trivial
    · intro j hj
      have hj0 : j = ⟨0, by decide⟩ := Fin.ext (eq_of_beq hj)
      subst hj0
      change Except.ok (byteArrayReadU64 (mkPflData 1 100 pkMkt0 0 40 pkMkt1) 40) = .ok 100
      rw [h0p0]

/-- Non-vacuous witness wiring `navSumQuery` (`.trailMarket` + `forLegsSum`):
    reads active leg 0's `pnl` (`100`) + its validated trailing market's `bonus` (`25`) = `125`
    while skipping inactive leg 1. -/
theorem witness_forLegsSum_trailMarket :
    navSumQuery.eval (mkInputs 1 100 0 40 60 25 60 35) = .ok 125 := by
  obtain ⟨h00, h0p0, h01, _, hKey0⟩ := readPflWord 1 100 0 40 pkMkt0 pkMkt1
  obtain ⟨hMag, _, hBonus⟩ := readMktWord 60 25
  have hCnt : legsTable2.count = 2 := rfl
  rw [navSumQuery, forLegsSum_eval legsTable2 isLegOpen legMarketRole2 _ 0 _
    (fun j => j == 0) (fun _ => 125)]
  · rfl
  · intro j
    rcases j with ⟨k, hk⟩
    have hCases : k = 0 ∨ k = 1 := by omega
    rcases hCases with rfl | rfl
    · change Except.ok (byteArrayReadU64 (mkPflData 1 100 pkMkt0 0 40 pkMkt1) 32 != 0) = .ok true
      rw [h00]
      rfl
    · change Except.ok (byteArrayReadU64 (mkPflData 1 100 pkMkt0 0 40 pkMkt1) 80 != 0) = .ok false
      rw [h01]
      rfl
  · intro j hj
    have hj0 : j = ⟨0, by decide⟩ := Fin.ext (eq_of_beq hj)
    subst hj0
    refine ⟨hKey0, {
        writable := fun h => (by cases h), signer := fun h => (by cases h), owner := rfl
        minSize := fun _ => (by decide), magic := fun off exp hm => ?_, tag := fun _ _ ht => (by cases ht)
        lamports := (fun _ => by decide) }⟩
    simp only [mktSpec, Option.some.injEq, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    exact hMag
  · intro j hj
    have hj0 : j = ⟨0, by decide⟩ := Fin.ext (eq_of_beq hj)
    subst hj0
    change Except.ok (byteArrayReadU64 (mkPflData 1 100 pkMkt0 0 40 pkMkt1) 40 +
      byteArrayReadU64 (mkMktData 60 25) 16) = .ok 125
    rw [h0p0, hBonus]
    rfl

/-- 3-leg table for read-after-write witness (stride 24, base 16). -/
def rawTable3 : SlotTable (Fin 1) := SlotTable.mk' 0 16 24 3

/-- Non-vacuous read-after-write witness: after running `writesForLegs` over 3 legs where legs 0
    and 2 are active and leg 1 is inactive, leg 0's written field survives leg 2's writes,
    leg 2's written field reads back accurately, and inactive leg 1 is preserved. -/
theorem witness_writesForLegs_readAfterWrite :
    let p : Ptr := 0x400000000
    let s0 : SvmState := { SvmState.empty with mem := fun _ => 0 }
    let active : Fin 3 → Bool := fun j => j.val != 1
    let perLeg : Fin 3 → List (Nat × UInt64) := fun j =>
      if j.val == 0 then [(0, 1), (8, 0xAAAA)] else [(0, 1), (8, 0xCCCC)]
    let sEnd := Contract.writeWords p s0 (writesForLegs rawTable3 active perLeg).words
    sEnd.readU64 (p + rawTable3.fieldOff 0 8) = 0xAAAA ∧
    sEnd.readU64 (p + rawTable3.fieldOff 2 8) = 0xCCCC ∧
    sEnd.readU64 (p + rawTable3.fieldOff 1 8) = s0.readU64 (p + rawTable3.fieldOff 1 8) := by
  intro p s0 active perLeg sEnd
  have hNoWrap : p.toNat + rawTable3.totalSize ≤ 2 ^ 64 := by decide
  have hFit : ∀ j : Fin 3, active j = true → SlotFieldsFit rawTable3.stride (perLeg j) := by
    intro j _ f hf
    rcases j with ⟨k, hk⟩
    have hCases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hCases with rfl | rfl | rfl
    all_goals
      simp only [perLeg, show ((0 : Nat) == 0) = true from rfl,
        show ((1 : Nat) == 0) = false from rfl, show ((2 : Nat) == 0) = false from rfl,
        Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      all_goals decide
  refine ⟨?_, ?_, ?_⟩
  · exact writesForLegs_readAfterWrite rawTable3 hNoWrap active perLeg hFit
      ⟨0, by decide⟩ rfl [(0, 1)] [] 8 0xAAAA rfl (fun _ hm => nomatch hm)
  · exact writesForLegs_readAfterWrite rawTable3 hNoWrap active perLeg hFit
      ⟨2, by decide⟩ rfl [(0, 1)] [] 8 0xCCCC rfl (fun _ hm => nomatch hm)
  · have hStride : rawTable3.stride = 24 := rfl
    have hMem : ∀ a, inSpan (p + rawTable3.fieldOff 1 8) 8 a → sEnd.mem a = s0.mem a := by
      intro a ha
      have hOff : (p + rawTable3.fieldOff 1 8).toNat = p.toNat + rawTable3.slotOffNat 1 + 8 :=
        rawTable3.ptr_fieldOff_toNat hNoWrap ⟨1, by decide⟩ 8 8 (by decide) (by decide)
      have hSub : a.toNat - (p + rawTable3.fieldOff 1 8).toNat < 8 := by
        unfold inSpan at ha
        have h8 : (8 : UInt64).toNat = 8 := rfl
        omega
      have hEq : a = p + rawTable3.fieldOff 1 (8 + (a.toNat - (p + rawTable3.fieldOff 1 8).toNat)) := by
        apply UInt64.toNat_inj.mp
        have hK := rawTable3.ptr_fieldOff_toNat hNoWrap ⟨1, by decide⟩
          (8 + (a.toNat - (p + rawTable3.fieldOff 1 8).toNat)) 1 (by decide) (by omega)
        dsimp only at hK
        unfold inSpan at ha
        omega
      rw [hEq]
      exact rawTable3.mapSlotsWhen_frame_inactive hNoWrap hFit (j := ⟨1, by decide⟩) rfl
        (by omega)
    exact readU64_eq_of_memEqRange (by decide) hMem

/-! ### 2b. State-Dependent Mutating Leg Loop (`runForLegsMut`) Witnesses (`#139` / `#15`) -/

/-- State-dependent mutating leg step (`syncLegMargins`-style): reads each leg's live `openFlag`
    and `margin` from account 0 (`rawTable3`), skips inactive legs, rejects with `9003` if
    `margin > budget`, else deducts `margin` from `budget` and writes `margin + 1` back into
    slot `j`. -/
@[inline] def syncLegStep (j : Fin 3) (budget : UInt64) (cur : Query.Cursor (Fin 1)) :
    SolanaM UInt64 := do
  let p := AccountView.dataPtr (cur.slot 0)
  let flag ← loadU64 p (rawTable3.fieldOff j.val 0)
  if flag != 0 then do
    let need ← loadU64 p (rawTable3.fieldOff j.val 8)
    if need > budget then fun s => .err 9003 s
    else do
      storeU64 p (rawTable3.fieldOff j.val 8) (need + 1)
      return budget - need
  else return budget

private theorem syncLegStep_eq (j : Fin 3) (budget : UInt64) (cur : Query.Cursor (Fin 1))
    (s : SvmState) :
    let p := AccountView.dataPtr (cur.slot 0)
    syncLegStep j budget cur s =
      if s.readU64 (p + rawTable3.fieldOff j.val 0) != 0 then
        if s.readU64 (p + rawTable3.fieldOff j.val 8) > budget then .err 9003 s
        else .ok (budget - s.readU64 (p + rawTable3.fieldOff j.val 8))
          (s.writeU64 (p + rawTable3.fieldOff j.val 8)
            (s.readU64 (p + rawTable3.fieldOff j.val 8) + 1))
      else .ok budget s := by
  intro p
  simp only [syncLegStep, Bind.bind, SolanaM.bind, loadU64, rawLoadU64]
  split
  · simp only [SolanaM.bind, rawLoadU64, storeU64, Pure.pure]
    split
    · rfl
    · rfl
  · rfl

/-- Concrete non-vacuous witnesses for `runForLegsMut` (state-dependent sequential mutation):
    - **Succeeding run (`budget = 100`)**: leg 0 (`need = 30`) succeeds (`rem = 70`, writes `31`),
      inactive leg 1 (`flag = 0`, `margin = 999`) is skipped, leg 2 (`need = 50`) succeeds
      (`rem = 20`, writes `51`), leg 0's write `31` survives leg 2 via
      `runForLegsMutList_slot_preserves_other`, and the whole loop satisfies the `MemStackOr`
      frame via `runForLegsMut_inv_frame`.
    - **Rejecting run (`budget = 60`)**: legs 0 and 1 leave `rem = 30 < 50`, so leg 2 rejects
      early with `.err 9003` via `runForLegsMutList_err_of_step_err`. -/
theorem witness_runForLegsMut_succeeds_and_rejects :
    let cur : Query.Cursor (Fin 1) := Query.Cursor.fixed (fun _ => ⟨0x400000000⟩) ⟨0x500000000, 8⟩ 0x500000020
    let p : Ptr := AccountView.dataPtr (cur.slot 0)
    let s0 : SvmState :=
      Contract.writeWords p { SvmState.empty with mem := fun _ => 0 }
        [(rawTable3.fieldOff 0 0, 1), (rawTable3.fieldOff 0 8, 30),
         (rawTable3.fieldOff 1 0, 0), (rawTable3.fieldOff 1 8, 999),
         (rawTable3.fieldOff 2 0, 1), (rawTable3.fieldOff 2 8, 50)]
    (∃ sEnd, runForLegsMut rawTable3 syncLegStep cur 100 s0 = .ok 20 sEnd ∧
      sEnd.readU64 (p + rawTable3.fieldOff 0 8) = 31 ∧
      sEnd.readU64 (p + rawTable3.fieldOff 1 8) = 999 ∧
      sEnd.readU64 (p + rawTable3.fieldOff 2 8) = 51 ∧
      MemStackOr s0 sEnd (inSpanNat p rawTable3.totalSize)) ∧
    (∃ sErr, runForLegsMut rawTable3 syncLegStep cur 60 s0 = .err 9003 sErr) := by
  intro cur p s0
  have hStepSlot : ∀ (j : Fin 3) acc s acc' s', syncLegStep j acc cur s = .ok acc' s' →
      MemStackOr s s' (inSpanNat (p + rawTable3.slotOff j.val) rawTable3.stride) := by
    intro j acc s acc' s' hRun
    rw [syncLegStep_eq] at hRun
    split at hRun
    · split at hRun
      · cases hRun
      · cases hRun
        intro a ha
        have hSpanSub : ∀ hIn : inSpan (p + rawTable3.fieldOff j.val 8) 8 a,
            inSpanNat (p + rawTable3.slotOff j.val) rawTable3.stride a := by
          intro hIn
          unfold inSpan at hIn
          have h8 : (8 : UInt64).toNat = 8 := rfl
          have hStr : rawTable3.stride = 24 := rfl
          rcases j with ⟨k, hk⟩
          have hCases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
          rcases hCases with rfl | rfl | rfl
          · have hRel : (p + rawTable3.fieldOff 0 8).toNat = (p + rawTable3.slotOff 0).toNat + 8 := by decide
            simp only [inSpanNat, hStr] at hIn ⊢
            omega
          · have hRel : (p + rawTable3.fieldOff 1 8).toNat = (p + rawTable3.slotOff 1).toNat + 8 := by decide
            simp only [inSpanNat, hStr] at hIn ⊢
            omega
          · have hRel : (p + rawTable3.fieldOff 2 8).toNat = (p + rawTable3.slotOff 2).toNat + 8 := by decide
            simp only [inSpanNat, hStr] at hIn ⊢
            omega
        have hDisj : ¬ inSpan (p + rawTable3.fieldOff j.val 8) 8 a := fun hIn =>
          ha (Or.inr (hSpanSub hIn))
        have hNoWrap8 : (p + rawTable3.fieldOff j.val 8).toNat + 8 ≤ 2 ^ 64 := by
          rcases j with ⟨k, hk⟩
          have hCases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
          rcases hCases with rfl | rfl | rfl
          all_goals
            dsimp only
            decide
        exact DslStageCheckKit.writeWords_mem_outside p s [(rawTable3.fieldOff j.val 8, _)] a
          (fun f hf => by
            simp only [List.mem_singleton] at hf
            subst hf
            exact hNoWrap8)
          (fun f hf => by
            simp only [List.mem_singleton] at hf
            subst hf
            exact hDisj)
    · cases hRun
      exact MemStackOr.refl s _
  have hStepTable : ∀ (j : Fin 3) acc s acc' s', syncLegStep j acc cur s = .ok acc' s' →
      MemStackOr s s' (inSpanNat p rawTable3.totalSize) := by
    intro j acc s acc' s' hRun a ha
    apply hStepSlot j acc s acc' s' hRun a
    rintro (hSt | hIn)
    · exact ha (Or.inl hSt)
    · apply ha
      right
      have hTot : rawTable3.totalSize = 88 := rfl
      have hStr : rawTable3.stride = 24 := rfl
      rcases j with ⟨k, hk⟩
      have hCases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases hCases with rfl | rfl | rfl
      · have hRel : (p + rawTable3.slotOff 0).toNat = p.toNat + 16 := by decide
        simp only [inSpanNat, hStr, hTot] at hIn ⊢
        omega
      · have hRel : (p + rawTable3.slotOff 1).toNat = p.toNat + 40 := by decide
        simp only [inSpanNat, hStr, hTot] at hIn ⊢
        omega
      · have hRel : (p + rawTable3.slotOff 2).toNat = p.toNat + 64 := by decide
        simp only [inSpanNat, hStr, hTot] at hIn ⊢
        omega
  let s1 := s0.writeU64 (p + rawTable3.fieldOff 0 8) 31
  let s2 := s1.writeU64 (p + rawTable3.fieldOff 2 8) 51
  have hOk0 : syncLegStep ⟨0, by decide⟩ 100 cur s0 = .ok 70 s1 := by
    rw [syncLegStep_eq]
    dsimp only
    have hf0 : s0.readU64 (p + rawTable3.fieldOff 0 0) = 1 := by decide
    have hn0 : s0.readU64 (p + rawTable3.fieldOff 0 8) = 30 := by decide
    rw [hf0, hn0]
    rfl
  have hOk1 : syncLegStep ⟨1, by decide⟩ 70 cur s1 = .ok 70 s1 := by
    rw [syncLegStep_eq]
    dsimp only
    have hf1 : s1.readU64 (p + rawTable3.fieldOff 1 0) = 0 := by decide
    rw [hf1]
    rfl
  have hOk2 : syncLegStep ⟨2, by decide⟩ 70 cur s1 = .ok 20 s2 := by
    rw [syncLegStep_eq]
    dsimp only
    have hf2 : s1.readU64 (p + rawTable3.fieldOff 2 0) = 1 := by decide
    have hn2 : s1.readU64 (p + rawTable3.fieldOff 2 8) = 50 := by decide
    rw [hf2, hn2]
    rfl
  have hRunOk : runForLegsMut rawTable3 syncLegStep cur 100 s0 = .ok 20 s2 := by
    change runForLegsMutList syncLegStep cur [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] 100 s0 = _
    dsimp only [runForLegsMutList]
    rw [hOk0]
    dsimp only
    rw [hOk1]
    dsimp only
    rw [hOk2]
    rfl
  have hFr : MemStackOr s0 s2 (inSpanNat p rawTable3.totalSize) :=
    (runForLegsMut_inv_frame (t := rawTable3) (Inv := fun _ _ _ => True)
      (fun j acc s acc' s' _ h => ⟨trivial, hStepTable j acc s acc' s' h⟩) trivial hRunOk).2
  have hRunTail : runForLegsMutList syncLegStep cur [⟨1, by decide⟩, ⟨2, by decide⟩] 70 s1 = .ok 20 s2 := by
    dsimp only [runForLegsMutList]
    rw [hOk1]
    dsimp only
    rw [hOk2]
    rfl
  have hNot0 : (⟨0, by decide⟩ : Fin rawTable3.count) ∉ [⟨1, by decide⟩, ⟨2, by decide⟩] := by
    intro h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h1 | h2
    · exact absurd (congrArg Fin.val h1) (by decide)
    · exact absurd (congrArg Fin.val h2) (by decide)
  have hPres0 := runForLegsMutList_slot_preserves_other (t := rawTable3) (p := p)
    (by decide) (by decide) hStepSlot (k := ⟨0, by decide⟩) hNot0 hRunTail
  have hRead0 : s2.readU64 (p + rawTable3.fieldOff 0 8) = 31 := by
    have hEq : s2.readU64 (p + rawTable3.fieldOff 0 8) = s1.readU64 (p + rawTable3.fieldOff 0 8) := by
      apply readU64_eq_of_memEqRange (by decide)
      intro a ha
      apply hPres0 a
      have hRel : (p + rawTable3.fieldOff 0 8).toNat = (p + rawTable3.slotOff 0).toNat + 8 := by decide
      have hStr : rawTable3.stride = 24 := rfl
      unfold inSpan at ha
      have h8 : (8 : UInt64).toNat = 8 := rfl
      simp only [inSpanNat, hStr]
      omega
    rw [hEq]
    exact readU64_writeU64_same' s0 (p + rawTable3.fieldOff 0 8) 31
  have hRead1 : s2.readU64 (p + rawTable3.fieldOff 1 8) = 999 := by decide
  have hRead2 : s2.readU64 (p + rawTable3.fieldOff 2 8) = 51 :=
    readU64_writeU64_same' s1 (p + rawTable3.fieldOff 2 8) 51
  have hPreErr : runForLegsMutList syncLegStep cur [⟨0, by decide⟩, ⟨1, by decide⟩] 60 s0 = .ok 30 s1 := by
    have h0' : syncLegStep ⟨0, by decide⟩ 60 cur s0 = .ok 30 s1 := by
      rw [syncLegStep_eq]
      dsimp only
      have hf0 : s0.readU64 (p + rawTable3.fieldOff 0 0) = 1 := by decide
      have hn0 : s0.readU64 (p + rawTable3.fieldOff 0 8) = 30 := by decide
      rw [hf0, hn0]
      rfl
    have h1' : syncLegStep ⟨1, by decide⟩ 30 cur s1 = .ok 30 s1 := by
      rw [syncLegStep_eq]
      dsimp only
      have hf1 : s1.readU64 (p + rawTable3.fieldOff 1 0) = 0 := by decide
      rw [hf1]
      rfl
    dsimp only [runForLegsMutList]
    rw [h0']
    dsimp only
    rw [h1']
    rfl
  have hErr2 : syncLegStep ⟨2, by decide⟩ 30 cur s1 = .err 9003 s1 := by
    rw [syncLegStep_eq]
    dsimp only
    have hf2 : s1.readU64 (p + rawTable3.fieldOff 2 0) = 1 := by decide
    have hn2 : s1.readU64 (p + rawTable3.fieldOff 2 8) = 50 := by decide
    rw [hf2, hn2]
    rfl
  have hRunErr : runForLegsMut rawTable3 syncLegStep cur 60 s0 = .err 9003 s1 := by
    change runForLegsMutList syncLegStep cur ([⟨0, by decide⟩, ⟨1, by decide⟩] ++ ⟨2, by decide⟩ :: [])
      60 s0 = .err 9003 s1
    exact runForLegsMutList_err_of_step_err hPreErr hErr2
  exact ⟨⟨s2, hRunOk, hRead0, hRead1, hRead2, hFr⟩, ⟨s1, hRunErr⟩⟩

/-! ### 3. Strict 0-Heap sBPF v3 Certification (`compileEntrypointCertifiedStrict`) -/

def forLegsFreshHandler : VerifiedHandler (Fin 3) 8 UInt64 UInt64 :=
  { target := 0
    specs := [(0, pflSpec)]
    distinct := [(0, 1), (0, 2)]
    read := do
      let minSlot ← Query.arg 0
      freshLegsCheck minSlot
      return minSlot
    compute := fun s _ => Scalar.add s 1
    fields := fun _ _ s' => Writes.put 8 s' Writes.nil
    event := fun _ _ s' => ⟨7, s', 0, 0, 0⟩ }

def forLegsNavHandler : VerifiedHandler (Fin 3) 8 UInt64 UInt64 :=
  { target := 0
    specs := [(0, pflSpec)]
    distinct := [(0, 1), (0, 2)]
    read := navTableSumQuery
    compute := fun nav _ => Scalar.add nav 1
    fields := fun _ _ nav' => Writes.put 8 nav' Writes.nil
    event := fun _ _ nav' => ⟨8, nav', 0, 0, 0⟩ }

def forLegsFreshEntry (input : Ptr) : SolanaM Unit := do
  let (a0, a1, a2, ix, pid) ← Input.parseStrict3 input Err.invalidAccountData
  unroll_forLegs [forLegsFreshHandler, pflSpec, mktSpec, legsTable2, trailSlot2,
      legMarketRole2, isLegOpen, freshLegsCheck, MKT_MAGIC]
    (forLegsFreshHandler.run noClock (Query.Cursor.fixed (slot3 a0 a1 a2) ix pid))

def forLegsNavEntry (input : Ptr) : SolanaM Unit := do
  let (a0, a1, a2, ix, pid) ← Input.parseStrict3 input Err.invalidAccountData
  unroll_forLegs [forLegsNavHandler, pflSpec, legsTable2, isLegOpen, navTableSumQuery]
    (forLegsNavHandler.run noClock (Query.Cursor.fixed (slot3 a0 a1 a2) ix pid))

/-- Strict-certified 0-heap mutating leg-loop entrypoint (`runForLegsMut` with state-dependent
    budget deduction, early rejection `9003`, and per-slot mutation). -/
def forLegsMutEntry (input : Ptr) : SolanaM Unit := do
  let (a0, ix, pid) ← Input.parseStrict1 input Err.invalidAccountData
  let cur : Query.Cursor (Fin 1) := (Query.Cursor.fixed (fun _ => a0) ix pid)
  let initBudget ← loadU64 ix.ptr 0
  let rem ← unroll_forLegs [rawTable3, syncLegStep]
    (runForLegsMut rawTable3 syncLegStep cur initBudget)
  storeU64 (AccountView.dataPtr a0) 0 rem

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let env ← Lean.getEnv
  for nm in [``forLegsFreshEntry, ``forLegsNavEntry, ``forLegsMutEntry] do
    match LeanSVM.Compiler.compileEntrypointCertifiedStrict env nm with
    | .ok res =>
      if !res.lowerValid then
        throwError "compileEntrypointCertifiedStrict lowerValid=false for {nm}"
      if res.heapBytes != 0 then
        throwError "compileEntrypointCertifiedStrict allocated {res.heapBytes}B heap for {nm}"
      IO.println s!"[STRICT-CERT OK] {nm}: insns={res.insnCount} heap={res.heapBytes}B lowerValid={res.lowerValid}"
    | .error err =>
      throwError "compileEntrypointCertifiedStrict failed for {nm}: {err}"

end LeanSVM.Verify.DslForLegsTest

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslForLegsTest."
