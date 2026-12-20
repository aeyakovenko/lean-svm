import LeanSVM.Verify.DslLiveness
import LeanSVM.Compiler.Driver
import LeanSVM.Compiler.CertifyDriver
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.DslLivenessTest
End-to-end tests for Item `#17` (`LeanSVM.Verify.DslLiveness`) + Item `#18` (`DslCpiTraceErr`):
1. Strict-certified 0-heap compiled 3-op delayed-exit protocol (`requestExit`, `keeperCrank`,
   `withdrawClaim`, `delayedExitDispatch`) running on real `defaultCpiHandler` + 82B SPL mint.
2. Protocol-specific universal 4-stage liveness (`delayedExitDispatch_universal_liveness`) +
   `ChainTrace` bridge + symbolic `eval` soundness (`delayedExit_model_universal_enabled`).
3. Concrete 4-stage witness, nonempty external-donation witness (`delayedExitLiveness_after_external`),
   pre-CPI early-withdraw reject witness, Item `#18` theorem, strict compile & Hygiene gates.
-/
set_option autoImplicit false
namespace LeanSVM.Verify.DslLivenessTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslArith LeanSVM.Verify.DslEvent LeanSVM.Verify.DslCpiEffect
open LeanSVM.Verify.DslGenericEntry LeanSVM.Verify.DslCpiTraceErr LeanSVM.Verify.DslLiveness
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward TxCommitFrame

/-! ### 1. 3-Op Delayed-Exit Mini-Protocol (`requestExit`, `keeperCrank`, `withdrawClaim`) -/

abbrev ErrBadOp    : UInt64 := Err.custom 200
abbrev ErrNotIdle  : UInt64 := Err.custom 201
abbrev ErrNotQueue : UInt64 := Err.custom 202
abbrev ErrNotReady : UInt64 := Err.custom 203
abbrev ErrCooldown : UInt64 := Err.custom 204
abbrev ErrZeroAmt  : UInt64 := Err.custom 205

abbrev StatusIdle   : UInt64 := 0
abbrev StatusQueued : UInt64 := 1
abbrev StatusReady  : UInt64 := 2

def requestExit :
    VerifiedHandler2 (Fin 3) 16 (UInt64 × UInt64 × UInt64 × UInt64 × UInt64) (UInt64 × UInt64 × UInt64) where
  first := 0
  second := 1
  specs := [
    (0, { writable := true, owner := .program, minSize := 24 }),
    (1, { writable := true, owner := .program, minSize := 24 }),
    (2, { signer := true })
  ]
  distinct := [(0, 1)]
  read := do
    let totalQ ← Query.word 0 0
    let delay ← Query.word 0 16
    let status ← Query.word 1 0
    let op ← Query.arg 0
    let amt ← Query.arg 8
    return (totalQ, delay, status, op, amt)
  compute r slot := do
    let (totalQ, delay, status, op, amt) := r
    Query.Scalar.require (op == 0) ErrBadOp
    Query.Scalar.require (status == StatusIdle) ErrNotIdle
    Query.Scalar.require (amt > 0) ErrZeroAmt
    let totalQ' ← checkedAdd totalQ amt
    let unlockSlot ← checkedAdd slot delay
    return (totalQ', amt, unlockSlot)
  fields₁ _ _ res := Writes.put 0 res.1 Writes.nil
  fields₂ _ _ res :=
    Writes.put 0 StatusQueued (Writes.put 8 res.2.1 (Writes.put 16 res.2.2 Writes.nil))
  event _ slot res := ⟨0, res.1, res.2.1, res.2.2, slot⟩

def keeperCrank :
    VerifiedHandler2 (Fin 3) 8 (UInt64 × UInt64 × UInt64) UInt64 where
  first := 0
  second := 1
  specs := [
    (0, { writable := true, owner := .program, minSize := 24 }),
    (1, { writable := true, owner := .program, minSize := 24 }),
    (2, { signer := true })
  ]
  distinct := [(0, 1)]
  read := do
    let status ← Query.word 1 0
    let unlockSlot ← Query.word 1 16
    let op ← Query.arg 0
    return (status, unlockSlot, op)
  compute r slot := do
    let (status, unlockSlot, op) := r
    Query.Scalar.require (op == 1) ErrBadOp
    Query.Scalar.require (status == StatusQueued) ErrNotQueue
    Query.Scalar.require (slot >= unlockSlot) ErrCooldown
    return slot
  fields₁ _ _ crankSlot := Writes.put 8 crankSlot Writes.nil
  fields₂ _ _ _ := Writes.put 0 StatusReady Writes.nil
  event _ slot _ := ⟨1, slot, 0, 0, 0⟩

def withdrawClaim :
    VerifiedCpiEffectHandler (Fin 7) 8 (UInt64 × UInt64 × UInt64 × UInt64 × UInt64) (UInt64 × UInt64) where
  first := 0
  second := 1
  specs := [
    (0, { writable := true, owner := .program, minSize := 24 }),
    (1, { writable := true, owner := .program, minSize := 24 }),
    (2, { writable := true }),
    (4, { writable := true }),
    (6, { signer := true })
  ]
  distinct := [(0, 1), (2, 4)]
  read := do
    let totalQ ← Query.word 0 0
    let status ← Query.word 1 0
    let amt ← Query.word 1 8
    let unlockSlot ← Query.word 1 16
    let op ← Query.arg 0
    return (totalQ, status, amt, unlockSlot, op)
  compute r slot := do
    let (totalQ, status, amt, unlockSlot, op) := r
    Query.Scalar.require (op == 2) ErrBadOp
    Query.Scalar.require (status == StatusReady) ErrNotReady
    Query.Scalar.require (slot >= unlockSlot) ErrCooldown
    Query.Scalar.require (amt > 0) ErrZeroAmt
    let totalQ' ← checkedSub totalQ amt Err.insufficientFunds
    return (totalQ', amt)
  fields₁ _ _ res := Writes.put 0 res.1 Writes.nil
  fields₂ _ _ _ := Writes.put 0 StatusIdle (Writes.put 8 0 (Writes.put 16 0 Writes.nil))
  effect := .splTransfer {
    src := 2
    mint := 3
    dst := 4
    tokProg := 5
    auth := .signer 6
    amount := fun _ res => res.2
    decimals := fun _ => 6
  }

def requestExitEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry requestExit getClockSlot Err.invalidAccountData input
def keeperCrankEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry keeperCrank getClockSlot Err.invalidAccountData input
def withdrawClaimEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry withdrawClaim getClockSlot Err.invalidAccountData input

theorem withdrawClaimEntry_eq :
    withdrawClaimEntry = withdrawClaim.entry getClockSlot Err.invalidAccountData :=
  funext fun _ => verifiedBody_eq _ _

def delayedExitDispatch (input : Ptr) : SolanaM Unit := do
  let (_, _, ix, _) ← Input.parseIxOnly input
  SolanaM.require (ix.len >= 8) Err.invalidInstructionData
  let op ← loadU64 ix.ptr 0
  if op == 0 then requestExitEntry input
  else if op == 1 then keeperCrankEntry input
  else if op == 2 then withdrawClaimEntry input
  else SolanaM.fail Err.invalidInstructionData

theorem withdrawClaim_bounded : withdrawClaim.toCpiUpdate2.Bounded := by
  apply withdrawClaim.bounded
  · intro p hp
    simp only [withdrawClaim, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · decide
    · decide
    · decide
    · decide
    · decide
  · intro x _ hSat _
    have h0 := UInt64.le_iff_toNat_le.mp
      ((hSat (0, { writable := true, owner := .program, minSize := 24 }) List.mem_cons_self).minSize (by decide))
    have h1 := UInt64.le_iff_toNat_le.mp
      ((hSat (1, { writable := true, owner := .program, minSize := 24 })
        (List.mem_cons_of_mem _ List.mem_cons_self)).minSize (by decide))
    refine ⟨Nat.le_trans (by decide) h0, fun _ _ =>
      ⟨Nat.le_trans (by decide) h1, fun _ _ =>
      ⟨Nat.le_trans (by decide) h1, fun _ _ =>
      ⟨Nat.le_trans (by decide) h1, fun _ _ =>
      ⟨trivial, fun _ _ => trivial⟩⟩⟩⟩⟩

/-! ### 2. Protocol Keys, Layouts, Universal 4-Stage Liveness & `ChainTrace` Bridge -/

private def kPid      : Pubkey := ⟨20, 21, 22, 23⟩
private def kVault    : Pubkey := ⟨1, 0, 0, 2⟩
private def kTicket   : Pubkey := ⟨2, 0, 0, 2⟩
private def kVaultAta : Pubkey := ⟨3, 0, 0, 2⟩
private def kMint     : Pubkey := ⟨4, 0, 0, 2⟩
private def kUserAta  : Pubkey := ⟨5, 0, 0, 2⟩
private def kUser     : Pubkey := ⟨6, 0, 0, 2⟩
private def kKeeper   : Pubkey := ⟨7, 0, 0, 2⟩
private def kAuth     : Pubkey := ⟨8, 0, 0, 2⟩

private def mkWords3 (w0 w1 w2 : UInt64) : ByteArray :=
  ⟨(u64ToLeBytes w0).toArray ++ (u64ToLeBytes w1).toArray ++ (u64ToLeBytes w2).toArray⟩
private def mkWords2 (w0 w1 : UInt64) : ByteArray :=
  ⟨(u64ToLeBytes w0).toArray ++ (u64ToLeBytes w1).toArray⟩
private def mkWord1 (w0 : UInt64) : ByteArray := ⟨(u64ToLeBytes w0).toArray⟩

/-- Valid initialized 82-byte SPL Token mint layout (`decimals` at 44, `is_initialized = 1` at 45). -/
private def mkMintData (decimals : UInt8 := 6) : ByteArray :=
  ⟨Array.ofFn fun i : Fin 82 =>
    if i.val == 44 then decimals
    else if i.val == 45 then 1 else 0⟩

private def mkSplData (mint owner : Pubkey) (amt : UInt64) : ByteArray :=
  let mB := (pubkeyToBytes mint).toArray
  let oB := (pubkeyToBytes owner).toArray
  let aB := (u64ToLeBytes amt).toArray
  ⟨Array.ofFn fun i : Fin 165 =>
    if i.val < 32 then mB.getD i.val 0
    else if i.val < 64 then oB.getD (i.val - 32) 0
    else if i.val < 72 then aB.getD (i.val - 64) 0
    else if i.val == 108 then 1 else 0⟩

def reqMetas : List TxAccMeta := [⟨kVault, true⟩, ⟨kTicket, true⟩, ⟨kUser, false⟩]
def crankMetas : List TxAccMeta := [⟨kVault, true⟩, ⟨kTicket, true⟩, ⟨kKeeper, false⟩]
def withdrawMetas : List TxAccMeta := [
  ⟨kVault, true⟩, ⟨kTicket, true⟩, ⟨kVaultAta, true⟩, ⟨kMint, false⟩,
  ⟨kUserAta, true⟩, ⟨splTokenProgId, false⟩, ⟨kAuth, false⟩
]

def crankIx : ByteArray := mkWord1 1
def withdrawIx : ByteArray := mkWord1 2

def readU64Acct (c : Chain) (k : Pubkey) (off : Nat) : UInt64 :=
  match c.accts k with | some a => byteArrayReadU64 a.data off | none => 0
def readSplAcct (c : Chain) (k : Pubkey) : UInt64 :=
  match c.accts k with | some a => a.splAmount | none => 0

/-- Exact balance-transfer payout specification pinning source debit and destination credit. -/
def ExactSplPayout (vaultAta userAta : Pubkey) (amt : UInt64) (c0 cFinal : Chain) : Prop :=
  match c0.accts vaultAta, cFinal.accts vaultAta, c0.accts userAta, cFinal.accts userAta with
  | some v0, some vF, some u0, some uF =>
    vF.splAmount.toNat + amt.toNat = v0.splAmount.toNat ∧
    uF.splAmount.toNat = u0.splAmount.toNat + amt.toNat
  | _, _, _, _ => False

/-- Symbolic universal `compute` soundness across all 3 stages for ANY `totalQ delay amt slot`:
    `requestExit` queues `(totalQ + amt, amt, slot + delay)`, `keeperCrank` marks `StatusReady`
    at any `crankSlot ≥ slot + delay`, and `withdrawClaim` settles `(totalQ, amt)` back to `StatusIdle`. -/
theorem delayedExit_model_universal_enabled (totalQ delay amt reqSlot crankSlot wdSlot : UInt64)
    (hPos : amt > 0) (hAddQ : totalQ.toNat + amt.toNat < 2 ^ 64)
    (hAddS : reqSlot.toNat + delay.toNat < 2 ^ 64)
    (hCrankGe : crankSlot ≥ reqSlot + delay) (hWdGe : wdSlot ≥ reqSlot + delay) :
    (requestExit.compute (totalQ, delay, StatusIdle, 0, amt) reqSlot).eval =
      .ok (totalQ + amt, amt, reqSlot + delay) ∧
    (keeperCrank.compute (StatusQueued, reqSlot + delay, 1) crankSlot).eval = .ok crankSlot ∧
    (withdrawClaim.compute (totalQ + amt, StatusReady, amt, reqSlot + delay, 2) wdSlot).eval =
      .ok (totalQ, amt) := by
  have hQSubNat : amt.toNat ≤ (totalQ + amt).toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt hAddQ]
    omega
  have hSubEq : totalQ + amt - amt = totalQ := by
    have hToNat : (totalQ + amt - amt).toNat = totalQ.toNat := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hQSubNat), UInt64.toNat_add, Nat.mod_eq_of_lt hAddQ]
      omega
    exact UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hToNat)
  refine ⟨?_, ?_, ?_⟩
  · simp [requestExit, checkedAdd, Query.Scalar.require, Bind.bind, Pure.pure,
      Query.Scalar.bind, Query.Scalar.pure, Except.bind, hPos, hAddQ, hAddS]
  · simp [keeperCrank, Query.Scalar.require, Bind.bind, Pure.pure,
      Query.Scalar.bind, Query.Scalar.pure, Except.bind, ge_iff_le.mp hCrankGe]
  · simp [withdrawClaim, checkedSub, Query.Scalar.require, Bind.bind, Pure.pure,
      Query.Scalar.bind, Query.Scalar.pure, Except.bind, hPos, ge_iff_le.mp hWdGe, hSubEq,
      Nat.mod_eq_of_lt hAddQ, Nat.le_add_left]

/-- Protocol-specific universal 4-stage liveness theorem for `delayedExitDispatch` over real
    `defaultCpiHandler` and symbolic `(amt, delay)`: pins all 4 trace events, `ChainTrace`,
    `sWd.cpiTrace.length = 1`, `StatusIdle`, and `ExactSplPayout amt`. -/
theorem delayedExitDispatch_universal_liveness
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners : Pubkey → Prop}
    {amt delay : UInt64} {Pre Queued Matured Ready : Chain → Prop}
    (hNoWrap : ∀ c, Queued c → c.slot.toNat + delay.toNat < 2 ^ 64)
    (hReq : ∀ c, Pre c →
      (∀ k ∈ [kUser], allowedSigners k ∧ ¬ isOffCurve k) ∧
      ∃ s1, delayedExitDispatch ACC_MEM_LO
        { serializeTxWithCpi c reqMetas [kUser] (mkWords2 0 amt) kPid defaultCpiHandler with
          stackSp := STACK_MEM_HI } = .ok () s1 ∧
        let c1 := commitTx c reqMetas [kUser] s1
        Queued c1 ∧ c1.accts kVaultAta = c.accts kVaultAta ∧ c1.accts kUserAta = c.accts kUserAta)
    (hWaitMatured : ∀ c, Queued c → Matured { c with slot := c.slot + delay })
    (hCrank : ∀ c, Matured c →
      (∀ k ∈ [kKeeper], allowedSigners k ∧ ¬ isOffCurve k) ∧
      ∃ s3, delayedExitDispatch ACC_MEM_LO
        { serializeTxWithCpi c crankMetas [kKeeper] crankIx kPid defaultCpiHandler with
          stackSp := STACK_MEM_HI } = .ok () s3 ∧
        let c3 := commitTx c crankMetas [kKeeper] s3
        Ready c3 ∧ c3.accts kVaultAta = c.accts kVaultAta ∧ c3.accts kUserAta = c.accts kUserAta)
    (hWithdraw : ∀ c, Ready c →
      (∀ k ∈ [kAuth], allowedSigners k ∧ ¬ isOffCurve k) ∧
      ∃ s4, delayedExitDispatch ACC_MEM_LO
        { serializeTxWithCpi c withdrawMetas [kAuth] withdrawIx kPid defaultCpiHandler with
          stackSp := STACK_MEM_HI } = .ok () s4 ∧
        s4.cpiTrace.length = 1 ∧
        let c4 := commitTx c withdrawMetas [kAuth] s4
        readU64Acct c4 kTicket 0 = StatusIdle ∧ ExactSplPayout kVaultAta kUserAta amt c c4) :
    ∀ c0, Pre c0 →
      ∃ (c1 c3 cFinal : Chain) (sWd : SvmState),
        DslChainReach kPid delayedExitDispatch defaultCpiHandler isOffCurve isProgPda allowedSigners c0 cFinal
          [.tx reqMetas [kUser] (mkWords2 0 amt),
           .slotAdvance (c1.slot + delay),
           .tx crankMetas [kKeeper] crankIx,
           .tx withdrawMetas [kAuth] withdrawIx] ∧
        ChainTrace kPid delayedExitDispatch isOffCurve isProgPda allowedSigners c0 cFinal ∧
        delayedExitDispatch ACC_MEM_LO
          { serializeTxWithCpi c3 withdrawMetas [kAuth] withdrawIx kPid defaultCpiHandler with
            stackSp := STACK_MEM_HI } = .ok () sWd ∧
        cFinal = commitTx c3 withdrawMetas [kAuth] sWd ∧
        sWd.cpiTrace.length = 1 ∧
        readU64Acct cFinal kTicket 0 = StatusIdle ∧
        ExactSplPayout kVaultAta kUserAta amt c0 cFinal := by
  intro c0 hPre
  obtain ⟨c1, _, c3, cFinal, sWd, hReach, hWdOk, hFinalEq, hCpiLen, hIdle, hPay⟩ :=
    delayedExitLiveness_exact
      (ReqRel := fun c c1 => c1.accts kVaultAta = c.accts kVaultAta ∧ c1.accts kUserAta = c.accts kUserAta)
      (CrankRel := fun c c3 => c3.accts kVaultAta = c.accts kVaultAta ∧ c3.accts kUserAta = c.accts kUserAta)
      (Claimed := fun c => readU64Acct c kTicket 0 = StatusIdle)
      (WithdrawRel := ExactSplPayout kVaultAta kUserAta amt)
      (PayoutSpec := ExactSplPayout kVaultAta kUserAta amt)
      (TraceProp := fun s => s.cpiTrace.length = 1)
      (fun _ => reqMetas) (fun _ => [kUser]) (fun _ => mkWords2 0 amt) hReq
      (fun c => c.slot + delay)
      (fun c hQ => by
        have hNw := hNoWrap c hQ
        rw [UInt64.toNat_add, Nat.mod_eq_of_lt hNw]
        omega)
      hWaitMatured
      (fun _ => crankMetas) (fun _ => [kKeeper]) (fun _ => crankIx) hCrank
      (fun _ => withdrawMetas) (fun _ => [kAuth]) (fun _ => withdrawIx) hWithdraw
      (fun c0 c1 c2 c3 c4 _ _ _ _ _ ⟨hV1, hU1⟩ ⟨hAc2, _⟩ ⟨hV3, hU3⟩ hPay34 => by
        unfold ExactSplPayout at hPay34 ⊢
        rw [hV3, hAc2, hV1, hU3, hAc2, hU1] at hPay34
        exact hPay34)
      c0 hPre
  exact ⟨c1, c3, cFinal, sWd, hReach, chainTrace_of_dslChainReach hReach,
    hWdOk, hFinalEq, hCpiLen, hIdle, hPay⟩

/-! ### 3. Concrete Real-`defaultCpiHandler` Witnesses (4-Stage Live, External Donation, Pre-CPI Reject) -/

private def mkExitAccts (totalQ lastCrank delay status tAmt unlock vBal uBal vLam : UInt64) : List ChainAcct := [
  ⟨kVault, kPid, vLam, mkWords3 totalQ lastCrank delay, false⟩,
  ⟨kTicket, kPid, 1000, mkWords3 status tAmt unlock, false⟩,
  ⟨kVaultAta, splTokenProgId, 1000, mkSplData kMint kAuth vBal, false⟩,
  ⟨kMint, splTokenProgId, 1000, mkMintData 6, false⟩,
  ⟨kUserAta, splTokenProgId, 1000, mkSplData kMint kAuth uBal, false⟩,
  ⟨splTokenProgId, systemProgId, 1, ByteArray.empty, true⟩,
  ⟨kUser, systemProgId, 1000, ByteArray.empty, false⟩,
  ⟨kKeeper, systemProgId, 1000, ByteArray.empty, false⟩,
  ⟨kAuth, systemProgId, 1000, ByteArray.empty, false⟩
]

private def mkExitChain (curSlot totalQ lastCrank delay status tAmt unlock vBal uBal : UInt64)
    (vLam : UInt64 := 1000) : Chain where
  slot := curSlot
  accts := fun k => (mkExitAccts totalQ lastCrank delay status tAmt unlock vBal uBal vLam).find? (·.key == k)
  keysConsistent := fun k _ h => beq_iff_eq.mp (List.find?_some (p := fun x : ChainAcct => x.key == k) h)

private theorem mkExitChain_nonVT_eq {s1 s2 q1 q2 lc1 lc2 d1 d2 st1 st2 ta1 ta2 u1 u2 vb ub l1 l2 : UInt64}
    {k : Pubkey} (hV : k ≠ kVault) (hT : k ≠ kTicket) :
    (mkExitChain s1 q1 lc1 d1 st1 ta1 u1 vb ub l1).accts k =
      (mkExitChain s2 q2 lc2 d2 st2 ta2 u2 vb ub l2).accts k := by
  simp only [mkExitChain, mkExitAccts, List.find?_cons, beq_false_of_ne (Ne.symm hV), beq_false_of_ne (Ne.symm hT)]

private def reqIx : ByteArray := mkWords2 0 150

/-- Execute `delayedExitDispatch` against the repository's real `defaultCpiHandler`. -/
private def runStepState (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) :
    SvmStep Unit :=
  delayedExitDispatch ACC_MEM_LO
    { serializeTxWithCpi c metas signers ix kPid defaultCpiHandler with stackSp := STACK_MEM_HI }

private def initChain  : Chain := mkExitChain 50 0   0  10 StatusIdle   0   0  500 50
private def c1Expected : Chain := mkExitChain 50 150 0  10 StatusQueued 150 60 500 50
private def c2Expected : Chain := mkExitChain 60 150 0  10 StatusQueued 150 60 500 50
private def c3Expected : Chain := mkExitChain 60 150 60 10 StatusReady  150 60 500 50

/-- Post-external-interference chain: an external benign tx credits `+25` SPL tokens to `kVaultAta`
    (`500 -> 525`), credits `+500` lamports to `kVault` (`1000 -> 1500`), and ticks slot `50 -> 52`. -/
private def c1Donated  : Chain := mkExitChain 52 150 0  10 StatusQueued 150 60 525 50 1500
private def c2Donated  : Chain := mkExitChain 60 150 0  10 StatusQueued 150 60 525 50 1500
private def c3Donated  : Chain := mkExitChain 60 150 60 10 StatusReady  150 60 525 50 1500

private def isOff : IsOffCurvePda := fun _ => False
private def isPda : Pubkey → Prop := fun _ => False
private def allowSign : Pubkey → Prop := fun _ => True

private abbrev ExitStep := DslChainStep kPid delayedExitDispatch defaultCpiHandler isOff isPda allowSign
private abbrev ExitReach := DslChainReach kPid delayedExitDispatch defaultCpiHandler isOff isPda allowSign

private theorem commitTx_eq_of_accts {c c' : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {sPost : SvmState} (hSlot : c.slot = c'.slot)
    (hEpSt : c.epochStartTimestamp = c'.epochStartTimestamp) (hEp : c.epoch = c'.epoch)
    (hLdr : c.leaderScheduleEpoch = c'.leaderScheduleEpoch) (hUnix : c.unixTimestamp = c'.unixTimestamp)
    (hRent : c.rent = c'.rent)
    (hAccts : ∀ k, (commitTx c metas signers sPost).accts k = c'.accts k) :
    commitTx c metas signers sPost = c' := by
  cases c'
  unfold commitTx at hAccts ⊢
  dsimp only at hSlot hEpSt hEp hLdr hUnix hRent hAccts ⊢
  congr 1
  exact funext hAccts

private def optAcctEq : Option ChainAcct → Option ChainAcct → Bool
  | none, none => true
  | some a, some b =>
    (a.key == b.key) && (a.owner == b.owner) && (a.lamports == b.lamports) &&
    (a.data.data == b.data.data) && (a.executable == b.executable)
  | _, _ => false

private theorem optAcctEq_sound : ∀ {a b : Option ChainAcct}, optAcctEq a b = true → a = b
  | none, none, _ => rfl
  | some ⟨_, _, _, ⟨_⟩, _⟩, some ⟨_, _, _, ⟨_⟩, _⟩, h => by
    simp only [optAcctEq, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h
    rfl

private theorem step_vt_ok {c cExp : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hSlot : c.slot = cExp.slot) (hEpSt : c.epochStartTimestamp = cExp.epochStartTimestamp)
    (hEp : c.epoch = cExp.epoch) (hLdr : c.leaderScheduleEpoch = cExp.leaderScheduleEpoch)
    (hUnix : c.unixTimestamp = cExp.unixTimestamp) (hRent : c.rent = cExp.rent)
    (hRoEq : ∀ k, k ≠ kVault → k ≠ kTicket → metaIsWritable metas k = false ∧ c.accts k = cExp.accts k)
    (hCheck : (match runStepState c metas signers ix with
      | .ok () s =>
        let cPost := commitTx c metas signers s
        s.cpiTrace.isEmpty && optAcctEq (cPost.accts kVault) (cExp.accts kVault) &&
        optAcctEq (cPost.accts kTicket) (cExp.accts kTicket)
      | .err _ _ => false) = true) :
    ∃ s, runStepState c metas signers ix = .ok () s ∧
      commitTx c metas signers s = cExp ∧ s.cpiTrace = [] := by
  cases hR : runStepState c metas signers ix with
  | err _ _ => rw [hR] at hCheck
               exact Bool.noConfusion hCheck
  | ok u s =>
    cases u
    rw [hR] at hCheck
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hCheck
    refine ⟨s, rfl, commitTx_eq_of_accts hSlot hEpSt hEp hLdr hUnix hRent fun k => ?_, hCheck.1.1⟩
    by_cases hV : k = kVault
    · subst hV
      exact optAcctEq_sound hCheck.1.2
    · by_cases hT : k = kTicket
      · subst hT
        exact optAcctEq_sound hCheck.2
      · obtain ⟨hRo, hEq⟩ := hRoEq k hV hT
        rw [commitTx_readOnly_eq c metas signers s hRo, hEq]

private theorem ro_vt_metas {kOther : Pubkey} {k : Pubkey} (hV : k ≠ kVault) (hT : k ≠ kTicket) :
    metaIsWritable [⟨kVault, true⟩, ⟨kTicket, true⟩, ⟨kOther, false⟩] k = false := by
  simp only [metaIsWritable, List.any_cons, List.any_nil, Bool.and_false, Bool.and_true, Bool.or_false,
    beq_false_of_ne (Ne.symm hV), beq_false_of_ne (Ne.symm hT)]

private theorem step1_req_ok :
    ∃ s1, runStepState initChain reqMetas [kUser] reqIx = .ok () s1 ∧
      commitTx initChain reqMetas [kUser] s1 = c1Expected ∧ s1.cpiTrace = [] :=
  step_vt_ok rfl rfl rfl rfl rfl rfl
    (fun _ hV hT => ⟨ro_vt_metas hV hT, mkExitChain_nonVT_eq hV hT⟩) (by decide +kernel)

private theorem step3_crank_ok :
    ∃ s3, runStepState c2Expected crankMetas [kKeeper] crankIx = .ok () s3 ∧
      commitTx c2Expected crankMetas [kKeeper] s3 = c3Expected ∧ s3.cpiTrace = [] :=
  step_vt_ok rfl rfl rfl rfl rfl rfl
    (fun _ hV hT => ⟨ro_vt_metas hV hT, mkExitChain_nonVT_eq hV hT⟩) (by decide +kernel)

private theorem step3_donated_crank_ok :
    ∃ s3, runStepState c2Donated crankMetas [kKeeper] crankIx = .ok () s3 ∧
      commitTx c2Donated crankMetas [kKeeper] s3 = c3Donated ∧ s3.cpiTrace = [] :=
  step_vt_ok rfl rfl rfl rfl rfl rfl
    (fun _ hV hT => ⟨ro_vt_metas hV hT, mkExitChain_nonVT_eq hV hT⟩) (by decide +kernel)

private theorem step_withdraw_ok_at (c3 : Chain) (vPost : UInt64)
    (hCheck : (match runStepState c3 withdrawMetas [kAuth] withdrawIx with
      | .ok () s =>
        let c4 := commitTx c3 withdrawMetas [kAuth] s
        let payOk := match c3.accts kVaultAta, c4.accts kVaultAta, c3.accts kUserAta, c4.accts kUserAta with
          | some v0, some vF, some u0, some uF =>
            (vF.splAmount.toNat + (150 : UInt64).toNat == v0.splAmount.toNat) &&
            (uF.splAmount.toNat == u0.splAmount.toNat + (150 : UInt64).toNat)
          | _, _, _, _ => false
        (s.cpiTrace.length == 1) && (readU64Acct c4 kVault 0 == 0) &&
        (readU64Acct c4 kVault 8 == 60) && (readU64Acct c4 kTicket 0 == StatusIdle) &&
        (readU64Acct c4 kTicket 8 == 0) && (readSplAcct c4 kVaultAta == vPost) &&
        (readSplAcct c4 kUserAta == 200) && payOk
      | .err _ _ => false) = true) :
    ∃ s4, runStepState c3 withdrawMetas [kAuth] withdrawIx = .ok () s4 ∧
      let c4 := commitTx c3 withdrawMetas [kAuth] s4
      s4.cpiTrace.length = 1 ∧ readU64Acct c4 kVault 0 = 0 ∧ readU64Acct c4 kVault 8 = 60 ∧
      readU64Acct c4 kTicket 0 = StatusIdle ∧ readU64Acct c4 kTicket 8 = 0 ∧
      readSplAcct c4 kVaultAta = vPost ∧ readSplAcct c4 kUserAta = 200 ∧
      ExactSplPayout kVaultAta kUserAta 150 c3 c4 := by
  cases hR : runStepState c3 withdrawMetas [kAuth] withdrawIx with
  | err _ _ => rw [hR] at hCheck
               exact Bool.noConfusion hCheck
  | ok u s4 =>
    cases u
    rw [hR] at hCheck
    simp only [Bool.and_eq_true, beq_iff_eq] at hCheck
    refine ⟨s4, rfl, hCheck.1.1.1.1.1.1.1, hCheck.1.1.1.1.1.1.2, hCheck.1.1.1.1.1.2,
      hCheck.1.1.1.1.2, hCheck.1.1.1.2, hCheck.1.1.2, hCheck.1.2, ?_⟩
    have hPay := hCheck.2
    unfold ExactSplPayout
    split at hPay
    · simp only [Bool.and_eq_true, beq_iff_eq] at hPay
      exact hPay
    · exact Bool.noConfusion hPay

private theorem step4_withdraw_ok :
    ∃ s4, runStepState c3Expected withdrawMetas [kAuth] withdrawIx = .ok () s4 ∧
      let c4 := commitTx c3Expected withdrawMetas [kAuth] s4
      s4.cpiTrace.length = 1 ∧ readU64Acct c4 kVault 0 = 0 ∧ readU64Acct c4 kVault 8 = 60 ∧
      readU64Acct c4 kTicket 0 = StatusIdle ∧ readU64Acct c4 kTicket 8 = 0 ∧
      readSplAcct c4 kVaultAta = 350 ∧ readSplAcct c4 kUserAta = 200 ∧
      ExactSplPayout kVaultAta kUserAta 150 c3Expected c4 :=
  step_withdraw_ok_at c3Expected 350 (by decide +kernel)

private theorem step4_donated_withdraw_ok :
    ∃ s4, runStepState c3Donated withdrawMetas [kAuth] withdrawIx = .ok () s4 ∧
      let c4 := commitTx c3Donated withdrawMetas [kAuth] s4
      s4.cpiTrace.length = 1 ∧ readU64Acct c4 kVault 0 = 0 ∧ readU64Acct c4 kVault 8 = 60 ∧
      readU64Acct c4 kTicket 0 = StatusIdle ∧ readU64Acct c4 kTicket 8 = 0 ∧
      readSplAcct c4 kVaultAta = 375 ∧ readSplAcct c4 kUserAta = 200 ∧
      ExactSplPayout kVaultAta kUserAta 150 c3Donated c4 :=
  step_withdraw_ok_at c3Donated 375 (by decide +kernel)

/-- Concrete end-to-end instantiation of `delayedExitDispatch_universal_liveness` against
    `delayedExitDispatch` + `defaultCpiHandler` + initialized SPL mint (`500 -> 350`, `50 -> 200`). -/
theorem concrete_4stage_delayed_exit_live :
    ∃ (c1 c3 cFinal : Chain) (sWd : SvmState),
      ExitReach initChain cFinal
        [.tx reqMetas [kUser] reqIx, .slotAdvance (c1.slot + 10),
         .tx crankMetas [kKeeper] crankIx, .tx withdrawMetas [kAuth] withdrawIx] ∧
      ChainTrace kPid delayedExitDispatch isOff isPda allowSign initChain cFinal ∧
      runStepState c3 withdrawMetas [kAuth] withdrawIx = .ok () sWd ∧
      cFinal = commitTx c3 withdrawMetas [kAuth] sWd ∧
      sWd.cpiTrace.length = 1 ∧
      readU64Acct cFinal kTicket 0 = StatusIdle ∧
      ExactSplPayout kVaultAta kUserAta 150 initChain cFinal :=
  delayedExitDispatch_universal_liveness (amt := 150) (delay := 10)
    (Pre := (· = initChain)) (Queued := (· = c1Expected))
    (Matured := (· = c2Expected)) (Ready := (· = c3Expected))
    (fun c hEq => by
      subst hEq
      decide)
    (fun c hEq => by
      subst hEq
      obtain ⟨s1, hR1, hC1, _⟩ := step1_req_ok
      exact ⟨fun _ _ => ⟨trivial, fun h => h⟩, s1, hR1, hC1,
        hC1 ▸ mkExitChain_nonVT_eq (by decide) (by decide),
        hC1 ▸ mkExitChain_nonVT_eq (by decide) (by decide)⟩)
    (fun c hEq => by
      subst hEq
      rfl)
    (fun c hEq => by
      subst hEq
      obtain ⟨s3, hR3, hC3, _⟩ := step3_crank_ok
      exact ⟨fun _ _ => ⟨trivial, fun h => h⟩, s3, hR3, hC3,
        hC3 ▸ mkExitChain_nonVT_eq (by decide) (by decide),
        hC3 ▸ mkExitChain_nonVT_eq (by decide) (by decide)⟩)
    (fun c hEq => by
      subst hEq
      obtain ⟨s4, hR4, hTr4, _, _, hT0, _, _, _, hPay⟩ := step4_withdraw_ok
      exact ⟨fun _ _ => ⟨trivial, fun h => h⟩, s4, hR4, hTr4, hT0, hPay⟩)
    initChain rfl

/-- Genuine Agave `externalBenign` transition from `c1Expected` to `c1Donated`:
    unsolicited `+25` SPL donation to `kVaultAta` (`500 -> 525`), `+500` lamport credit to `kVault`
    (`1000 -> 1500`), and slot advance `50 -> 52` satisfy all Agave ownership & SPL authority rules. -/
private theorem external_donation_step : ExitStep c1Expected .externalBenign c1Donated := by
  refine .externalBenign ?_ ?_ ?_ (by decide)
  · intro k a hGet hOwn
    dsimp only [c1Expected, mkExitChain] at hGet
    have hK : a.key = k := beq_iff_eq.mp (List.find?_some (p := fun x : ChainAcct => x.key == k) hGet)
    have hMem := List.mem_of_find?_eq_some hGet
    simp only [mkExitAccts, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨1500, by decide, hK ▸ rfl⟩
    · exact ⟨1000, by decide, hK ▸ rfl⟩
    · exact absurd hOwn (by decide)
    · exact absurd hOwn (by decide)
    · exact absurd hOwn (by decide)
    · exact absurd hOwn (by decide)
    · exact absurd hOwn (by decide)
    · exact absurd hOwn (by decide)
    · exact absurd hOwn (by decide)
  · intro k a' hNone hSome _
    dsimp only [c1Expected, c1Donated, mkExitChain] at hNone hSome
    have hK : a'.key = k := beq_iff_eq.mp (List.find?_some (p := fun x : ChainAcct => x.key == k) hSome)
    have hAll := List.find?_eq_none.mp hNone
    have hMem := List.mem_of_find?_eq_some hSome
    have hIn : k ∈ (mkExitAccts 150 0 10 StatusQueued 150 60 500 50 1000).map (·.key) := by
      have hKeys : (mkExitAccts 150 0 10 StatusQueued 150 60 525 50 1500).map (·.key) =
          (mkExitAccts 150 0 10 StatusQueued 150 60 500 50 1000).map (·.key) := by
        simp only [mkExitAccts, List.map_cons, List.map_nil]
      rw [← hKeys]
      exact List.mem_map.mpr ⟨a', hMem, hK⟩
    obtain ⟨x, hxMem, hxKey⟩ := List.mem_map.mp hIn
    exact False.elim (hAll x hxMem (beq_iff_eq.mpr hxKey))
  · intro _ _ _ _ hCannot _ _
    rcases hCannot with ⟨hOff, _⟩ | ⟨_, hNotSign⟩
    · exact False.elim hOff
    · exact False.elim (hNotSign trivial)

/-- Nonempty external-interference witness (Item `#17` P1-3) exercising `delayedExitLiveness_after_external`
    with a real `+25` SPL donation & `+500` lamport credit (`c1Expected -> c1Donated`), exposing the
    `c1Donated` continuation, extended full trace, `ChainTrace`, `StatusIdle`, and `375 / 200` payout. -/
theorem concrete_external_donation_preserves_exit_liveness :
    ∃ cFinal trTail,
      ExitReach c1Donated cFinal trTail ∧
      ExitReach initChain cFinal (([.tx reqMetas [kUser] reqIx] ++ [.externalBenign]) ++ trTail) ∧
      ChainTrace kPid delayedExitDispatch isOff isPda allowSign initChain cFinal ∧
      readU64Acct cFinal kTicket 0 = StatusIdle ∧
      ExactSplPayout kVaultAta kUserAta 150 c1Donated cFinal ∧
      readSplAcct cFinal kVaultAta = 375 ∧
      readSplAcct cFinal kUserAta = 200 := by
  obtain ⟨s1, hR1, hC1, _⟩ := step1_req_ok
  have hStep1 : ExitReach initChain c1Expected [.tx reqMetas [kUser] reqIx] :=
    .single (by
      rw [← hC1]
      exact .dslTx initChain reqMetas [kUser] reqIx s1 (fun _ _ => ⟨trivial, fun h => h⟩) hR1)
  have hExt : ReachChain (fun a _ b => ExitStep a .externalBenign b ∧ b = c1Donated)
      c1Expected c1Donated [LivenessEvent.externalBenign] :=
    .single ⟨external_donation_step, rfl⟩
  have hCrankStage : LivenessStage ExitStep
      (fun c => c = c2Expected ∨ c = c2Donated) (fun c => c = c3Expected ∨ c = c3Donated)
      (fun c2 c3 => c3.accts kVaultAta = c2.accts kVaultAta ∧ c3.accts kUserAta = c2.accts kUserAta) :=
    dslStep (fun _ => crankMetas) (fun _ => [kKeeper]) (fun _ => crankIx) fun c hM => by
      rcases hM with rfl | rfl
      · obtain ⟨s3, hR3, hC3, _⟩ := step3_crank_ok
        exact ⟨fun _ _ => ⟨trivial, fun h => h⟩, s3, hR3, Or.inl hC3,
          hC3 ▸ mkExitChain_nonVT_eq (by decide) (by decide),
          hC3 ▸ mkExitChain_nonVT_eq (by decide) (by decide)⟩
      · obtain ⟨s3, hR3, hC3, _⟩ := step3_donated_crank_ok
        exact ⟨fun _ _ => ⟨trivial, fun h => h⟩, s3, hR3, Or.inr hC3,
          hC3 ▸ mkExitChain_nonVT_eq (by decide) (by decide),
          hC3 ▸ mkExitChain_nonVT_eq (by decide) (by decide)⟩
  have hWdStage : LivenessStage ExitStep
      (fun c => c = c3Expected ∨ c = c3Donated)
      (fun c => readU64Acct c kTicket 0 = StatusIdle)
      (ExactSplPayout kVaultAta kUserAta 150) :=
    (dslCpiStep (fun _ => withdrawMetas) (fun _ => [kAuth]) (fun _ => withdrawIx)
      (fun s => s.cpiTrace.length = 1) fun c hR => by
      rcases hR with rfl | rfl
      · obtain ⟨s4, hR4, hTr4, _, _, hT0, _, _, _, hPay⟩ := step4_withdraw_ok
        exact ⟨fun _ _ => ⟨trivial, fun h => h⟩, s4, hR4, hTr4, hT0, hPay⟩
      · obtain ⟨s4, hR4, hTr4, _, _, hT0, _, _, _, hPay⟩ := step4_donated_withdraw_ok
        exact ⟨fun _ _ => ⟨trivial, fun h => h⟩, s4, hR4, hTr4, hT0, hPay⟩).conseq
      (fun _ h => h) (fun _ _ _ hQ _ => hQ) (fun _ _ _ _ h => h.1)
  obtain ⟨cFinal, trTail, hCont, hFull, hIdle, hPay⟩ :=
    delayedExitLiveness_after_external
      (Pre := (· = initChain)) (Queued := fun c => c = c1Expected ∨ c = c1Donated)
      (Matured := fun c => c = c2Expected ∨ c = c2Donated)
      (Ready := fun c => c = c3Expected ∨ c = c3Donated)
      (ReqRel := fun _ _ => True)
      (CrankRel := fun c2 c3 => c3.accts kVaultAta = c2.accts kVaultAta ∧ c3.accts kUserAta = c2.accts kUserAta)
      (WithdrawRel := ExactSplPayout kVaultAta kUserAta 150)
      (PayoutSpec := fun _ c1' cF => ExactSplPayout kVaultAta kUserAta 150 c1' cF)
      (ExtStep := fun a b => ExitStep a .externalBenign b ∧ b = c1Donated)
      (fun _ _ h => h.1)
      (fun _ _ _ h => ⟨Or.inr h.2, fun _ _ => trivial⟩)
      (fun _ => 60)
      (fun c hQ => by
        rcases hQ with rfl | rfl
        · decide
        · decide)
      (fun c hQ => by
        rcases hQ with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl)
      hCrankStage hWdStage
      (fun _ _ _ _ _ _ _ _ _ _ _ ⟨hAc2, _⟩ ⟨hV3, hU3⟩ hPay34 => by
        unfold ExactSplPayout at hPay34 ⊢
        rw [hV3, hAc2, hU3, hAc2] at hPay34
        exact hPay34)
      rfl hStep1 (Or.inl rfl) trivial hExt
  have hBals : readSplAcct cFinal kVaultAta = 375 ∧ readSplAcct cFinal kUserAta = 200 := by
    have hV0 : c1Donated.accts kVaultAta =
        some ⟨kVaultAta, splTokenProgId, 1000, mkSplData kMint kAuth 525, false⟩ := rfl
    have hU0 : c1Donated.accts kUserAta =
        some ⟨kUserAta, splTokenProgId, 1000, mkSplData kMint kAuth 50, false⟩ := rfl
    have hVA : (⟨kVaultAta, splTokenProgId, 1000, mkSplData kMint kAuth 525, false⟩ : ChainAcct).splAmount = 525 := by
      decide +kernel
    have hUA : (⟨kUserAta, splTokenProgId, 1000, mkSplData kMint kAuth 50, false⟩ : ChainAcct).splAmount = 50 := by
      decide +kernel
    have hPay' := hPay
    unfold ExactSplPayout at hPay'
    rw [hV0, hU0] at hPay'
    cases hVF : cFinal.accts kVaultAta with
    | none => simp [hVF] at hPay'
    | some vF =>
      cases hUF : cFinal.accts kUserAta with
      | none => simp [hVF, hUF] at hPay'
      | some uF =>
        rw [hVF, hUF] at hPay'
        dsimp only at hPay'
        rw [hVA, hUA] at hPay'
        simp only [readSplAcct, hVF, hUF]
        exact ⟨UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (Nat.add_right_cancel hPay'.1)),
          UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hPay'.2)⟩
  exact ⟨cFinal, trTail, hCont, by simpa using hFull, chainTrace_of_dslChainReach hFull,
    hIdle, hPay, hBals.1, hBals.2⟩

/-- Pre-CPI early-withdraw rejection witness (Item `#18` + `#17` integration) with `defaultCpiHandler`:
    attempting `withdrawClaim` on `c1Expected` at `slot = 55 < unlockSlot = 60` rejects with
    `ErrNotReady` AND emits ZERO CPIs (`post.cpiTrace = []`). -/
theorem concrete_early_withdraw_rejects_no_cpi :
    let cEarly := { c1Expected with slot := 55 }
    match runStepState cEarly withdrawMetas [kAuth] withdrawIx with
    | .err code post => code = ErrNotReady ∧ post.cpiTrace = []
    | .ok _ _ => False := by
  dsimp only
  have hCheck : (match runStepState { c1Expected with slot := 55 } withdrawMetas [kAuth] withdrawIx with
    | .err code post => (code == ErrNotReady) && post.cpiTrace.isEmpty
    | .ok _ _ => false) = true := by decide +kernel
  cases hR : runStepState { c1Expected with slot := 55 } withdrawMetas [kAuth] withdrawIx with
  | ok _ _ => rw [hR] at hCheck
              exact Bool.noConfusion hCheck
  | err code post =>
    rw [hR] at hCheck
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hCheck
    exact hCheck

/-- Universal Item `#18` error-side `cpiTrace` theorem applied directly to `withdrawClaimEntry`:
    for ANY valid tx bundle, any rejection leaves `post.cpiTrace = st.cpiTrace` in 2 lines! -/
theorem withdrawClaimEntry_err_preserves_cpiTrace
    {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (b : TxSlotBundle c ms sg ix pid ms.length) {st post : SvmState}
    (hMem : st.mem = b.sPre.mem) (hLen : 7 ≤ ms.length)
    (hNd : ∀ j : Fin 7, b.nonDup (prefixIndex 7 hLen j) = true) {e : UInt64}
    (hErr : withdrawClaimEntry ACC_MEM_LO st = .err e post) : post.cpiTrace = st.cpiTrace := by
  rw [withdrawClaimEntry_eq] at hErr
  exact verifiedCpiEffectHandler_entry_err_cpiTrace b hMem Err.invalidAccountData hLen hNd
    withdrawClaim withdrawClaim_bounded PreservesCpiTraceBoth.getClockSlot trivial hErr

/-! ### 4. Live Strict-Certified 0-Heap Compilation Gate (All 4 Entrypoints) & Axiom Audit -/

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let env ← Lean.getEnv
  let targets : List Lean.Name := [
    ``requestExitEntry, ``keeperCrankEntry, ``withdrawClaimEntry, ``delayedExitDispatch
  ]
  for nm in targets do
    match LeanSVM.Compiler.compileEntrypointCertifiedStrict env nm with
    | .ok res =>
      if !res.lowerValid then
        throwError "compileEntrypointCertifiedStrict lowerValid=false for {nm}"
      if res.heapBytes != 0 then
        throwError "compileEntrypointCertifiedStrict allocated {res.heapBytes} heap bytes for {nm}"
      Lean.logInfo
        m!"[CERTIFIED STRICT] {nm}: insns={res.insnCount} stack={res.stackBytes}B heap={res.heapBytes}B"
    | .error err =>
      throwError "compileEntrypointCertifiedStrict failed for {nm}: {err}"

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslLiveness."
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslLivenessTest."

end LeanSVM.Verify.DslLivenessTest
