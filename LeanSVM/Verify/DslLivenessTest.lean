import LeanSVM.Verify.DslLiveness
import LeanSVM.Compiler.Driver
import LeanSVM.Compiler.CertifyDriver
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.DslLivenessTest
End-to-end tests for Item `#17` (`LeanSVM.Verify.DslLiveness`) combined with Item `#18`
(`LeanSVM.Verify.DslCpiTraceErr`):
1. Strict-certified 0-heap compiled 3-op delayed-exit protocol (`requestExit`, `keeperCrank`,
   `withdrawClaim` with SPL CPI, plus unified dispatcher `delayedExitDispatch`).
2. Universal `∀` 4-stage liveness composition (`universal_delayed_exit_liveness`) via
   `DslLiveness.delayedExitLiveness` (`request -> slotAdvance -> keeperCrank -> withdraw`) and
   `DslLiveness.composeLiveness3` (`request -> wait -> withdraw` / external-interference survival).
3. Concrete end-to-end 4-stage `DslChainReach` witness firing all 4 stages through the real
   compiled `delayedExitDispatch` + `serializeTxWithCpi` + `commitTx`, verifying exact state & SPL
   payout (`vaultAta: 500 -> 350`, `userAta: 50 -> 200`, `cpiTrace.length = 1`).
4. Concrete pre-CPI early-withdraw reject witness using Item `#18` (`DslCpiTraceErr`) proving
   rejection with `ErrNotReady` and `post.cpiTrace = []`.
5. `compileEntrypointCertifiedStrict` 0-heap gate on all 4 entrypoints + `Hygiene.auditNamespace`.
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

/-- Op 0 (`requestExit`): `[0: vault(W, prog), 1: ticket(W, prog), 2: user(S)]`, ix = `[op(8B), amt(8B)]`.
    Vault: `[0: totalQueued, 8: lastCrankSlot, 16: delaySlots]`.
    Ticket: `[0: status, 8: amount, 16: unlockSlot]`. -/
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

/-- Op 1 (`keeperCrank`): `[0: vault(W, prog), 1: ticket(W, prog), 2: keeper(S)]`, ix = `[op(8B)]`.
    Advances matured queued ticket (`slot >= unlockSlot`) to `StatusReady` and stamps `lastCrankSlot`. -/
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

/-- Op 2 (`withdrawClaim`): 7-account SPL `TransferChecked` CPI handler consuming a `StatusReady`
    ticket at `slot >= unlockSlot`, clearing the ticket, and transferring `amt` to `userAta`. -/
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

/-- Single unified compiled 3-op Solana entrypoint dispatching on the leading `UInt64` opcode. -/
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

/-! ### 2. Universal `∀` Multi-Tx Liveness Composition (`request -> wait -> crank -> withdraw`) -/

/-- Exact balance-transfer payout specification pinning source debit and destination credit. -/
def ExactSplPayout (vaultAta userAta : Pubkey) (amt : UInt64) (c0 cFinal : Chain) : Prop :=
  match c0.accts vaultAta, cFinal.accts vaultAta, c0.accts userAta, cFinal.accts userAta with
  | some v0, some vF, some u0, some uF =>
    vF.splAmount.toNat + amt.toNat = v0.splAmount.toNat ∧
    uF.splAmount.toNat = u0.splAmount.toNat + amt.toNat
  | _, _, _, _ => False

/-- Universal 4-stage delayed-exit liveness theorem composed via `DslLiveness.delayedExitLiveness`:
    given ANY protocol realization of the 3 DSL stages (`requestExit`, `keeperCrank`, `withdrawClaim`)
    preserving accounts across request/crank and transferring `amt` on withdraw, EVERY valid initial
    chain `c0` reaches a claimed state `cFinal` along an explicit `DslChainReach` trace delivering
    `ExactSplPayout vaultAta userAta amt c0 cFinal`. -/
theorem universal_delayed_exit_liveness
    {progId vaultAta userAta : Pubkey} {entrypoint : Ptr → SolanaM Unit}
    {cpi : VerifyCpiHandler} {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners : Pubkey → Prop}
    {amt delay : UInt64}
    {Pre Queued Matured Ready Claimed : Chain → Prop}
    (hNoWrap : ∀ c, Queued c → c.slot.toNat + delay.toNat < 2 ^ 64)
    (hReq : LivenessStage (DslChainStep progId entrypoint cpi isOffCurve isProgPda allowedSigners)
      Pre Queued (fun c0 c1 => c1.accts vaultAta = c0.accts vaultAta ∧ c1.accts userAta = c0.accts userAta))
    (hWaitMatured : ∀ c, Queued c → Matured { c with slot := c.slot + delay })
    (hCrank : LivenessStage (DslChainStep progId entrypoint cpi isOffCurve isProgPda allowedSigners)
      Matured Ready (fun c2 c3 => c3.accts vaultAta = c2.accts vaultAta ∧ c3.accts userAta = c2.accts userAta))
    (hWithdraw : LivenessStage (DslChainStep progId entrypoint cpi isOffCurve isProgPda allowedSigners)
      Ready Claimed (ExactSplPayout vaultAta userAta amt)) :
    ∀ c0, Pre c0 →
      ∃ cFinal tr,
        DslChainReach progId entrypoint cpi isOffCurve isProgPda allowedSigners c0 cFinal tr ∧
        Claimed cFinal ∧ ExactSplPayout vaultAta userAta amt c0 cFinal := by
  refine delayedExitLiveness hReq (fun c => c.slot + delay) ?_ hWaitMatured hCrank hWithdraw ?_
  · intro c hQ
    have hNw := hNoWrap c hQ
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt hNw]
    omega
  · intro c0 c1 c2 c3 c4 _ _ _ _ _ ⟨hV1, hU1⟩ ⟨hAc2, _⟩ ⟨hV3, hU3⟩ hPay34
    unfold ExactSplPayout at hPay34 ⊢
    rw [hV3, hAc2, hV1, hU3, hAc2, hU1] at hPay34
    exact hPay34

/-! ### 3. Concrete Non-Vacuous End-to-End 4-Stage Witness & Pre-CPI Reject Witness -/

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

private def mkSplData (mint owner : Pubkey) (amt : UInt64) : ByteArray :=
  let mB := (pubkeyToBytes mint).toArray
  let oB := (pubkeyToBytes owner).toArray
  let aB := (u64ToLeBytes amt).toArray
  ⟨Array.ofFn fun i : Fin 165 =>
    if i.val < 32 then mB.getD i.val 0
    else if i.val < 64 then oB.getD (i.val - 32) 0
    else if i.val < 72 then aB.getD (i.val - 64) 0
    else if i.val == 108 then 1 else 0⟩

/-- Real SPL Token `TransferChecked` mock callee used by `withdrawClaim`. -/
private def splTransferCpiHandler : VerifyCpiHandler := fun mem inv =>
  if inv.dataLen < 10 || mem inv.dataPtr != 12 then (1, mem)
  else
    let amt := memReadU64 mem (inv.dataPtr + 1)
    match inv.infos with
    | src :: _ :: dst :: _ =>
      let sBal := memReadU64 mem (src.dataPtr + 64)
      let dBal := memReadU64 mem (dst.dataPtr + 64)
      if sBal < amt then (Err.insufficientFunds, mem)
      else (0, memWriteU64 (memWriteU64 mem (src.dataPtr + 64) (sBal - amt)) (dst.dataPtr + 64) (dBal + amt))
    | _ => (1, mem)

private def mkExitChain (curSlot totalQ lastCrank delay status tAmt unlock vBal uBal : UInt64) : Chain where
  slot := curSlot
  accts := fun k =>
    if k == kVault then some ⟨kVault, kPid, 1000, mkWords3 totalQ lastCrank delay, false⟩
    else if k == kTicket then some ⟨kTicket, kPid, 1000, mkWords3 status tAmt unlock, false⟩
    else if k == kVaultAta then some ⟨kVaultAta, splTokenProgId, 1000, mkSplData kMint kAuth vBal, false⟩
    else if k == kMint then some ⟨kMint, splTokenProgId, 1000, ⟨Array.replicate 82 0⟩, false⟩
    else if k == kUserAta then some ⟨kUserAta, splTokenProgId, 1000, mkSplData kMint kAuth uBal, false⟩
    else if k == splTokenProgId then some ⟨splTokenProgId, systemProgId, 1, ByteArray.empty, true⟩
    else if k == kUser then some ⟨kUser, systemProgId, 1000, ByteArray.empty, false⟩
    else if k == kKeeper then some ⟨kKeeper, systemProgId, 1000, ByteArray.empty, false⟩
    else if k == kAuth then some ⟨kAuth, systemProgId, 1000, ByteArray.empty, false⟩
    else none
  keysConsistent := by
    intro k a h
    split at h
    · next hEq => cases h
                  exact (beq_iff_eq.mp hEq).symm
    · split at h
      · next hEq => cases h
                    exact (beq_iff_eq.mp hEq).symm
      · split at h
        · next hEq => cases h
                      exact (beq_iff_eq.mp hEq).symm
        · split at h
          · next hEq => cases h
                        exact (beq_iff_eq.mp hEq).symm
          · split at h
            · next hEq => cases h
                          exact (beq_iff_eq.mp hEq).symm
            · split at h
              · next hEq => cases h
                            exact (beq_iff_eq.mp hEq).symm
              · split at h
                · next hEq => cases h
                              exact (beq_iff_eq.mp hEq).symm
                · split at h
                  · next hEq => cases h
                                exact (beq_iff_eq.mp hEq).symm
                  · split at h
                    · next hEq => cases h
                                  exact (beq_iff_eq.mp hEq).symm
                    · cases h

private def reqMetas : List TxAccMeta := [⟨kVault, true⟩, ⟨kTicket, true⟩, ⟨kUser, false⟩]
private def crankMetas : List TxAccMeta := [⟨kVault, true⟩, ⟨kTicket, true⟩, ⟨kKeeper, false⟩]
private def withdrawMetas : List TxAccMeta := [
  ⟨kVault, true⟩, ⟨kTicket, true⟩, ⟨kVaultAta, true⟩, ⟨kMint, false⟩,
  ⟨kUserAta, true⟩, ⟨splTokenProgId, false⟩, ⟨kAuth, false⟩
]

private def reqIx : ByteArray := mkWords2 0 150
private def crankIx : ByteArray := mkWord1 1
private def withdrawIx : ByteArray := mkWord1 2

private def runStepState (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) :
    SvmStep Unit :=
  delayedExitDispatch ACC_MEM_LO
    { serializeTxWithCpi c metas signers ix kPid splTransferCpiHandler with stackSp := STACK_MEM_HI }

private def initChain  : Chain := mkExitChain 50 0   0  10 StatusIdle   0   0  500 50
private def c1Expected : Chain := mkExitChain 50 150 0  10 StatusQueued 150 60 500 50
private def c2Expected : Chain := mkExitChain 60 150 0  10 StatusQueued 150 60 500 50
private def c3Expected : Chain := mkExitChain 60 150 60 10 StatusReady  150 60 500 50

private def isOff : IsOffCurvePda := fun _ => False
private def isPda : Pubkey → Prop := fun _ => False
private def allowSign : Pubkey → Prop := fun _ => True

private abbrev ExitStep := DslChainStep kPid delayedExitDispatch splTransferCpiHandler isOff isPda allowSign
private abbrev ExitReach := DslChainReach kPid delayedExitDispatch splTransferCpiHandler isOff isPda allowSign

private def readU64Acct (c : Chain) (k : Pubkey) (off : Nat) : UInt64 :=
  match c.accts k with | some a => byteArrayReadU64 a.data off | none => 0

private def readSplAcct (c : Chain) (k : Pubkey) : UInt64 :=
  match c.accts k with | some a => a.splAmount | none => 0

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

private theorem optAcctEq_sound {a b : Option ChainAcct} (h : optAcctEq a b = true) : a = b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some _ => exact Bool.noConfusion h
  | some a =>
    cases b with
    | none => exact Bool.noConfusion h
    | some b =>
      cases a with
      | mk k1 o1 l1 d1 e1 =>
        cases b with
        | mk k2 o2 l2 d2 e2 =>
          cases d1
          cases d2
          simp only [optAcctEq, Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h
          rfl

private theorem step1_req_ok :
    ∃ s1, runStepState initChain reqMetas [kUser] reqIx = .ok () s1 ∧
      commitTx initChain reqMetas [kUser] s1 = c1Expected ∧
      s1.cpiTrace = [] := by
  have hCheck : (match runStepState initChain reqMetas [kUser] reqIx with
    | .ok () s =>
      let c1 := commitTx initChain reqMetas [kUser] s
      s.cpiTrace.isEmpty &&
      optAcctEq (c1.accts kVault) (c1Expected.accts kVault) &&
      optAcctEq (c1.accts kTicket) (c1Expected.accts kTicket)
    | .err _ _ => false) = true := by decide +kernel
  cases hR : runStepState initChain reqMetas [kUser] reqIx with
  | err _ _ =>
    rw [hR] at hCheck
    exact Bool.noConfusion hCheck
  | ok u s1 =>
    cases u
    rw [hR] at hCheck
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hCheck
    refine ⟨s1, rfl, commitTx_eq_of_accts rfl rfl rfl rfl rfl rfl fun k => ?_, hCheck.1.1⟩
    by_cases hV : k = kVault
    · subst hV
      exact optAcctEq_sound hCheck.1.2
    · by_cases hT : k = kTicket
      · subst hT
        exact optAcctEq_sound hCheck.2
      · have hRo : metaIsWritable reqMetas k = false := by
          simp only [reqMetas, metaIsWritable, List.any_cons, List.any_nil, Bool.and_false,
            Bool.and_true, Bool.or_false, beq_false_of_ne (Ne.symm hV), beq_false_of_ne (Ne.symm hT)]
        rw [commitTx_readOnly_eq initChain reqMetas [kUser] s1 hRo]
        simp only [initChain, c1Expected, mkExitChain, beq_false_of_ne hV, beq_false_of_ne hT,
          Bool.false_eq_true, ↓reduceIte]

private theorem step3_crank_ok :
    ∃ s3, runStepState c2Expected crankMetas [kKeeper] crankIx = .ok () s3 ∧
      commitTx c2Expected crankMetas [kKeeper] s3 = c3Expected ∧
      s3.cpiTrace = [] := by
  have hCheck : (match runStepState c2Expected crankMetas [kKeeper] crankIx with
    | .ok () s =>
      let c3 := commitTx c2Expected crankMetas [kKeeper] s
      s.cpiTrace.isEmpty &&
      optAcctEq (c3.accts kVault) (c3Expected.accts kVault) &&
      optAcctEq (c3.accts kTicket) (c3Expected.accts kTicket)
    | .err _ _ => false) = true := by decide +kernel
  cases hR : runStepState c2Expected crankMetas [kKeeper] crankIx with
  | err _ _ =>
    rw [hR] at hCheck
    exact Bool.noConfusion hCheck
  | ok u s3 =>
    cases u
    rw [hR] at hCheck
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hCheck
    refine ⟨s3, rfl, commitTx_eq_of_accts rfl rfl rfl rfl rfl rfl fun k => ?_, hCheck.1.1⟩
    by_cases hV : k = kVault
    · subst hV
      exact optAcctEq_sound hCheck.1.2
    · by_cases hT : k = kTicket
      · subst hT
        exact optAcctEq_sound hCheck.2
      · have hRo : metaIsWritable crankMetas k = false := by
          simp only [crankMetas, metaIsWritable, List.any_cons, List.any_nil, Bool.and_false,
            Bool.and_true, Bool.or_false, beq_false_of_ne (Ne.symm hV), beq_false_of_ne (Ne.symm hT)]
        rw [commitTx_readOnly_eq c2Expected crankMetas [kKeeper] s3 hRo]
        simp only [c2Expected, c3Expected, mkExitChain, beq_false_of_ne hV, beq_false_of_ne hT,
          Bool.false_eq_true, ↓reduceIte]

private theorem step4_withdraw_ok :
    ∃ s4, runStepState c3Expected withdrawMetas [kAuth] withdrawIx = .ok () s4 ∧
      let c4 := commitTx c3Expected withdrawMetas [kAuth] s4
      s4.cpiTrace.length = 1 ∧
      readU64Acct c4 kVault 0 = 0 ∧
      readU64Acct c4 kVault 8 = 60 ∧
      readU64Acct c4 kTicket 0 = StatusIdle ∧
      readU64Acct c4 kTicket 8 = 0 ∧
      readSplAcct c4 kVaultAta = 350 ∧
      readSplAcct c4 kUserAta = 200 ∧
      ExactSplPayout kVaultAta kUserAta 150 c3Expected c4 := by
  have hCheck : (match runStepState c3Expected withdrawMetas [kAuth] withdrawIx with
    | .ok () s =>
      let c4 := commitTx c3Expected withdrawMetas [kAuth] s
      let payOk := match c3Expected.accts kVaultAta, c4.accts kVaultAta,
          c3Expected.accts kUserAta, c4.accts kUserAta with
        | some v0, some vF, some u0, some uF =>
          (vF.splAmount.toNat + (150 : UInt64).toNat == v0.splAmount.toNat) &&
          (uF.splAmount.toNat == u0.splAmount.toNat + (150 : UInt64).toNat)
        | _, _, _, _ => false
      (s.cpiTrace.length == 1) &&
      (readU64Acct c4 kVault 0 == 0) &&
      (readU64Acct c4 kVault 8 == 60) &&
      (readU64Acct c4 kTicket 0 == StatusIdle) &&
      (readU64Acct c4 kTicket 8 == 0) &&
      (readSplAcct c4 kVaultAta == 350) &&
      (readSplAcct c4 kUserAta == 200) &&
      payOk
    | .err _ _ => false) = true := by decide +kernel
  cases hR : runStepState c3Expected withdrawMetas [kAuth] withdrawIx with
  | err _ _ =>
    rw [hR] at hCheck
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

/-- End-to-end concrete 4-stage `DslChainReach` witness through the real compiled
    `delayedExitDispatch` entrypoint: `requestExit(slot=50, amt=150)` -> `slotAdvance(60)` ->
    `keeperCrank(slot=60)` -> `withdrawClaim(slot=60, SPL CPI)` delivers exact payout
    (`vaultAta: 500 -> 350`, `userAta: 50 -> 200`), resets ticket to `IDLE`, and zeros `totalQueued`. -/
theorem concrete_4stage_delayed_exit_live :
    ∃ cFinal,
      ExitReach initChain cFinal
        [.tx reqMetas [kUser] reqIx, .slotAdvance 60,
         .tx crankMetas [kKeeper] crankIx, .tx withdrawMetas [kAuth] withdrawIx] ∧
      readU64Acct cFinal kVault 0 = 0 ∧
      readU64Acct cFinal kVault 8 = 60 ∧
      readU64Acct cFinal kTicket 0 = StatusIdle ∧
      readU64Acct cFinal kTicket 8 = 0 ∧
      readSplAcct cFinal kVaultAta = 350 ∧
      readSplAcct cFinal kUserAta = 200 := by
  obtain ⟨s1, hR1, hC1, _⟩ := step1_req_ok
  obtain ⟨s3, hR3, hC3, _⟩ := step3_crank_ok
  obtain ⟨s4, hR4, _, hV0, hV8, hT0, hT8, hVA, hUA, _⟩ := step4_withdraw_ok
  have hStep1 : ExitStep initChain (.tx reqMetas [kUser] reqIx) c1Expected := by
    rw [← hC1]
    exact .dslTx initChain reqMetas [kUser] reqIx s1 (fun _ _ => ⟨trivial, fun h => h⟩) hR1
  have hStep2 : ExitStep c1Expected (.slotAdvance 60) c2Expected :=
    .slotAdvance c1Expected 60 (by decide)
  have hStep3 : ExitStep c2Expected (.tx crankMetas [kKeeper] crankIx) c3Expected := by
    rw [← hC3]
    exact .dslTx c2Expected crankMetas [kKeeper] crankIx s3 (fun _ _ => ⟨trivial, fun h => h⟩) hR3
  have hStep4 : ExitStep c3Expected (.tx withdrawMetas [kAuth] withdrawIx)
      (commitTx c3Expected withdrawMetas [kAuth] s4) :=
    .dslTx c3Expected withdrawMetas [kAuth] withdrawIx s4 (fun _ _ => ⟨trivial, fun h => h⟩) hR4
  exact ⟨commitTx c3Expected withdrawMetas [kAuth] s4,
    .cons hStep1 (.cons hStep2 (.cons hStep3 (.single hStep4))),
    hV0, hV8, hT0, hT8, hVA, hUA⟩

/-- Non-vacuity instantiation of `universal_delayed_exit_liveness` (and `DslLiveness.delayedExitLiveness`
    + `dslStep` + `dslCpiStep`) on the real compiled `delayedExitDispatch` protocol! -/
theorem concrete_via_universal_delayed_exit_liveness :
    ∃ cFinal tr,
      ExitReach initChain cFinal tr ∧
      readU64Acct cFinal kTicket 0 = StatusIdle ∧
      ExactSplPayout kVaultAta kUserAta 150 initChain cFinal := by
  have hReqStage : LivenessStage ExitStep (· = initChain) (· = c1Expected)
      (fun c0 c1 => c1.accts kVaultAta = c0.accts kVaultAta ∧ c1.accts kUserAta = c0.accts kUserAta) :=
    dslStep (fun _ => reqMetas) (fun _ => [kUser]) (fun _ => reqIx) fun c hEq => by
      subst hEq
      obtain ⟨s1, hR1, hC1, _⟩ := step1_req_ok
      refine ⟨fun _ _ => ⟨trivial, fun h => h⟩, s1, hR1, hC1, ?_, ?_⟩
      · rw [hC1]
        simp only [c1Expected, initChain, mkExitChain,
          show (kVaultAta == kVault) = false by decide,
          show (kVaultAta == kTicket) = false by decide, Bool.false_eq_true, ↓reduceIte]
      · rw [hC1]
        simp only [c1Expected, initChain, mkExitChain,
          show (kUserAta == kVault) = false by decide,
          show (kUserAta == kTicket) = false by decide, Bool.false_eq_true, ↓reduceIte]
  have hCrankStage : LivenessStage ExitStep (· = c2Expected) (· = c3Expected)
      (fun c2 c3 => c3.accts kVaultAta = c2.accts kVaultAta ∧ c3.accts kUserAta = c2.accts kUserAta) :=
    dslStep (fun _ => crankMetas) (fun _ => [kKeeper]) (fun _ => crankIx) fun c hEq => by
      subst hEq
      obtain ⟨s3, hR3, hC3, _⟩ := step3_crank_ok
      refine ⟨fun _ _ => ⟨trivial, fun h => h⟩, s3, hR3, hC3, ?_, ?_⟩
      · rw [hC3]
        simp only [c3Expected, c2Expected, mkExitChain,
          show (kVaultAta == kVault) = false by decide,
          show (kVaultAta == kTicket) = false by decide, Bool.false_eq_true, ↓reduceIte]
      · rw [hC3]
        simp only [c3Expected, c2Expected, mkExitChain,
          show (kUserAta == kVault) = false by decide,
          show (kUserAta == kTicket) = false by decide, Bool.false_eq_true, ↓reduceIte]
  have hWithdrawStage : LivenessStage ExitStep (· = c3Expected)
      (fun c => readU64Acct c kTicket 0 = StatusIdle) (ExactSplPayout kVaultAta kUserAta 150) :=
    dslCpiStep (fun _ => withdrawMetas) (fun _ => [kAuth]) (fun _ => withdrawIx)
      (fun s => s.cpiTrace.length = 1) fun c hEq => by
      subst hEq
      obtain ⟨s4, hR4, hTr4, _, _, hT0, _, _, _, hPay⟩ := step4_withdraw_ok
      exact ⟨fun _ _ => ⟨trivial, fun h => h⟩, s4, hR4, hTr4, hT0, hPay⟩
  exact universal_delayed_exit_liveness (delay := 10)
    (fun c hEq => by
      subst hEq
      decide)
    hReqStage
    (fun c hEq => by
      subst hEq
      rfl)
    hCrankStage hWithdrawStage initChain rfl

/-- Pre-CPI early-withdraw rejection witness (Item `#18` + `#17` integration):
    attempting `withdrawClaim` on `c1Expected` at `slot = 55 < unlockSlot = 60` (before maturity &
    keeper crank) rejects with `ErrNotReady` AND emits ZERO CPIs (`post.cpiTrace = []`). -/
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
  | ok _ _ =>
    rw [hR] at hCheck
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
    ``requestExitEntry,
    ``keeperCrankEntry,
    ``withdrawClaimEntry,
    ``delayedExitDispatch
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
