import LeanSVM.Verify.DslCpiTraceErr
import LeanSVM.Compiler.Driver
import LeanSVM.Compiler.CertifyDriver
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.DslCpiTraceErrTest
End-to-end tests for Item `#18` (`LeanSVM.Verify.DslCpiTraceErr`):
1. Strict-certified 0-heap compiled `VerifiedCpiEffectHandler` (`vaultWithdraw`) with SPL CPI.
2. Universal 1-3 line proofs that early-slot and insufficient-balance rejections preserve `cpiTrace`
   (and yield `post.cpiTrace = []` on `serializeTxWithCpi` states), plus total error-side preservation.
3. Concrete non-vacuous contrasting witnesses on the same `dsl_entry` entrypoint:
   - Pre-CPI cooldown rejection (`slot = 50 < 100`): `.err (Err.custom 101) post` with `post.cpiTrace = []`.
   - Mature success (`slot = 100 ≥ 100`): `.ok () post` with `post.cpiTrace.length = 1` and SPL debit/credit.
4. `compileEntrypointCertifiedStrict` 0-heap gate + `Hygiene.auditNamespace` axiom audit.
-/
set_option autoImplicit false
namespace LeanSVM.Verify.DslCpiTraceErrTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslArith LeanSVM.Verify.DslEvent LeanSVM.Verify.DslCpiEffect
open LeanSVM.Verify.DslGenericEntry LeanSVM.Verify.DslCpiTraceErr
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward TxCommitFrame

/-! ### 1. Delayed-Withdrawal `VerifiedCpiEffectHandler` (SPL `TransferChecked`) -/

abbrev ErrCooldown : UInt64 := Err.custom 101
abbrev ErrZeroAmt  : UInt64 := Err.custom 102

/-- 7-account withdrawal handler:
    `0: vault(W, prog) [0: disc, 8: totalBal]`,
    `1: ticket(W, prog) [0: disc, 8: bal, 16: unlockSlot]`,
    `2: vaultAta(W)`, `3: mint(R)`, `4: userAta(W)`, `5: tokProg(R)`, `6: auth(S)`. -/
def vaultWithdraw :
    VerifiedCpiEffectHandler (Fin 7) 8 (UInt64 × UInt64 × UInt64 × UInt64) (UInt64 × UInt64) where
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
    let vaultBal ← Query.word 0 8
    let userBal ← Query.word 1 8
    let unlockSlot ← Query.word 1 16
    let amt ← Query.arg 0
    return (vaultBal, userBal, unlockSlot, amt)
  compute r slot := do
    let (vaultBal, userBal, unlockSlot, amt) := r
    Query.Scalar.require (amt > 0) ErrZeroAmt
    Query.Scalar.require (slot >= unlockSlot) ErrCooldown
    let userBal' ← checkedSub userBal amt Err.insufficientFunds
    let vaultBal' ← checkedSub vaultBal amt Err.insufficientFunds
    return (vaultBal', userBal')
  fields₁ _ _ res := Writes.put 8 res.1 Writes.nil
  fields₂ _ _ res := Writes.put 8 res.2 Writes.nil
  effect := .splTransfer {
    src := 2
    mint := 3
    dst := 4
    tokProg := 5
    auth := .signer 6
    amount := fun r _ => r.2.2.2
    decimals := fun _ => 6
  }

def vaultWithdrawEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry vaultWithdraw getClockSlot Err.invalidAccountData input

theorem vaultWithdrawEntry_eq :
    vaultWithdrawEntry = vaultWithdraw.entry getClockSlot Err.invalidAccountData :=
  funext fun _ => verifiedBody_eq _ _

theorem vaultWithdraw_bounded : vaultWithdraw.toCpiUpdate2.Bounded := by
  apply vaultWithdraw.bounded
  · intro p hp
    simp only [vaultWithdraw, List.mem_cons, List.not_mem_nil, or_false] at hp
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
      ⟨trivial, fun _ _ => trivial⟩⟩⟩⟩

/-! ### 2. Universal 1-3 Line Error-Side `cpiTrace` Theorems -/

section Universal
variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  (b : TxSlotBundle c ms sg ix pid ms.length) {st post : SvmState}
  (hMem : st.mem = b.sPre.mem) (hLen : 7 ≤ ms.length)
  (hNd : ∀ j : Fin 7, b.nonDup (prefixIndex 7 hLen j) = true)
include b hMem hLen hNd

/-- Total error-side `cpiTrace` preservation on the compiled entrypoint `vaultWithdrawEntry`:
    ANY rejection (prefix, account check, cooldown, balance, or CPI failure) leaves `cpiTrace` untouched! -/
theorem vaultWithdrawEntry_any_err_cpiTrace {e : UInt64}
    (hErr : vaultWithdrawEntry ACC_MEM_LO st = .err e post) : post.cpiTrace = st.cpiTrace := by
  rw [vaultWithdrawEntry_eq] at hErr
  exact verifiedCpiEffectHandler_entry_err_cpiTrace b hMem Err.invalidAccountData hLen hNd
    vaultWithdraw vaultWithdraw_bounded PreservesCpiTraceBoth.getClockSlot trivial hErr

/-- Any pre-CPI `vaultWithdraw.eval` rejection produces the exact error code and `post.cpiTrace = []`
    from any empty-trace initial state (e.g. `serializeTxWithCpi`). -/
theorem vaultWithdrawEntry_eval_err_empty {slot e : UInt64} {w : SvmState}
    (hEmpty : st.cpiTrace = []) (hClk : getClockSlot st = .ok slot w)
    (hEvalErr : vaultWithdraw.eval (Query.inputs c ms sg ix pid (prefixIndex 7 hLen)) slot = .error e) :
    ∃ p, vaultWithdrawEntry ACC_MEM_LO st = .err e p ∧ p.cpiTrace = [] := by
  rw [vaultWithdrawEntry_eq]
  exact verifiedCpiEffectHandler_eval_err_cpiTrace_empty b hMem Err.invalidAccountData hLen hNd
    vaultWithdraw vaultWithdraw_bounded hEmpty hClk (PreservesCpiTraceBoth.getClockSlot.1 _ _ _ hClk) hEvalErr

end Universal

/-- Raw `SolanaM` guard rejection before an arbitrary CPI tail using `rejects_before_cpi`. -/
theorem raw_guard_rejects_before_cpi {cond : Bool} {code : UInt64} {cpiTail : Unit → SolanaM Unit}
    {s : SvmState} (hFalse : cond = false) (hEmpty : s.cpiTrace = []) :
    ∃ p, (SolanaM.require cond code >>= cpiTail) s = .err code p ∧ p.cpiTrace = [] :=
  ⟨s, (PreservesCpiTraceErr.require_err_cpiTrace hFalse).1, hEmpty⟩

/-! ### 3. Concrete Non-Vacuous Contrasting Witnesses (Pre-CPI Reject vs Post-CPI Success) -/

private def kPid      : Pubkey := ⟨10, 11, 12, 13⟩
private def kVault    : Pubkey := ⟨1, 0, 0, 1⟩
private def kTicket   : Pubkey := ⟨2, 0, 0, 1⟩
private def kVaultAta : Pubkey := ⟨3, 0, 0, 1⟩
private def kMint     : Pubkey := ⟨4, 0, 0, 1⟩
private def kUserAta  : Pubkey := ⟨5, 0, 0, 1⟩
private def kAuth     : Pubkey := ⟨6, 0, 0, 1⟩

private def mkProgData (w0 w1 w2 : UInt64) : ByteArray :=
  let b0 := (u64ToLeBytes w0).toArray
  let b1 := (u64ToLeBytes w1).toArray
  let b2 := (u64ToLeBytes w2).toArray
  ⟨b0 ++ b1 ++ b2⟩

private def mkSplData (mint owner : Pubkey) (amt : UInt64) : ByteArray :=
  let mB := (pubkeyToBytes mint).toArray
  let oB := (pubkeyToBytes owner).toArray
  let aB := (u64ToLeBytes amt).toArray
  ⟨Array.ofFn fun i : Fin 165 =>
    if i.val < 32 then mB.getD i.val 0
    else if i.val < 64 then oB.getD (i.val - 32) 0
    else if i.val < 72 then aB.getD (i.val - 64) 0
    else if i.val == 108 then 1 else 0⟩

private def demoChain : Chain where
  accts := fun k =>
    if k == kVault then some ⟨kVault, kPid, 1000, mkProgData 1 500 0, false⟩
    else if k == kTicket then some ⟨kTicket, kPid, 1000, mkProgData 2 200 100, false⟩
    else if k == kVaultAta then some ⟨kVaultAta, splTokenProgId, 1000, mkSplData kMint kAuth 500, false⟩
    else if k == kMint then some ⟨kMint, splTokenProgId, 1000, ⟨Array.replicate 82 0⟩, false⟩
    else if k == kUserAta then some ⟨kUserAta, splTokenProgId, 1000, mkSplData kMint kAuth 50, false⟩
    else if k == splTokenProgId then some ⟨splTokenProgId, systemProgId, 1, ByteArray.empty, true⟩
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
                · cases h

private def demoMetas : List TxAccMeta := [
  ⟨kVault, true⟩, ⟨kTicket, true⟩, ⟨kVaultAta, true⟩, ⟨kMint, false⟩,
  ⟨kUserAta, true⟩, ⟨splTokenProgId, false⟩, ⟨kAuth, false⟩
]

private def demoSigners : List Pubkey := [kAuth]
private def demoIx : ByteArray := ⟨(u64ToLeBytes 120).toArray⟩

/-- Real SPL Token `TransferChecked` mock callee: debits `infos[0]` (`src`) by `amt` and credits
    `infos[2]` (`dst`) by `amt` at offset 64 when `data[0] == 12`. -/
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

private def demoState (curSlot : UInt64) : SvmState :=
  { serializeTxWithCpi demoChain demoMetas demoSigners demoIx kPid splTransferCpiHandler with
    stackSp := STACK_MEM_HI
    slot := curSlot }

/-- Witness 1 (Pre-CPI cooldown rejection): at `slot = 50 < unlockSlot = 100`, `vaultWithdrawEntry`
    rejects with `ErrCooldown` AND emits ZERO CPIs (`post.cpiTrace = []`). -/
theorem concrete_early_withdraw_rejects_empty_cpiTrace :
    match vaultWithdrawEntry ACC_MEM_LO (demoState 50) with
    | .err code post => code = ErrCooldown ∧ post.cpiTrace = []
    | .ok _ _ => False := by
  have hCheck : (match vaultWithdrawEntry ACC_MEM_LO (demoState 50) with
    | .err code post => (code == ErrCooldown) && post.cpiTrace.isEmpty
    | .ok _ _ => false) = true := by decide +kernel
  cases hRun : vaultWithdrawEntry ACC_MEM_LO (demoState 50) with
  | ok _ _ =>
    rw [hRun] at hCheck
    exact Bool.noConfusion hCheck
  | err code post =>
    rw [hRun] at hCheck
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hCheck
    exact hCheck

/-- Witness 2 (Mature CPI success): at `slot = 100 ≥ unlockSlot = 100`, the SAME `vaultWithdrawEntry`
    succeeds, emits EXACTLY ONE CPI (`post.cpiTrace.length = 1`), updates `vault` (`500 -> 380`) and
    `ticket` (`200 -> 80`), and transfers 120 SPL tokens (`vaultAta: 500 -> 380`, `userAta: 50 -> 170`). -/
theorem concrete_mature_withdraw_emits_one_cpi :
    match vaultWithdrawEntry ACC_MEM_LO (demoState 100) with
    | .ok () post =>
      let specs := txAccSpecs demoChain demoMetas demoSigners
      let pVault := AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)
      let pTicket := AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)
      let pVaultAta := AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)
      let pUserAta := AccountView.dataPtr (accPtr ACC_MEM_LO specs 4)
      post.cpiTrace.length = 1 ∧
      post.readU64 (pVault + 8) = 380 ∧ post.readU64 (pTicket + 8) = 80 ∧
      post.readU64 (pVaultAta + 64) = 380 ∧ post.readU64 (pUserAta + 64) = 170
    | .err _ _ => False := by
  have hCheck : (match vaultWithdrawEntry ACC_MEM_LO (demoState 100) with
    | .ok () post =>
      let specs := txAccSpecs demoChain demoMetas demoSigners
      let pVault := AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)
      let pTicket := AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)
      let pVaultAta := AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)
      let pUserAta := AccountView.dataPtr (accPtr ACC_MEM_LO specs 4)
      (post.cpiTrace.length == 1) &&
      (post.readU64 (pVault + 8) == 380) && (post.readU64 (pTicket + 8) == 80) &&
      (post.readU64 (pVaultAta + 64) == 380) && (post.readU64 (pUserAta + 64) == 170)
    | .err _ _ => false) = true := by decide +kernel
  cases hRun : vaultWithdrawEntry ACC_MEM_LO (demoState 100) with
  | err _ _ =>
    rw [hRun] at hCheck
    exact Bool.noConfusion hCheck
  | ok u post =>
    cases u
    rw [hRun] at hCheck
    simp only [Bool.and_eq_true, beq_iff_eq] at hCheck
    exact ⟨hCheck.1.1.1.1, hCheck.1.1.1.2, hCheck.1.1.2, hCheck.1.2, hCheck.2⟩

/-! ### 4. Live Strict-Certified 0-Heap Compilation Gate & Axiom Audit -/

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let env ← Lean.getEnv
  match LeanSVM.Compiler.compileEntrypointCertifiedStrict env ``vaultWithdrawEntry with
  | .ok res =>
    if !res.lowerValid then
      throwError "compileEntrypointCertifiedStrict lowerValid=false for vaultWithdrawEntry"
    if res.heapBytes != 0 then
      throwError "compileEntrypointCertifiedStrict allocated {res.heapBytes} heap bytes"
    Lean.logInfo
      m!"[CERTIFIED STRICT] vaultWithdrawEntry: insns={res.insnCount} stack={res.stackBytes}B heap={res.heapBytes}B"
  | .error err =>
    throwError "compileEntrypointCertifiedStrict failed: {err}"

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslCpiTraceErr."
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslCpiTraceErrTest."

end LeanSVM.Verify.DslCpiTraceErrTest
