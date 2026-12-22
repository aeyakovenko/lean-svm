import LeanSVM.Verify.DslCpiMintBurnTest
import LeanSVM.Verify.DslCpiBurnCommit

/-!
# LeanSVM.Verify.DslCpiBurnSignedTest

Test handler for the three-seed PDA-signed SPL `Burn` (`SplBurnSignedCall`), mimicking Reward Op 3:
1. zero amounts leave the CPI trace empty, and the frame and foreign-owner protection theorems apply,
2. `burnRewardSignedEntry_success` and `burnRewardSignedEntry_zero_iff` on the `dsl_entry` entrypoint,
3. a strict compiler certification gate with zero heap, and the hygiene audit.

The concrete nonzero execution witness is in `DslCpiBurnWitnessTest`. It runs `SplBurnSignedCall.run` on a
hand-made state. It does not show a successful nonzero run of `burnRewardSignedEntry` on a serialized
transaction, and no theorem here shows one. The witness differs from this example in four ways: its tag is
`0x5641554C` and not `0x52574442`, its cursor uses one account for the configuration and the user slot, its
memory holds an account count of zero, so that the runtime does not look up caller privileges in account
slots, and its amount is passed directly and not read from instruction data.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslCpiMintBurnTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslCpiEffect LeanSVM.Verify.DslCpiMintBurn LeanSVM.Verify.DslGenericEntry
open LeanSVM.Verify.DslEvent

/-! ### 1. Handler -/

/-- PDA-signed SPL `Burn` descriptor matching `Reward` Op 3 burning from a PDA-owned escrow
    (`sTok`) with the authority seeds `[tag, key(sCfg), bump]`. -/
abbrev rewardBurnSignedCall : SplBurnSignedCall Slot6 (UInt64 × UInt64 × UInt64) where
  tokProg  := sProg
  account  := sTok
  mint     := sMint
  auth     := sAuth
  tag      := 0x52574442
  seedAcct := sCfg
  bump     := fun _ => 254
  amount   := fun a => a.2.2

/-- Handler that updates local accounting and executes the PDA-signed SPL `Burn` when `amt ≠ 0`. -/
def burnRewardSignedHandler :
    VerifiedCpiEffectHandler Slot6 8 (UInt64 × UInt64 × UInt64) UInt64 where
  first := sCfg
  second := sUser
  specs := localSpecs
  distinct := [(sCfg, sUser)]
  read := mintBurnRead
  compute := fun a _ => Scalar.pure a.2.2
  fields₁ := fun a _ amt => Writes.put 0 (a.1 - amt) Writes.nil
  fields₂ := fun a _ amt => Writes.put 0 (a.2.1 - amt) Writes.nil
  effect := rewardBurnSignedCall.toCpiEffectWhenNonZero mintBurnRead

def burnRewardSignedEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry burnRewardSignedHandler noClock Err.invalidAccountData input

theorem burnRewardSignedEntry_eq :
    burnRewardSignedEntry = burnRewardSignedHandler.entry noClock Err.invalidAccountData :=
  funext fun _ => verifiedBody_eq _ _

theorem burnRewardSignedHandler_bounded : burnRewardSignedHandler.toCpiUpdate2.Bounded :=
  local_bounded burnRewardSignedHandler rfl rfl

theorem burnRewardSignedHandler_safe : burnRewardSignedHandler.toCpiUpdate2.Safe :=
  burnRewardSignedHandler.safe
    (spec₁ := { writable := true, owner := .program, minSize := 16 })
    (spec₂ := { writable := true, owner := .program, minSize := 16 })
    (Or.inl List.mem_cons_self)
    List.mem_cons_self rfl rfl
    (List.mem_cons_of_mem _ List.mem_cons_self) rfl rfl
    (fun _ _ _ _ _ _ _ _ _ => ⟨fun _ hf => by
        simp only [burnRewardSignedHandler, Writes.put, Writes.nil, List.mem_cons,
          List.not_mem_nil, or_false] at hf
        subst hf
        dsimp only
        decide,
      fun _ hf => by
        simp only [burnRewardSignedHandler, Writes.put, Writes.nil, List.mem_cons,
          List.not_mem_nil, or_false] at hf
        subst hf
        dsimp only
        decide⟩)

/-! ### 2. Skip-when-zero, frame and protection -/

/-- When `amt = 0`, `burnRewardSignedHandler.run` skips the PDA-signed SPL `Burn` CPI completely:
    an empty CPI trace is still empty after the run. -/
theorem burnRewardSigned_zero_skips_cpi {x : Query.Inputs Slot6} {cur : Query.Cursor Slot6}
    {s post : SvmState} (packet : cur.ix.len.toNat = x.ix.size)
    (reads : 8 ≤ x.ix.size → Query.Decodes 8 x cur s)
    (hEmpty : s.cpiTrace = []) (hZero : byteArrayReadU64 x.ix 0 = 0)
    (hOk : burnRewardSignedHandler.run noClock cur s = .ok () post) :
    post.cpiTrace = [] := by
  obtain ⟨_, _, _, hRest⟩ :=
    backward_whenCalleeSpec_skip burnRewardSignedHandler rfl burnRewardSignedHandler_bounded
      packet reads rfl hOk
  cases hR : burnRewardSignedHandler.read.eval x with
  | error _ => simp [hR] at hRest
  | ok a =>
    rw [hR] at hRest
    dsimp only at hRest
    have hAmt : a.2.2 = 0 := by
      have hEval : burnRewardSignedHandler.read.eval x =
          .ok (byteArrayReadU64 (x.acct sCfg).data 0,
               byteArrayReadU64 (x.acct sUser).data 0,
               byteArrayReadU64 x.ix 0) := rfl
      rw [hEval] at hR
      cases hR
      exact hZero
    have hComp : (burnRewardSignedHandler.compute a 0).eval = .ok a.2.2 := rfl
    rw [hComp] at hRest
    dsimp only at hRest
    have hSkip : (rewardBurnSignedCall.amount a != 0) = false := by
      simp [hAmt]
    exact ((hRest.2.1 hSkip).2).trans hEmpty

/-- Every account outside `{cfg, user, tok, mint}` is unchanged. `live` says that the account, if it
    exists, starts with nonzero lamports: the commit removes a writable account that has none. -/
theorem burnRewardSigned_nonFootprint_unchanged {c : Chain} {s : Scope} {pda : Pubkey → Pubkey → Prop}
    {ok : Bool} {result : Pubkey → Option ChainAcct} {k : Pubkey}
    (x : Query.Inputs Slot6) (slot : UInt64)
    (step : (burnRewardSignedHandler.model x slot c.acctOrEmpty).Outcome pda s c ok result)
    (hOut : ∀ i ∈ burnRewardSignedHandler.footprint, k ≠ x.key i)
    (live : ∀ r, c.accts k = some r → r.lamports ≠ 0) : result k = c.accts k :=
  burnRewardSignedHandler.nonFootprint_unchanged x slot step hOut
    (fun a b _ _ _ => rewardBurnSignedCall.footprintSafe_whenNonZero mintBurnRead x a slot b _) live

/-- 1-line foreign-owner protection for `burnRewardSignedHandler`. -/
theorem burnRewardSigned_protects {c : Chain} {s : Scope} {pda : Pubkey → Pubkey → Prop}
    {ok : Bool} {result : Pubkey → Option ChainAcct} {owner : Pubkey}
    (x : Query.Inputs Slot6) (slot : UInt64)
    (step : (burnRewardSignedHandler.model x slot c.acctOrEmpty).Outcome pda s c ok result)
    (otherLocal : s.program ≠ owner) (otherTok : x.key sProg ≠ owner)
    (live : ∀ k, metaIsWritable s.metas k = true → ∀ r, c.accts k = some r → r.lamports ≠ 0) :
    Contract.Protects owner c result :=
  burnRewardSignedHandler.protects_effect x slot step otherLocal
    ⟨otherTok, fun a b _ _ _ =>
      rewardBurnSignedCall.foreign_whenNonZero mintBurnRead _ x a slot b otherTok⟩ live

/-- PDA-signed `Burn` grants child authority strictly via `pda` even when `parent.signers = []`
    (no outer transaction signer required for the PDA authority `sAuth`). -/
theorem burnRewardSigned_pda_grants_without_tx_signer (x : Query.Inputs Slot6)
    (parent : Scope) (pda : Pubkey → Pubkey → Prop)
    (hWrTok : metaIsWritable parent.metas (x.key sTok) = true)
    (hWrMint : metaIsWritable parent.metas (x.key sMint) = true)
    (hPda : pda parent.program (x.key sAuth)) :
    parent.grants (rewardBurnSignedCall.childScope x) pda :=
  rewardBurnSignedCall.childScope_grants_of_pda x parent pda hWrTok hWrMint hPda

/-! ### 3. Entrypoint -/

section Entry
variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-- The burn authority derived by the handler's own seeds. -/
def burnAuthority (x : Query.Inputs Slot6) : Pubkey → Pubkey → Prop :=
  rewardBurnSignedCall.pdaPred x (0, 0, 0)

private theorem entry_route (bs : TxSlotBundle c ms sg ix pid ms.length) (hLen : 6 ≤ ms.length)
    (hNd : ∀ j : Slot6, bs.nonDup (prefixIndex 6 hLen j) = true) {st : SvmState}
    (hMem : st.mem = bs.sPre.mem) : burnRewardSignedEntry ACC_MEM_LO st =
      burnRewardSignedHandler.run noClock (Query.slotCursor bs (prefixIndex 6 hLen)) st := by
  rw [burnRewardSignedEntry_eq]
  unfold VerifiedCpiEffectHandler.entry VerifiedCpiHandler2.entry
  have hP := parsePrefixStrict_valid_mem 6 Err.invalidAccountData bs hLen hNd hMem
  simp only [Bind.bind, SolanaM.bind, hP]
  rfl

private theorem entry_slots (hLen : 6 ≤ ms.length) : rewardBurnSignedCall.Slots (prefixIndex 6 hLen)
    [prefixIndex 6 hLen burnRewardSignedHandler.first, prefixIndex 6 hLen burnRewardSignedHandler.second] := by
  constructor
  all_goals simp [rewardBurnSignedCall, burnRewardSignedHandler, prefixIndex]

/-- **What an auditor relies on.** If the entrypoint succeeded, the model was enabled and the committed
    accounts are exactly the model's. For a nonzero amount this means that the burn had the balance, the
    supply and the owner's signature or seeds. A zero amount burns nothing, and requires no child privileges
    and no token account checks. If the entrypoint failed, no account changed. The hypotheses describe the
    starting state only: serialized accounts, runtime configuration, stack room, and no delegation to the
    authority. -/
theorem burnRewardSignedEntry_success (bs : TxSlotBundle c ms sg ix pid ms.length) (hLen : 6 ≤ ms.length)
    (hNd : ∀ j : Slot6, bs.nonDup (prefixIndex 6 hLen j) = true) {st : SvmState}
    (hMem : st.mem = bs.sPre.mem) (room : MathSpecs.StackRoom st 369)
    (handler : st.cpiHandler = defaultCpiHandler) (caller : st.callerProgramId = pubkeyToBytes pid)
    (priv : st.callerSlotPrivileges = bs.sPre.callerSlotPrivileges)
    (noDelegate : rewardBurnSignedCall.NoDelegate (Query.inputs c ms sg ix pid (prefixIndex 6 hLen))) :
    let x := Query.inputs c ms sg ix pid (prefixIndex 6 hLen)
    let s : Scope := ⟨pid, ms, sg⟩
    let r := burnRewardSignedEntry ACC_MEM_LO st
    let M := burnRewardSignedHandler.model x 0 c.acctOrEmpty
    (Contract.succeeded r = true →
      M.Enabled (burnAuthority x) s c.acctOrEmpty ∧ (commitStep c s r).accts = M.commit s c) ∧
    (Contract.succeeded r = false → (commitStep c s r).accts = c.accts) := by
  intro x s r M
  cases run : r with
  | ok u t =>
    refine ⟨fun _ => ?_, fun h => absurd h (by simp [Contract.succeeded])⟩
    exact SplBurnSignedCall.success_commits burnRewardSignedHandler rfl burnRewardSignedHandler_safe
      burnRewardSignedHandler_bounded hNd (entry_slots hLen) hMem 0 (noClock_exec st)
      (entry_route bs hLen hNd hMem) room handler caller priv noDelegate (fun _ _ _ h => h) run
  | err e t => exact ⟨fun h => absurd h (by simp [Contract.succeeded]), fun _ => rfl⟩

/-- `burnRewardSignedEntry_success` on the serialized transaction itself. Its handler, caller, stack and
    privileges hold by construction, so only the account layout and the missing delegation remain. -/
theorem burnRewardSignedEntry_success_serialized (bs : TxSlotBundle c ms sg ix pid ms.length)
    (hLen : 6 ≤ ms.length) (hNd : ∀ j : Slot6, bs.nonDup (prefixIndex 6 hLen j) = true)
    (noDelegate : rewardBurnSignedCall.NoDelegate (Query.inputs c ms sg ix pid (prefixIndex 6 hLen))) :
    let x := Query.inputs c ms sg ix pid (prefixIndex 6 hLen)
    let s : Scope := ⟨pid, ms, sg⟩
    let r := burnRewardSignedEntry ACC_MEM_LO (serializeTx c ms sg ix pid)
    let M := burnRewardSignedHandler.model x 0 c.acctOrEmpty
    (Contract.succeeded r = true →
      M.Enabled (burnAuthority x) s c.acctOrEmpty ∧ (commitStep c s r).accts = M.commit s c) ∧
    (Contract.succeeded r = false → (commitStep c s r).accts = c.accts) :=
  burnRewardSignedEntry_success bs hLen hNd rfl
    ⟨(by decide : 369 ≤ STACK_MEM_HI.toNat), Nat.le_refl _⟩ rfl rfl rfl noDelegate

/-- With a zero amount the entrypoint succeeds exactly when the model is enabled
    under the handler's own seeds (`burnAuthority x`). -/
theorem burnRewardSignedEntry_zero_iff (bs : TxSlotBundle c ms sg ix pid ms.length) (hLen : 6 ≤ ms.length)
    (hNd : ∀ j : Slot6, bs.nonDup (prefixIndex 6 hLen j) = true) {st : SvmState}
    (hMem : st.mem = bs.sPre.mem) (room : MathSpecs.StackRoom st 369)
    (handler : st.cpiHandler = defaultCpiHandler) (caller : st.callerProgramId = pubkeyToBytes pid)
    (priv : st.callerSlotPrivileges = bs.sPre.callerSlotPrivileges)
    (noDelegate : rewardBurnSignedCall.NoDelegate (Query.inputs c ms sg ix pid (prefixIndex 6 hLen)))
    (zero : byteArrayReadU64 ix 0 = 0) :
    let x := Query.inputs c ms sg ix pid (prefixIndex 6 hLen)
    Contract.succeeded (burnRewardSignedEntry ACC_MEM_LO st) = true ↔
      (burnRewardSignedHandler.model x 0 c.acctOrEmpty).Enabled (burnAuthority x) ⟨pid, ms, sg⟩
        c.acctOrEmpty := by
  intro x
  refine (outcome_of_validates (SplBurnSignedCall.validates burnRewardSignedHandler rfl
    burnRewardSignedHandler_safe burnRewardSignedHandler_bounded hNd (entry_slots hLen) hMem 0
    (noClock_exec st) (entry_route bs hLen hNd hMem) room handler caller priv noDelegate
    (fun _ _ _ h => h) ?_)).1
  intro v res fs₁ fs₂
  dsimp only
  intro ev nonzero
  obtain ⟨_, read, _, _, _⟩ := (burnRewardSignedHandler.toCpiUpdate2.eval_ok x 0 v res fs₁ fs₂).mp ev
  obtain ⟨_, _, read⟩ := (guardedRead_eval_ok_iff _ _ _ _ x v).mp read
  have value : mintBurnRead.eval x = .ok (byteArrayReadU64 (x.acct sCfg).data 0,
    byteArrayReadU64 (x.acct sUser).data 0, byteArrayReadU64 x.ix 0) := rfl
  cases value.symm.trans read
  exact absurd zero nonzero

end Entry

/-! ### 4. Strict compiler certification gate and hygiene audit -/

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let env ← Lean.getEnv
  match LeanSVM.Compiler.compileEntrypointCertifiedStrict env ``burnRewardSignedEntry with
  | .ok res =>
    if !res.lowerValid then
      throwError "compileEntrypointCertifiedStrict lowerValid=false for burnRewardSignedEntry"
    if res.heapBytes != 0 then
      throwError "compileEntrypointCertifiedStrict allocated {res.heapBytes}B heap for burnRewardSignedEntry"
    Lean.logInfo m!"[CERTIFIED STRICT] burnRewardSignedEntry: insns={res.insnCount} \
      stack={res.stackBytes}B heap={res.heapBytes}B"
  | .error err =>
    throwError "compileEntrypointCertifiedStrict failed for burnRewardSignedEntry: {err}"

end LeanSVM.Verify.DslCpiMintBurnTest

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslCpiMintBurnTest."
