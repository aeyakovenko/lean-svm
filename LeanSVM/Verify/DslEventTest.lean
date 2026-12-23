import LeanSVM.Verify.DslEvent
import LeanSVM.Verify.Hygiene
import LeanSVM.Compiler.Lower
import LeanSVM.Compiler.CertifyDriver

/-!
Tests & hygiene audit for `LeanSVM.Verify.DslEvent` (Feature #9 + `unroll_handler`):
- Silent `VerifiedHandlerEv` (`DeclEvent.silent`, 0-CU `Pure.pure ()` tail, `post.logs = w.logs`).
- Logged `VerifiedHandlerEv` (`DeclEvent.of ...`, exact `post.logs = w.logs ++ [logEntry e]`).
- Kernel-`rfl` `unroll_handler` + `verifiedBody` + `slot2`..`slot5` refinement proofs AND live
  `LeanSVM.Compiler.lowerEntrypoint` regression test on both unrolled wrappers behind `parseStrict2`.
- `WrittenEv` log-pinning theorem proving spurious logs are rejected on silent handlers.
- `Hygiene.auditNamespace` over both `LeanSVM.Verify.DslEvent.` and `LeanSVM.Verify.DslEventTest.`.
-/
namespace LeanSVM.Verify.DslEventTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslArith LeanSVM.Verify.DslEvent

def DEMO_MAGIC : UInt64 := 0x4556454E54303031
def ERR_ZERO_AMT : UInt64 := 0x2001
def ERR_LOW_BAL : UInt64 := 0x2002

def vaultSpec : AccountSpec (Fin 2) where
  writable := true
  owner    := .program
  minSize  := 16
  magic    := some (0, DEMO_MAGIC)

def authSpec : AccountSpec (Fin 2) where
  signer := true

/-! ### 1. Silent Handler (`DeclEvent.silent`) + Logged Handler (`DeclEvent.of`) -/

/-- Silent deposit handler: emits no `log64` syscall (`DeclEvent.silent`). -/
def silentDeposit : VerifiedHandlerEv (Fin 2) 8 (UInt64 × UInt64) UInt64 where
  target   := 0
  specs    := [(0, vaultSpec), (1, authSpec)]
  distinct := [(0, 1)]
  read     := do
    let bal ← Query.word 0 8
    let amt ← Query.arg 0
    return (bal, amt)
  compute  := fun v _slot => do
    requirePos v.2 ERR_ZERO_AMT
    checkedAdd v.1 v.2
  fields   := fun _ _ newBal => Writes.put 8 newBal Writes.nil
  event    := fun _ _ _ => DeclEvent.silent

/-- Logged withdraw handler: deducts `amt` + 30 bps ceiling fee and emits `DeclEvent.of 7 ...`. -/
def loggedWithdraw : VerifiedHandlerEv (Fin 2) 8 (UInt64 × UInt64) (UInt64 × UInt64) where
  target   := 0
  specs    := [(0, vaultSpec), (1, authSpec)]
  distinct := [(0, 1)]
  read     := do
    let bal ← Query.word 0 8
    let amt ← Query.arg 0
    return (bal, amt)
  compute  := fun v _slot => do
    requirePos v.2 ERR_ZERO_AMT
    let fee ← bpsCeil v.2 30
    let total ← checkedAdd v.2 fee
    let newBal ← checkedSub v.1 total ERR_LOW_BAL
    return (fee, newBal)
  fields   := fun _ _ r => Writes.put 8 r.2 Writes.nil
  event    := fun v slot r => DeclEvent.of 7 v.2 r.1 r.2 slot

/-! ### 2. Kernel-`rfl` `unroll_handler` + `slot2`..`slot5` Tests -/

@[inline] def silentDepositUnrolled (a0 a1 : AccountView) (ix : ByteSlice) (pid : Ptr) : SolanaM Unit :=
  unroll_handler [silentDeposit, vaultSpec, authSpec]
    (silentDeposit.run noClock (Query.Cursor.fixed (slot2 a0 a1) ix pid))

@[inline] def loggedWithdrawUnrolled (a0 a1 : AccountView) (ix : ByteSlice) (pid : Ptr) : SolanaM Unit :=
  unroll_handler [loggedWithdraw, vaultSpec, authSpec]
    (loggedWithdraw.run noClock (Query.Cursor.fixed (slot2 a0 a1) ix pid))

theorem silentDeposit_unrolled_eq (a0 a1 : AccountView) (ix : ByteSlice) (pid : Ptr) :
    silentDepositUnrolled a0 a1 ix pid = silentDeposit.run noClock (Query.Cursor.fixed (slot2 a0 a1) ix pid) := rfl

theorem loggedWithdraw_unrolled_eq (a0 a1 : AccountView) (ix : ByteSlice) (pid : Ptr) :
    loggedWithdrawUnrolled a0 a1 ix pid = loggedWithdraw.run noClock (Query.Cursor.fixed (slot2 a0 a1) ix pid) := rfl

@[inline] def parseStrict2Entry (body : AccountView → AccountView → ByteSlice → Ptr → SolanaM Unit)
    (input : Ptr) : SolanaM Unit := do
  let num ← Input.numAccounts input
  SolanaM.require (num >= 2) Err.notEnoughAccountKeys
  let a0 := Input.firstAccount input
  AccountView.requireNonDup a0 Err.invalidAccountData
  let a1 ← AccountView.nextCursor a0
  AccountView.requireNonDup a1 Err.invalidAccountData
  let cur ← AccountView.nextCursor a1
  let after ← Input.skipAccounts cur (num - 2)
  let ixLen ← rawLoadU64 after
  let ixPtr := after + 8
  body a0 a1 { ptr := ixPtr, len := ixLen } (ixPtr + ixLen)

def silentDepositEntry (input : Ptr) : SolanaM Unit :=
  parseStrict2Entry silentDepositUnrolled input

def loggedWithdrawEntry (input : Ptr) : SolanaM Unit :=
  parseStrict2Entry loggedWithdrawUnrolled input

def EXPECTED_ADMIN : Pubkey := ⟨0x1111, 0x2222, 0x3333, 0x4444⟩

/-- Handler comparing a `Pubkey` via `==` (`instBEqPubkey`): `unroll_handler` lowers `(pk == EXPECTED_ADMIN)`
    directly to 4 inline `UInt64` compares (`pubkeyEq4`), compiling with 0 helper calls and 0 heap bytes. -/
def pubkeyBeqHandler : VerifiedHandlerEv (Fin 2) 8 (Pubkey × UInt64) UInt64 where
  target := 0
  specs := [(0, { writable := true, owner := .program, minSize := 48, magic := some (0, DEMO_MAGIC) }),
            (1, authSpec)]
  distinct := [(0, 1)]
  read := do
    let w0 ← Query.word 0 8
    let w1 ← Query.word 0 16
    let w2 ← Query.word 0 24
    let w3 ← Query.word 0 32
    let amt ← Query.arg 0
    return (⟨w0, w1, w2, w3⟩, amt)
  compute := fun v _slot => do
    Scalar.require (v.1 == EXPECTED_ADMIN) ERR_LOW_BAL
    requirePos v.2 ERR_ZERO_AMT
    pure v.2
  fields := fun _ _ amt => Writes.put 40 amt Writes.nil

def pubkeyBeqUnrolled (a0 a1 : AccountView) (ix : ByteSlice) (pid : Ptr) : SolanaM Unit :=
  unroll_handler [pubkeyBeqHandler, authSpec, EXPECTED_ADMIN]
    (pubkeyBeqHandler.run noClock (Query.Cursor.fixed (slot2 a0 a1) ix pid))

theorem pubkeyBeqUnrolled_eq (a0 a1 : AccountView) (ix : ByteSlice) (pid : Ptr) :
    pubkeyBeqUnrolled a0 a1 ix pid = pubkeyBeqHandler.run noClock (Query.Cursor.fixed (slot2 a0 a1) ix pid) :=
  verifiedBody_eq _ _

def pubkeyBeqEntry (input : Ptr) : SolanaM Unit :=
  parseStrict2Entry pubkeyBeqUnrolled input

-- Live compiler + strict certification gate: all unrolled wrappers lower cleanly and `pubkeyBeqEntry`
-- (using `Pubkey` `==` lowered to 4 × `UInt64` compares) passes `compileEntrypointCertifiedStrict`!
#eval show Lean.Elab.Command.CommandElabM Unit from do
  let env ← Lean.getEnv
  for nm in [``silentDepositEntry, ``loggedWithdrawEntry, ``pubkeyBeqEntry] do
    match LeanSVM.Compiler.lowerEntrypoint env nm with
    | .ok _ => pure ()
    | .error err => throwError "lowerEntrypoint failed for {nm}: {err}"
  match LeanSVM.Compiler.compileEntrypointCertifiedStrict env ``pubkeyBeqEntry with
  | .ok cert =>
    if !cert.lowerValid || cert.heapBytes != 0 then
      throwError "strict cert failed for pubkeyBeqEntry: lowerValid={cert.lowerValid} heap={cert.heapBytes}"
  | .error err => throwError "compileEntrypointCertifiedStrict failed for pubkeyBeqEntry: {err}"

theorem slots_proj_smoke (a0 a1 a2 a3 a4 : AccountView) :
    slot2 a0 a1 1 = a1 ∧ slot3 a0 a1 a2 2 = a2 ∧
    slot4 a0 a1 a2 a3 3 = a3 ∧ slot5 a0 a1 a2 a3 a4 4 = a4 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ### 3. `bounded`, `safe`, and `backward_ok` Pinning Memory + Logs -/

theorem silentDeposit_bounded : silentDeposit.toUpdateEv.Bounded :=
  silentDeposit.bounded
    (fun p hp => by
      simp only [silentDeposit, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · decide
      · decide)
    (fun x _ hSat _ => by
      have hVault : vaultSpec.Sat x 0 := hSat (0, vaultSpec) (by simp [silentDeposit])
      exact ⟨hVault.fits (by decide) (by decide), fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩)

theorem silentDeposit_safe : silentDeposit.toUpdateEv.Safe :=
  silentDeposit.safe (specT := vaultSpec) (by simp [silentDeposit]) rfl rfl
    (fun _ _ _ _ _ _ _ _ _ f hf => by
      simp only [silentDeposit, Writes.put, Writes.nil, List.mem_cons, List.not_mem_nil, or_false] at hf
      rw [hf]
      dsimp only
      decide)

theorem loggedWithdraw_bounded : loggedWithdraw.toUpdateEv.Bounded :=
  loggedWithdraw.bounded
    (fun p hp => by
      simp only [loggedWithdraw, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · decide
      · decide)
    (fun x _ hSat _ => by
      have hVault : vaultSpec.Sat x 0 := hSat (0, vaultSpec) (by simp [loggedWithdraw])
      exact ⟨hVault.fits (by decide) (by decide), fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩)

/-- Silent handler preserves `logs` identically alongside exact checked addition. -/
theorem silentDeposit_backward_silent {x : Query.Inputs (Fin 2)} {cur : Query.Cursor (Fin 2)}
    {s post : SvmState} (packet : cur.ix.len.toNat = x.ix.size)
    (reads : 8 ≤ x.ix.size → Query.Decodes 8 x cur s)
    (hOk : silentDeposit.run noClock cur s = .ok () post) :
    post.logs = s.logs ∧
    0 < (byteArrayReadU64 x.ix 0).toNat ∧
    (byteArrayReadU64 (x.acct 0).data 8).toNat + (byteArrayReadU64 x.ix 0).toNat < 2 ^ 64 := by
  have hPost := silentDeposit.backward_ok silentDeposit_bounded packet reads rfl hOk
  obtain ⟨_, _, _, hBody⟩ := hPost
  have hRead : silentDeposit.read.eval x =
      .ok (byteArrayReadU64 (x.acct 0).data 8, byteArrayReadU64 x.ix 0) := rfl
  rw [hRead] at hBody
  dsimp only at hBody
  cases hc : (silentDeposit.compute (byteArrayReadU64 (x.acct 0).data 8, byteArrayReadU64 x.ix 0) 0).eval with
  | error _ =>
    rw [hc] at hBody
    exact False.elim hBody
  | ok newBal =>
    rw [hc] at hBody
    dsimp only at hBody
    simp only [silentDeposit, Scalar.eval_ok_bind] at hc
    obtain ⟨_, hPos, hAdd⟩ := hc
    have ⟨_, hAmtPos⟩ := (requirePos_eval_ok_iff ..).mp hPos
    have ⟨hNoOv, _, _⟩ := checkedAdd_exact hAdd
    exact ⟨hBody.2, hAmtPos, hNoOv⟩

/-- Logged handler appends the exact declared `DeclEvent.of 7 ...` entry to `logs`. -/
theorem loggedWithdraw_backward_logs {x : Query.Inputs (Fin 2)} {cur : Query.Cursor (Fin 2)}
    {s w post : SvmState} {clock : SolanaM UInt64} {slot : UInt64}
    (packet : cur.ix.len.toNat = x.ix.size)
    (reads : 8 ≤ x.ix.size → Query.Decodes 8 x cur s)
    (time : clock s = .ok slot w)
    (hOk : loggedWithdraw.run clock cur s = .ok () post) :
    let bal := byteArrayReadU64 (x.acct 0).data 8
    let amt := byteArrayReadU64 x.ix 0
    ∃ fee newBal : UInt64,
      0 < amt.toNat ∧
      amt.toNat * 30 ≤ fee.toNat * 10000 ∧
      newBal.toNat + amt.toNat + fee.toNat = bal.toNat ∧
      post.logs = w.logs ++ [DeclEvent.logEntry ⟨7, amt, fee, newBal, slot⟩] := by
  have hPost := loggedWithdraw.backward_ok loggedWithdraw_bounded packet reads time hOk
  obtain ⟨_, _, _, hBody⟩ := hPost
  have hRead : loggedWithdraw.read.eval x =
      .ok (byteArrayReadU64 (x.acct 0).data 8, byteArrayReadU64 x.ix 0) := rfl
  rw [hRead] at hBody
  dsimp only at hBody
  cases hc : (loggedWithdraw.compute (byteArrayReadU64 (x.acct 0).data 8, byteArrayReadU64 x.ix 0) slot).eval with
  | error _ =>
    rw [hc] at hBody
    exact False.elim hBody
  | ok res =>
    rw [hc] at hBody
    dsimp only at hBody
    simp only [loggedWithdraw, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at hc
    obtain ⟨_, hPos, fee, hFee, total, hTot, newBal, hSub, hPair⟩ := hc
    subst hPair
    have ⟨_, hAmtPos⟩ := (requirePos_eval_ok_iff ..).mp hPos
    have ⟨_, _, hCeilLo, _⟩ := bpsCeil_exact hFee
    have ⟨_, _, hTotNat⟩ := checkedAdd_exact hTot
    have ⟨hSubLe, _, hSubNat⟩ := checkedSub_exact hSub
    refine ⟨fee, newBal, hAmtPos, hCeilLo, by omega, ?_⟩
    exact hBody.2

/-! ### 4. Concrete `DeclEvent` Runtime Witnesses -/

theorem silent_emit_preserves_logs (s : SvmState) :
    DeclEvent.silent.emit s = .ok () s := rfl

theorem logged_emit_appends_log (s : SvmState) :
    (DeclEvent.of 7 100 1 899 42).emit s =
      .ok () { s with logs := s.logs ++ ["7 100 1 899 42"] } := rfl

/-- `WrittenEv` strictly pins `t.logs = w.logs` for silent handlers (spurious logs rejected). -/
theorem silentDeposit_writtenEv_logs {x : Query.Inputs (Fin 2)} {slot : UInt64}
    {p : Ptr} {w t : SvmState} (hW : silentDeposit.toUpdateEv.WrittenEv x slot p w t) :
    t.logs = w.logs := by
  unfold UpdateEv.WrittenEv at hW
  cases hev : silentDeposit.toUpdateEv.eval x slot with
  | error _ =>
    rw [hev] at hW
    exact False.elim hW
  | ok pair =>
    rcases pair with ⟨fs, ev⟩
    rw [hev] at hW
    obtain ⟨_, _, _, _, _, _, hEv⟩ := (silentDeposit.toUpdateEv.eval_ok_iff x slot fs ev).mp hev
    subst hEv
    exact hW.2

theorem silentDeposit_writtenEv_rejects_extra_log {x : Query.Inputs (Fin 2)} {slot : UInt64}
    {p : Ptr} {w t : SvmState} (extra : String) :
    ¬ silentDeposit.toUpdateEv.WrittenEv x slot p w { t with logs := w.logs ++ [extra] } := by
  intro hW
  have hEq := silentDeposit_writtenEv_logs hW
  have hLen := congrArg List.length hEq
  simp at hLen

#guard DeclEvent.applyLogs DeclEvent.silent ["prev"] == ["prev"]
#guard DeclEvent.applyLogs (DeclEvent.of 7 100 1 899 42) ["prev"] == ["prev", "7 100 1 899 42"]

/-! ### 5. Automated Hygiene & Axiom Audit -/

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslEvent."
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslEventTest."

end LeanSVM.Verify.DslEventTest
