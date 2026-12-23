import LeanSVM.Verify.DslUnrollAttr
import LeanSVM.Verify.DslCpiBurnBackward

/-!
# LeanSVM.Verify.DslCpiBurnSigned

PDA-signed SPL Token `Burn` (`SplBurnSignedCall`): `CPI.tokenBurnSigned` with the three seeds
`[tag, key(seedAcct), bump]`, wrapped in `CalleePostSpec` and `CpiEffect`, optionally skipped when the
amount is zero. `fwd_ok` executes the call forward, and `backward_effect` states exactly what a
successful call did to the caller's accounts.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslCpiMintBurn

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslCpiEffect LeanSVM.Verify.DslCpiTraceErr

/-! ### 6. Declarative PDA-Signed SPL `Burn` Helper (`SplBurnSignedCall`) -/

/-- PDA-signed SPL Token `Burn` CPI descriptor (opcode 8, seeds `[tag, key(seedAcct), bump]`), matching
    `CPI.tokenBurnSigned`. The amount is a function of the handler's query result alone, so that one
    definition decides both whether the CPI runs and which privileges the model asks for.
    Modeled for the owner path: an account that delegated to `auth` is outside the contract. -/
structure SplBurnSignedCall (ι α : Type) where
  tokProg  : ι
  account  : ι
  mint     : ι
  auth     : ι
  tag      : UInt32
  seedAcct : ι
  bump     : α → UInt8
  amount   : α → UInt64

namespace SplBurnSignedCall
variable {ι α β : Type} (call : SplBurnSignedCall ι α)

/-- The PDA-signed CPI alone: it calls `prog` without a check. Only `run` and `toCalleePostSpec` should
    use it. -/
@[dsl_unroll] abbrev send (prog : AccountView) (a : α) (cur : Query.Cursor ι) : SolanaM Unit :=
  CPI.tokenBurnSigned prog (cur.slot call.account) (cur.slot call.mint)
    (cur.slot call.auth) (call.amount a) call.tag (AccountView.keyPtr (cur.slot call.seedAcct)) (call.bump a)

/-- Execute the SPL `Burn` CPI. The program in slot `tokProg` must be SPL Token. It is checked first, so no
    other program is called or receives the signature. -/
@[inline, dsl_unroll] def run (a : α) (cur : Query.Cursor ι) : SolanaM Unit := do
  requirePubkeyEq (cur.slot call.tokProg) splTokenProgId Err.incorrectProgramId
  call.send (cur.slot call.tokProg) a cur

/-- A successful run called the SPL Token program. -/
theorem run_ok_iff {a : α} {cur : Query.Cursor ι} {s t : SvmState} : call.run a cur s = .ok () t ↔
    accKey s (cur.slot call.tokProg) = splTokenProgId ∧ call.send (cur.slot call.tokProg) a cur s = .ok () t :=
  checked_ok_iff

/-- Any other program: the run fails in the state it started in, so nothing was called or signed. -/
theorem run_other_program {a : α} {cur : Query.Cursor ι} {s : SvmState}
    (other : accKey s (cur.slot call.tokProg) ≠ splTokenProgId) :
    call.run a cur s = .err Err.incorrectProgramId s :=
  checked_other other

/-- With SPL Token in the slot, the check passes and changes nothing. -/
theorem run_token {a : α} {cur : Query.Cursor ι} {s : SvmState}
    (key : accKey s (cur.slot call.tokProg) = splTokenProgId) :
    call.run a cur s = call.send (cur.slot call.tokProg) a cur s :=
  checked_token key

/-- Convert `SplBurnSignedCall` to a `SignedBurnRequest` for `SignedBurnRequest.stage`. -/
def toSignedBurnRequest (a : α) (cur : Query.Cursor ι) : SignedBurnRequest where
  token   := cur.slot call.tokProg
  account := cur.slot call.account
  mint    := cur.slot call.mint
  auth    := cur.slot call.auth
  amount  := call.amount a
  tag     := call.tag
  seed    := AccountView.keyPtr (cur.slot call.seedAcct)
  bump    := call.bump a

/-- Child CPI scope for PDA-signed `Burn`: `[account(W), mint(W), auth(S)]`. -/
def childScope (x : Query.Inputs ι) : Scope :=
  ⟨x.key call.tokProg,
    [⟨x.key call.account, true⟩, ⟨x.key call.mint, true⟩, ⟨x.key call.auth, false⟩],
    [x.key call.auth]⟩

/-- The addresses that the three seeds derive for the calling program. -/
def pdaPred (x : Query.Inputs ι) (a : α) : Pubkey → Pubkey → Prop := fun pid k =>
  pdaDerive (pda3SeedsBytes call.tag (x.key call.seedAcct) (call.bump a)) (pubkeyToBytes pid) =
    pubkeyToBytes k ∧ ConcreteIsOffCurvePda k

/-- Functional `Contract` for owner-only PDA-signed `Burn`. -/
def contract (db : AccountDb) (x : Query.Inputs ι) (a : α) : Contract :=
  splBurnContract db (x.key call.account) (x.key call.mint) (x.key call.auth) (call.amount a)

/-- `CalleePostSpec` for `SplBurnSignedCall` pinned to classic SPL Token (`splTokenProgId`).
    `invoke` calls the account that `CpiEffect.calleeCall` has just checked against `programId`. It spells
    out `call.send`, because `dsl_entry` does not unfold that name. -/
@[inline, dsl_unroll] def toCalleePostSpec : CalleePostSpec ι α β where
  programId := splTokenProgId
  invoke := fun prog a _ _ cur =>
    CPI.tokenBurnSigned prog (cur.slot call.account) (cur.slot call.mint)
      (cur.slot call.auth) (call.amount a) call.tag (AccountView.keyPtr (cur.slot call.seedAcct)) (call.bump a)
  childScope := call.childScope
  body := fun db x a _ _ => call.contract db x a
  Post := fun _ a _ _ mid post => ∃ prog cur, call.send prog a cur mid = .ok () post

/-- Whether the call burns anything on inputs `x`: evaluates the handler's own query and tests the
    same `amount` that decides at run time. -/
def active {n : Nat} (read : Query ι n α) (x : Query.Inputs ι) : Bool :=
  match read.eval x with
  | .ok a => call.amount a != 0
  | .error _ => false

/-- The run-time condition and the model's condition agree on every accepted input. -/
theorem active_eq {n : Nat} {read : Query ι n α} {x : Query.Inputs ι} {a : α} (ok : read.eval x = .ok a) :
    call.active read x = (call.amount a != 0) := by
  simp only [active, ok]

/-- `CalleePostSpec` that skips the CPI when `amount a = 0`. `read` must be the handler's own query. -/
@[inline] def nonZeroSpec {n : Nat} (read : Query ι n α) : CalleePostSpec ι α β :=
  whenCalleeSpec (fun a _ => call.amount a != 0) (call.active read) call.toCalleePostSpec

/-- `CpiEffect` that skips the CPI, and asks for no child privileges, when `amount a = 0`.
    `read` must be the handler's own query. -/
@[inline, dsl_unroll] def toCpiEffectWhenNonZero {n : Nat} (read : Query ι n α) : CpiEffect ι α β :=
  .calleeCall call.tokProg [call.account, call.mint] (call.nonZeroSpec read)

theorem childScope_grants_iff (x : Query.Inputs ι) (parent : Scope) (pda : Pubkey → Pubkey → Prop) :
    parent.grants (call.childScope x) pda ↔
      metaIsWritable parent.metas (x.key call.account) = true ∧
      metaIsWritable parent.metas (x.key call.mint) = true ∧
      (x.key call.auth ∈ parent.signers ∨ pda parent.program (x.key call.auth)) := by
  unfold Scope.grants childScope
  constructor
  · rintro ⟨hWr, hSg⟩
    refine ⟨hWr (x.key call.account) (by simp [metaIsWritable]),
      hWr (x.key call.mint) (by simp [metaIsWritable]),
      hSg (x.key call.auth) List.mem_cons_self⟩
  · rintro ⟨hA, hM, hAuth⟩
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · simp only [metaIsWritable, List.any_cons, List.any_nil, Bool.or_false,
        Bool.and_true, Bool.and_false, Bool.or_eq_true, beq_iff_eq] at hk
      rcases hk with rfl | rfl
      · exact hA
      · exact hM
    · simp only [List.mem_singleton] at hk
      exact hk ▸ hAuth

/-- PDA-signed `Burn` grants child authority strictly from `pda parent.program (x.key call.auth)`
    without requiring `auth` to be an outer transaction signer. -/
theorem childScope_grants_of_pda (x : Query.Inputs ι) (parent : Scope) (pda : Pubkey → Pubkey → Prop)
    (hWrA : metaIsWritable parent.metas (x.key call.account) = true)
    (hWrM : metaIsWritable parent.metas (x.key call.mint) = true)
    (hPda : pda parent.program (x.key call.auth)) :
    parent.grants (call.childScope x) pda :=
  (call.childScope_grants_iff x parent pda).mpr ⟨hWrA, hWrM, Or.inr hPda⟩

theorem contract_enabled_iff (pda : Pubkey → Pubkey → Prop) (db : AccountDb) (x : Query.Inputs ι)
    (a : α) :
    (call.contract db x a).Enabled pda (call.childScope x) db ↔
      x.key call.account ≠ x.key call.mint ∧
      call.amount a ≤ (db (x.key call.account)).splAmount ∧
      call.amount a ≤ splSupply (db (x.key call.mint)) ∧
      splOwnerOnlyAuthOk (db (x.key call.account)) (x.key call.auth) = true ∧
      (db (x.key call.account)).owner = x.key call.tokProg ∧
      72 ≤ (db (x.key call.account)).data.size ∧
      (db (x.key call.mint)).owner = x.key call.tokProg ∧
      44 ≤ (db (x.key call.mint)).data.size := by
  rw [contract, splBurnContract_enabled]
  simp [childScope, metaIsWritable]

theorem contract_amounts (db : AccountDb) (x : Query.Inputs ι) (a : α)
    (ne : x.key call.account ≠ x.key call.mint)
    (fitA : 72 ≤ (db (x.key call.account)).data.size)
    (fitM : 44 ≤ (db (x.key call.mint)).data.size) :
    ((call.contract db x a).apply db (x.key call.account)).splAmount =
      (db (x.key call.account)).splAmount - call.amount a ∧
    splSupply ((call.contract db x a).apply db (x.key call.mint)) =
      splSupply (db (x.key call.mint)) - call.amount a :=
  splBurnContract_amounts ne fitA fitM

theorem footprintSafe (x : Query.Inputs ι) (a : α) (slot : UInt64) (b : β) (midDb : AccountDb) :
    CpiEffect.CalleeFootprintSafe [call.account, call.mint] (call.toCalleePostSpec (β := β)) x a slot b midDb := by
  intro k hOut
  have hNeA : k ≠ x.key call.account := hOut call.account List.mem_cons_self
  have hNeM : k ≠ x.key call.mint := hOut call.mint (List.mem_cons_of_mem _ List.mem_cons_self)
  exact splBurnContract_apply_other hNeA hNeM

theorem footprintSafe_whenNonZero {n : Nat} (read : Query ι n α) (x : Query.Inputs ι)
    (a : α) (slot : UInt64) (b : β) (midDb : AccountDb) :
    CpiEffect.CalleeFootprintSafe [call.account, call.mint] (call.nonZeroSpec read) x a slot b midDb :=
  whenCalleeSpec_footprintSafe _ _ (call.footprintSafe x a slot b midDb)

theorem foreign (db : AccountDb) (x : Query.Inputs ι) (a : α) (slot : UInt64) (b : β)
    {owner pid : Pubkey} (hNe : pid ≠ owner) :
    ((call.toCalleePostSpec (β := β)).body db x a slot b).Foreign owner pid :=
  splBurnContract_foreign (x.key call.account) (x.key call.mint) (x.key call.auth)
    (call.amount a) hNe

theorem foreign_whenNonZero {n : Nat} (read : Query ι n α) (db : AccountDb)
    (x : Query.Inputs ι) (a : α) (slot : UInt64) (b : β) {owner pid : Pubkey} (hNe : pid ≠ owner) :
    ((call.nonZeroSpec read).body db x a slot b).Foreign owner pid :=
  whenCalleeSpec_foreign _ _ hNe (fun _ => call.foreign db x a slot b hNe)

theorem skip_zero_cpiTrace {n : Nat} (read : Query ι n α) {progAcc : AccountView} {a : α}
    {slot : UInt64} {b : β} {cur : Query.Cursor ι} {mid post : SvmState}
    (hZero : call.amount a = 0)
    (hOk : (call.nonZeroSpec read).invoke progAcc a slot b cur mid = .ok () post) :
    post = mid ∧ post.cpiTrace = mid.cpiTrace :=
  whenCalleeSpec_skip_post _ _ _ (by simp [hZero]) hOk

/-- Bridge from `SplBurnSignedCall.send` to `SignedBurnRequest.stage`: the staged state, its
    `CpiInvokeSpec`, the 9-byte instruction, and
    `call.send (cur.slot call.tokProg) a cur s = SignedMint.invoke L.call u`. -/
theorem stage_of_send (a : α) (cur : Query.Cursor ι) (s : SvmState) (room : MathSpecs.StackRoom s 369)
    (mem : ∀ v ∈ SignedBurnRequest.views (call.toSignedBurnRequest a cur),
      LeanSVM.Verify.WireAuto.CpiBufAuto.inAccMem v 88) :
    let q := call.toSignedBurnRequest a cur
    let base := s.stackSp - 96
    let L := SignedBurnRequest.layout q base
    let u := SignedBurnRequest.staged q s base
    CpiInvokeAuto.CpiInvokeSpec (SignedBurnRequest.prepared q s base) u L.call q.token
        ⟨base - 272 + 256, 9⟩ L.entries L.views ∧
      CpiInvokeAuto.CpiScratchFrame (base - 272) (SignedBurnRequest.prepared q s base).stackSp
        (SignedBurnRequest.prepared q s base) u ∧
      CpiStaging.CfgKept (SignedBurnRequest.prepared q s base) u ∧
      memReadBytes u.mem (L.call.inv u).dataPtr 9 = [8] ++ u64ToLeBytes (call.amount a) ∧
      call.send (cur.slot call.tokProg) a cur s = SignedMint.invoke L.call u :=
  SignedBurnRequest.stage (call.toSignedBurnRequest a cur) s room mem

/-- Forward execution: with SPL Token in the slot, from `StackRoom`, `inAccMem`, and `BurnReady` on the
    staged state, `call.run` succeeds with exact balance and supply deltas. -/
theorem fwd_ok (a : α) (cur : Query.Cursor ι) (s : SvmState) {src mint auth : CpiAccountInfo}
    (room : MathSpecs.StackRoom s 369)
    (mem : ∀ v ∈ SignedBurnRequest.views (call.toSignedBurnRequest a cur),
      LeanSVM.Verify.WireAuto.CpiBufAuto.inAccMem v 88)
    (program : accKey s (cur.slot call.tokProg) = splTokenProgId)
    (hReady :
      let q := call.toSignedBurnRequest a cur
      let base := s.stackSp - 96
      let L := SignedBurnRequest.layout q base
      let u := SignedBurnRequest.staged q s base
      BurnReady u L.call src mint auth (call.amount a)) :
    let q := call.toSignedBurnRequest a cur
    let base := s.stackSp - 96
    let L := SignedBurnRequest.layout q base
    let u := SignedBurnRequest.staged q s base
    ∃ t, call.run a cur s = .ok () t ∧
      CpiInvokeAuto.CpiInvokeSpec (SignedBurnRequest.prepared q s base) u L.call q.token
        ⟨base - 272 + 256, 9⟩ L.entries L.views ∧
      CpiInvokeAuto.CpiScratchFrame (base - 272) (SignedBurnRequest.prepared q s base).stackSp
        (SignedBurnRequest.prepared q s base) u ∧
      CpiStaging.CfgKept (SignedBurnRequest.prepared q s base) u ∧
      CpiInvokeAuto.SignedCpiCallSpec L.call u t ∧
      t.readU64 (src.dataPtr + 64) = u.readU64 (src.dataPtr + 64) - call.amount a ∧
      t.readU64 (mint.dataPtr + 36) = u.readU64 (mint.dataPtr + 36) - call.amount a := by
  obtain ⟨hWire, hFrame, hKept, hBytes, hRunEq⟩ := call.stage_of_send a cur s room mem
  obtain ⟨t, hInv, hSigned, hBal, hSup⟩ := hReady.burned hWire.dataLen hBytes
  exact ⟨t, (call.run_token program).trans (hRunEq.trans hInv), hWire, hFrame, hKept, hSigned, hBal, hSup⟩

/-- Backward soundness: a successful `call.run` burned exactly `call.amount a`. The hypotheses fix the
    account layout and the handler. That the SPL Token program was called follows from the run
    (`run_ok_iff`), and none of the hypotheses says that the CPI succeeded. -/
theorem backward_effect (a : α) (cur : Query.Cursor ι) {s t : SvmState}
    (geom : (call.toSignedBurnRequest a cur).BurnGeom s) (handler : s.cpiHandler = defaultCpiHandler)
    (noDelegate : s.readU64 (cur.slot call.account + ABI.accDataLenOffset) = 165 →
      ¬ (s.readU32 ((cur.slot call.account).dataPtr + 72) = 1 ∧
        readPubkey s ((cur.slot call.account).dataPtr + 76) = accKey s (cur.slot call.auth)))
    (ok : call.run a cur s = .ok () t) : (call.toSignedBurnRequest a cur).BurnEffect s t :=
  (call.toSignedBurnRequest a cur).burned_of_run geom handler (call.run_ok_iff.mp ok).1 noDelegate
    (call.run_ok_iff.mp ok).2

end SplBurnSignedCall

end LeanSVM.Verify.DslCpiMintBurn

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslCpiMintBurn."
