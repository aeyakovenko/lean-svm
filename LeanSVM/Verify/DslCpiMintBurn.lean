import LeanSVM.Verify.DslUnrollAttr
import LeanSVM.Verify.DslCpiEffect
import LeanSVM.Verify.DslCpiTraceErr
import LeanSVM.Verify.SignedMint
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.DslCpiMintBurn

Declarative conditional skip-CPI combinators and SPL Token `MintTo` / `Burn` helpers built
additively on `LeanSVM.Verify.DslCpiEffect` (`CalleePostSpec`, `CpiEffect`, `VerifiedCpiEffectHandler`):
1. **Conditional skip-CPI (`CalleePostSpec.when`, `CpiEffect.when`, `skipIfZero`):**
   - Skips the CPI when `cond a b = false` (e.g. `amount == 0`) with `post = mid`, zero CPI trace
     (`post.cpiTrace = mid.cpiTrace`), full frame preservation (`body = .require true`), and
     seamless `CalleeFootprintSafe` / `Foreign` transport.
2. **SPL Token `MintTo` (`splMintToContract`, `SplMintToCall`):**
   - PDA-signed `CPI.tokenMintToSigned` wrapped in `CalleePostSpec` and `CpiEffect` (both
     unconditional `toCpiEffect` and skip-when-zero `toCpiEffectWhenNonZero`), with `Contract`
     supply/balance readbacks, footprint framing, foreign protection, and `SignedMint.stage` bridge.
3. **SPL Token `Burn` (`splBurnContract`, `SplBurnCall`):**
   - Authority-signed `CPI.tokenBurn` wrapped in `CalleePostSpec` and `CpiEffect` (both
     unconditional `toCpiEffect` and skip-when-zero `toCpiEffectWhenNonZero`), with `Contract`
     balance/supply readbacks, footprint framing, and foreign protection.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslCpiMintBurn

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslCpiEffect LeanSVM.Verify.DslCpiTraceErr

/-! ### 1. Conditional Skip-CPI Combinators (`skipIfZero`, `CalleePostSpec.when`, `CpiEffect.when`) -/

section ConditionalSkip
variable {ι α β : Type}

/-- Wrap any `VerifiedCpiHandler2.after` continuation so that `amt a b == 0` skips the CPI
    with `Pure.pure ()` (zero stack allocation, zero CPI trace). -/
@[inline] def skipIfZero (amt : α → β → UInt64)
    (after : α → UInt64 → β → Query.Cursor ι → SolanaM Unit) :
    α → UInt64 → β → Query.Cursor ι → SolanaM Unit :=
  fun a slot b cur => if amt a b == 0 then Pure.pure () else after a slot b cur

theorem skipIfZero_zero_eq {amt : α → β → UInt64}
    {after : α → UInt64 → β → Query.Cursor ι → SolanaM Unit}
    {a : α} {slot : UInt64} {b : β} {cur : Query.Cursor ι} {mid : SvmState}
    (hZero : amt a b = 0) :
    skipIfZero amt after a slot b cur mid = .ok () mid := by
  simp [skipIfZero, hZero, Pure.pure, SolanaM.pure]

theorem skipIfZero_zero_cpiTrace {amt : α → β → UInt64}
    {after : α → UInt64 → β → Query.Cursor ι → SolanaM Unit}
    {a : α} {slot : UInt64} {b : β} {cur : Query.Cursor ι} {mid post : SvmState}
    (hZero : amt a b = 0) (hOk : skipIfZero amt after a slot b cur mid = .ok () post) :
    post = mid ∧ post.cpiTrace = mid.cpiTrace := by
  rw [skipIfZero_zero_eq hZero] at hOk
  cases hOk
  exact ⟨rfl, rfl⟩

/-- Trivial empty child scope carrying zero writable metas and zero signers. -/
def emptyChildScope (progId : Pubkey) : Scope :=
  ⟨progId, [], []⟩

theorem scope_grants_empty (parent : Scope) (progId : Pubkey) (pda : Pubkey → Pubkey → Prop) :
    parent.grants (emptyChildScope progId) pda :=
  ⟨fun _ h => by simp [emptyChildScope, metaIsWritable] at h, fun _ h => by cases h⟩

/-- Gate a `CalleePostSpec` on `cond a b` with input-level scope predicate `scopeActive`:
    - When `cond a b = false`, the CPI is skipped (`Pure.pure ()`), the contract model is
      `.require true` (no-op), and the postcondition is `post = mid`.
    - When `scopeActive x = false`, `childScope x` is `emptyChildScope spec.programId`, so
      `Scope.grants` holds unconditionally even when unused child privileges are absent. -/
@[inline] def whenCalleeSpec (cond : α → β → Bool) (scopeActive : Query.Inputs ι → Bool)
    (spec : CalleePostSpec ι α β) : CalleePostSpec ι α β where
  programId := spec.programId
  invoke := fun progAcc a slot b cur =>
    if cond a b then spec.invoke progAcc a slot b cur else Pure.pure ()
  childScope := fun x =>
    if scopeActive x then spec.childScope x else emptyChildScope spec.programId
  body := fun db x a slot b =>
    if cond a b then spec.body db x a slot b else .require true
  Post := fun x a slot b mid post =>
    if cond a b then spec.Post x a slot b mid post else post = mid

theorem whenCalleeSpec_skip_childScope_grants (cond : α → β → Bool)
    (scopeActive : Query.Inputs ι → Bool) (spec : CalleePostSpec ι α β)
    (parent : Scope) (pda : Pubkey → Pubkey → Prop) {x : Query.Inputs ι} {progKey : Pubkey}
    (hSkip : scopeActive x = false) :
    parent.grants { (whenCalleeSpec cond scopeActive spec).childScope x with program := progKey } pda := by
  simp only [whenCalleeSpec, hSkip, Bool.false_eq_true, ↓reduceIte, emptyChildScope]
  exact scope_grants_empty parent progKey pda

theorem whenCalleeSpec_skip_invoke (cond : α → β → Bool) (scopeActive : Query.Inputs ι → Bool)
    (spec : CalleePostSpec ι α β) {progAcc : AccountView} {a : α} {slot : UInt64} {b : β}
    {cur : Query.Cursor ι} {mid : SvmState} (hSkip : cond a b = false) :
    (whenCalleeSpec cond scopeActive spec).invoke progAcc a slot b cur mid = .ok () mid := by
  simp [whenCalleeSpec, hSkip, Pure.pure, SolanaM.pure]

theorem whenCalleeSpec_skip_post (cond : α → β → Bool) (scopeActive : Query.Inputs ι → Bool)
    (spec : CalleePostSpec ι α β) {progAcc : AccountView} {a : α} {slot : UInt64} {b : β}
    {cur : Query.Cursor ι} {mid post : SvmState} (hSkip : cond a b = false)
    (hOk : (whenCalleeSpec cond scopeActive spec).invoke progAcc a slot b cur mid = .ok () post) :
    post = mid ∧ post.cpiTrace = mid.cpiTrace := by
  rw [whenCalleeSpec_skip_invoke cond scopeActive spec hSkip] at hOk
  cases hOk
  exact ⟨rfl, rfl⟩

theorem whenCalleeSpec_skip_cpiTrace_empty (cond : α → β → Bool)
    (scopeActive : Query.Inputs ι → Bool) (spec : CalleePostSpec ι α β)
    {progAcc : AccountView} {a : α} {slot : UInt64} {b : β} {cur : Query.Cursor ι}
    {mid post : SvmState} (hSkip : cond a b = false) (hEmpty : mid.cpiTrace = [])
    (hOk : (whenCalleeSpec cond scopeActive spec).invoke progAcc a slot b cur mid = .ok () post) :
    post.cpiTrace = [] :=
  ((whenCalleeSpec_skip_post cond scopeActive spec hSkip hOk).2).trans hEmpty

theorem whenCalleeSpec_skip_apply (cond : α → β → Bool) (scopeActive : Query.Inputs ι → Bool)
    (spec : CalleePostSpec ι α β) (db : AccountDb) (x : Query.Inputs ι) {a : α} (slot : UInt64)
    {b : β} (k : Pubkey) (hSkip : cond a b = false) :
    ((whenCalleeSpec cond scopeActive spec).body db x a slot b).apply db k = db k := by
  simp [whenCalleeSpec, hSkip, Contract.apply]

theorem whenCalleeSpec_skip_enabled (cond : α → β → Bool) (scopeActive : Query.Inputs ι → Bool)
    (spec : CalleePostSpec ι α β) (pda : Pubkey → Pubkey → Prop) (s : Scope) (db : AccountDb)
    (x : Query.Inputs ι) {a : α} (slot : UInt64) {b : β} (hSkip : cond a b = false) :
    ((whenCalleeSpec cond scopeActive spec).body db x a slot b).Enabled pda s db := by
  simp [whenCalleeSpec, hSkip, Contract.Enabled]

theorem whenCalleeSpec_footprintSafe (cond : α → β → Bool) (scopeActive : Query.Inputs ι → Bool)
    {ws : List ι} {spec : CalleePostSpec ι α β} {x : Query.Inputs ι} {a : α} {slot : UInt64}
    {b : β} {midDb : AccountDb} (hSafe : CpiEffect.CalleeFootprintSafe ws spec x a slot b midDb) :
    CpiEffect.CalleeFootprintSafe ws (whenCalleeSpec cond scopeActive spec) x a slot b midDb := by
  intro k hOut
  cases hC : cond a b with
  | false => exact whenCalleeSpec_skip_apply cond scopeActive spec midDb x slot k hC
  | true =>
    simpa [whenCalleeSpec, hC] using hSafe k hOut

theorem whenCalleeSpec_foreign (cond : α → β → Bool) (scopeActive : Query.Inputs ι → Bool)
    {spec : CalleePostSpec ι α β} {db : AccountDb} {x : Query.Inputs ι} {a : α} {slot : UInt64}
    {b : β} {owner pid : Pubkey} (hNe : pid ≠ owner)
    (hBody : cond a b = true → (spec.body db x a slot b).Foreign owner pid) :
    ((whenCalleeSpec cond scopeActive spec).body db x a slot b).Foreign owner pid := by
  cases hC : cond a b with
  | false => simpa [whenCalleeSpec, hC, Contract.Foreign] using hNe
  | true => simpa [whenCalleeSpec, hC] using hBody hC

/-- Lift a `SplTransferCall` into a `CalleePostSpec` pinned to `splTokenProgId` so it composes
    with `whenCalleeSpec` and `CpiEffect.calleeCall`. -/
@[inline] def splTransferCalleeSpec (call : SplTransferCall ι α β) : CalleePostSpec ι α β where
  programId := splTokenProgId
  invoke := fun _ a _ b cur => call.run a b cur
  childScope := call.childScope
  body := fun db x a _ b => call.contract db x a b
  Post := fun _ a _ b mid post =>
    ∃ cur, call.run a b cur mid = .ok () post

/-- Lift a Token-2022 `SplTransferCall` into a `CalleePostSpec` pinned to `splToken2022ProgId`. -/
@[inline] def splTransfer2022CalleeSpec (call : SplTransferCall ι α β) (allowKyc : Bool := false) :
    CalleePostSpec ι α β where
  programId := splToken2022ProgId
  invoke := fun _ a _ b cur => CpiEffect.runSplTransfer2022 call allowKyc a b cur
  childScope := call.childScope
  body := fun db x a _ b =>
    let ok22 := tokAcct2022BytesOk (db (x.key call.src)) (x.key call.tokProg) &&
      tokAcct2022BytesOk (db (x.key call.dst)) (x.key call.tokProg) &&
      mint2022BytesOk (db (x.key call.mint)) (x.key call.tokProg) (call.decimals a) allowKyc
    guardContract ok22 (call.contract db x a b)
  Post := fun _ a _ b mid post =>
    ∃ cur, CpiEffect.runSplTransfer2022 call allowKyc a b cur mid = .ok () post

/-- Unchecked SPL `TransferChecked` CPI targeting `prog`. Used only inside `whenCpiEffect` after
    `CpiEffect.calleeCall` has verified `prog` against `programId`. Spells out `call.send` against
    `prog` so unrolled entries need no extra name and never reference `SplTransferCall.send`. -/
@[inline, dsl_unroll] private def sendSplTransfer (call : SplTransferCall ι α β)
    (prog : AccountView) (a : α) (b : β) (cur : Query.Cursor ι) : SolanaM Unit :=
  match call.auth with
  | .signer auth =>
    CPI.tokenTransferChecked prog (cur.slot call.src) (cur.slot call.mint) (cur.slot call.dst)
      (cur.slot auth) (call.amount a b) (call.decimals a)
  | .pda auth tag seedAcct bump =>
    CPI.tokenTransferCheckedSigned prog (cur.slot call.src) (cur.slot call.mint) (cur.slot call.dst)
      (cur.slot auth) (call.amount a b) (call.decimals a) tag
      (AccountView.keyPtr (cur.slot seedAcct)) (bump a)

/-- Token-2022 account and mint guards followed by the unchecked transfer CPI targeting `prog`, or
    `Err.incorrectProgramId` when `call.programs = .classic` (matching `CpiEffect.runSplTransfer2022`).
    Used only inside `whenCpiEffect` after `CpiEffect.calleeCall` has verified `prog = splToken2022ProgId`. -/
@[inline, dsl_unroll] private def sendSplTransfer2022 (call : SplTransferCall ι α β)
    (allowKyc : Bool) (prog : AccountView) (a : α) (b : β) (cur : Query.Cursor ι) : SolanaM Unit := do
  requireTokenAccount2022 (cur.slot call.src) prog
  requireTokenAccount2022 (cur.slot call.dst) prog
  requireSafeCollateralMint (cur.slot call.mint) prog (call.decimals a) allowKyc
    Err.illegalOwner Err.invalidAccountData Err.uninitializedAccount Err.invalidArgument
  match call.programs with
  | .tokenOr2022 => sendSplTransfer call prog a b cur
  | .classic => SolanaM.require false Err.incorrectProgramId

private theorem sendSplTransfer_eq_send (call : SplTransferCall ι α β)
    (a : α) (b : β) (cur : Query.Cursor ι) :
    sendSplTransfer call (cur.slot call.tokProg) a b cur = call.send a b cur := by
  cases call.auth <;> rfl

private theorem pure_bind_eq {f g₁ g₂ : SolanaM Unit} {s : SvmState}
    (hp : ∀ t, f s = .ok () t → t = s) (h : g₁ s = g₂ s) :
    (f >>= fun _ => g₁) s = (f >>= fun _ => g₂) s := by
  simp only [Bind.bind, SolanaM.bind]
  cases hf : f s with
  | err _ _ => rfl
  | ok u t =>
    cases hp t hf
    exact h

/-- Gate any `CpiEffect` on `cond a b` with input-level scope predicate `scopeActive`:
    when `cond a b = false`, the effect executes no CPI and preserves `post = mid` and `cpiTrace`,
    and when `scopeActive x = false`, `childScope x` is empty so unused child privileges are not required.
    For `.splTransfer` and `.splTransfer2022`, `CpiEffect.calleeCall` checks `call.tokProg` against
    `splTokenProgId` / `splToken2022ProgId`, and the conditional invocation uses that checked account
    directly without repeating the program-id comparison. -/
@[inline] def whenCpiEffect (cond : α → β → Bool) (scopeActive : Query.Inputs ι → Bool) :
    CpiEffect ι α β → CpiEffect ι α β
  | .none => .none
  | .splTransfer call => .calleeCall call.tokProg [call.src, call.dst]
      (whenCalleeSpec cond scopeActive
        { splTransferCalleeSpec call with
          invoke := fun prog a _ b cur => sendSplTransfer call prog a b cur })
  | .splTransfer2022 call allowKyc => .calleeCall call.tokProg [call.src, call.dst]
      (whenCalleeSpec cond scopeActive
        { splTransfer2022CalleeSpec call allowKyc with
          invoke := fun prog a _ b cur => sendSplTransfer2022 call allowKyc prog a b cur })
  | .calleeCall prog ws spec => .calleeCall prog ws (whenCalleeSpec cond scopeActive spec)

/-- `whenCpiEffect` on `.splTransfer` has the exact same runtime semantics (including errors,
    skip branch, and both `TokenPrograms` / `SplAuthKind` cases) as wrapping
    `splTransferCalleeSpec`, without repeating the program-id check. -/
theorem whenCpiEffect_splTransfer_toAfter_eq (cond : α → β → Bool)
    (scopeActive : Query.Inputs ι → Bool) (call : SplTransferCall ι α β)
    (a : α) (slot : UInt64) (b : β) (cur : Query.Cursor ι) (s : SvmState) :
    (whenCpiEffect cond scopeActive (.splTransfer call)).toAfter a slot b cur s =
      (CpiEffect.calleeCall call.tokProg [call.src, call.dst]
        (whenCalleeSpec cond scopeActive (splTransferCalleeSpec call))).toAfter a slot b cur s := by
  simp only [whenCpiEffect, CpiEffect.toAfter, whenCalleeSpec, splTransferCalleeSpec,
    Bind.bind, SolanaM.bind, requirePubkeyEq_eq]
  by_cases hKey : accKey s (cur.slot call.tokProg) = splTokenProgId
  · simp only [hKey, ↓reduceIte]
    cases hC : cond a b with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      rw [sendSplTransfer_eq_send, call.run_token hKey]
  · simp only [hKey, ↓reduceIte]

/-- `whenCpiEffect` on `.splTransfer2022` has the exact same runtime semantics (including `allowKyc`,
    error codes, order of checks, skip branch, and both `TokenPrograms` / `SplAuthKind` cases) as
    wrapping `splTransfer2022CalleeSpec`, without repeating the program-id check. -/
theorem whenCpiEffect_splTransfer2022_toAfter_eq (cond : α → β → Bool)
    (scopeActive : Query.Inputs ι → Bool) (call : SplTransferCall ι α β) (allowKyc : Bool)
    (a : α) (slot : UInt64) (b : β) (cur : Query.Cursor ι) (s : SvmState) :
    (whenCpiEffect cond scopeActive (.splTransfer2022 call allowKyc)).toAfter a slot b cur s =
      (CpiEffect.calleeCall call.tokProg [call.src, call.dst]
        (whenCalleeSpec cond scopeActive (splTransfer2022CalleeSpec call allowKyc))).toAfter
        a slot b cur s := by
  simp only [whenCpiEffect, CpiEffect.toAfter, whenCalleeSpec, splTransfer2022CalleeSpec,
    Bind.bind, SolanaM.bind, requirePubkeyEq_eq]
  by_cases hKey : accKey s (cur.slot call.tokProg) = splToken2022ProgId
  · simp only [hKey, ↓reduceIte]
    cases hC : cond a b with
    | false => rfl
    | true =>
      dsimp only [sendSplTransfer2022, CpiEffect.runSplTransfer2022]
      refine pure_bind_eq (fun _ hf => (requireTokenAccount2022_ok_iff.mp hf).1)
        (pure_bind_eq (fun _ hf => (requireTokenAccount2022_ok_iff.mp hf).1)
          (pure_bind_eq (fun _ hf => (collateralMintSafe_of_requireSafeCollateralMint hf).1) ?_))
      rw [call.run_eq, hKey]
      cases hP : call.programs with
      | tokenOr2022 =>
        have hAllow : TokenPrograms.allows .tokenOr2022 splToken2022ProgId = true := by decide
        simp only [hAllow, ite_true, sendSplTransfer_eq_send]
      | classic =>
        have hDisallow : TokenPrograms.allows .classic splToken2022ProgId = false := by decide
        simp only [hDisallow, Bool.false_eq_true, ite_false, SolanaM.require, SolanaM.fail]
  · simp only [hKey, ↓reduceIte]

/-- Model-level agreement when skipped: if `h.effect = .calleeCall prog ws (whenCalleeSpec cond
    scopeActive spec)`, `h.eval x slot = .ok (a, b, fs₁, fs₂)`, `cond a b = false`,
    `scopeActive x = false`, and `x.key prog = spec.programId`, then `h.model x slot db` is enabled
    whenever `h.localModel x slot` is enabled — requiring ZERO child account privileges! -/
theorem model_enabled_of_whenCalleeSpec_skip {len : UInt64} (h : VerifiedCpiEffectHandler ι len α β)
    {prog : ι} {ws : List ι} {cond : α → β → Bool} {scopeActive : Query.Inputs ι → Bool}
    {spec : CalleePostSpec ι α β}
    (hEff : h.effect = .calleeCall prog ws (whenCalleeSpec cond scopeActive spec))
    {pda : Pubkey → Pubkey → Prop} {s : Scope} {db : AccountDb} {x : Query.Inputs ι} {slot : UInt64}
    {a : α} {b : β} {fs₁ fs₂ : Contract.Words}
    (hEv : h.eval x slot = .ok (a, b, fs₁, fs₂))
    (hSkip : cond a b = false) (hScopeSkip : scopeActive x = false)
    (hProg : x.key prog = spec.programId)
    (hLocal : (h.localModel x slot).Enabled pda s db) :
    (h.model x slot db).Enabled pda s db := by
  rw [VerifiedCpiEffectHandler.model, hEff]
  refine ⟨hLocal, whenCalleeSpec_skip_childScope_grants cond scopeActive spec s pda hScopeSkip, ?_⟩
  simp only [VerifiedCpiHandler.ofExcept, hEv, guardContract, Contract.Enabled, beq_iff_eq, hProg,
    whenCalleeSpec, hSkip, Bool.false_eq_true, ↓reduceIte, and_self]

/-- Soundness & zero-CPI-trace theorem for a `VerifiedCpiEffectHandler` whose effect is gated by
    `whenCalleeSpec`: on the skip branch (`cond a b = false`), `post = h.midState cur w a slot b`,
    `post.cpiTrace = w.cpiTrace`, and `cur.slot prog` is pinned to `spec.programId`. -/
theorem backward_whenCalleeSpec_skip {len : UInt64} (h : VerifiedCpiEffectHandler ι len α β)
    {prog : ι} {ws : List ι} {cond : α → β → Bool} {scopeActive : Query.Inputs ι → Bool}
    {spec : CalleePostSpec ι α β}
    (hEff : h.effect = .calleeCall prog ws (whenCalleeSpec cond scopeActive spec))
    (bound : h.toCpiUpdate2.Bounded) {x : Query.Inputs ι} {cur : Query.Cursor ι}
    {s w post : SvmState} {clock : SolanaM UInt64} {slot : UInt64}
    (packet : cur.ix.len.toNat = x.ix.size)
    (reads : len.toNat ≤ x.ix.size → Query.Decodes len.toNat x cur s)
    (time : clock s = .ok slot w) (hOk : h.run clock cur s = .ok () post) :
    len.toNat ≤ x.ix.size ∧ (∀ q ∈ h.specs, q.2.Sat x q.1) ∧ (∀ q ∈ h.distinct, x.key q.1 ≠ x.key q.2) ∧
    match h.read.eval x with
    | .error _ => False
    | .ok a => match (h.compute a slot).eval with
      | .error _ => False
      | .ok b =>
        let mid := h.midState cur w a slot b
        accKey mid (cur.slot prog) = spec.programId ∧
        (cond a b = false → post = mid ∧ post.cpiTrace = w.cpiTrace) ∧
        (cond a b = true → spec.invoke (cur.slot prog) a slot b cur mid = .ok () post) := by
  obtain ⟨hIx, hSat, hDist, hRest⟩ := h.runP_cpi_split bound packet reads time hOk
  refine ⟨hIx, hSat, hDist, ?_⟩
  cases hR : h.read.eval x with
  | error _ => simp [hR] at hRest
  | ok a =>
    rw [hR] at hRest
    dsimp only at hRest ⊢
    cases hC : (h.compute a slot).eval with
    | error _ => simp [hC] at hRest
    | ok b =>
      rw [hC] at hRest
      dsimp only at hRest ⊢
      rw [CpiEffect.AfterPost.eq_def, hEff] at hRest
      obtain ⟨hKey, hInv⟩ := hRest
      refine ⟨hKey, fun hSkip => ?_, fun hRun => ?_⟩
      · obtain ⟨hEq, _⟩ := whenCalleeSpec_skip_post cond scopeActive spec hSkip hInv
        have hMidTrace : (h.midState cur w a slot b).cpiTrace = w.cpiTrace := by
          unfold VerifiedCpiEffectHandler.midState
          have hW : ∀ (p : Ptr) (st : SvmState) (fs : Contract.Words),
              (Contract.writeWords p st fs).cpiTrace = st.cpiTrace := by
            intro p st fs
            induction fs generalizing st with
            | nil => rfl
            | cons f rest ih => exact ih (st.writeU64 (p + f.1) f.2)
          rw [hW, hW]
        exact ⟨hEq, (congrArg SvmState.cpiTrace hEq).trans hMidTrace⟩
      · simpa [whenCalleeSpec, hRun] using hInv

end ConditionalSkip

/-! ### 2. Functional `Contract` Models for SPL Token `MintTo` and `Burn` -/

/-- Read the 8-byte little-endian `supply` field at byte offset 36 of an SPL Token mint account. -/
def splSupply (a : ChainAcct) : UInt64 := byteArrayReadU64 a.data 36

/-- Functional SPL Token `MintTo` contract: increases `mint` supply (offset 36) and `dst` balance
    (offset 64) by `amount`, guarded by `mint ≠ dst` and non-overflow on both fields. -/
def splMintToContract (db : AccountDb) (mint dst : Pubkey) (amount : UInt64) : Contract :=
  let sup0 := splSupply (db mint)
  let dst0 := (db dst).splAmount
  .seq (.require (decide (mint ≠ dst ∧
      sup0.toNat + amount.toNat < 2 ^ 64 ∧ dst0.toNat + amount.toNat < 2 ^ 64)))
    (.seq (.store mint 36 (u64ToLeBytes (sup0 + amount)))
          (.store dst 64 (u64ToLeBytes (dst0 + amount))))

/-- Owner-only SPL Token authority check (no matching delegate):
    `acct.owner = auth` (offset 32) and `¬ (delegate_opt = 1 ∧ delegate = auth)` (offsets 72, 76).
    Matches `defaultCpiHandler`'s zero-delegate-writeback Burn path (`Runtime.lean:1365-1382`)
    and `ConstructiveTokenOpsAuto.burn_handler_succeeds`. -/
def splOwnerOnlyAuthOk (acct : ChainAcct) (auth : Pubkey) : Bool :=
  byteArrayReadPubkey acct.data 32 == auth &&
  !(byteArrayReadU32 acct.data 72 == 1 && byteArrayReadPubkey acct.data 76 == auth)

/-- Functional SPL Token `Burn` contract (owner-only, no matching delegate, transaction-signer
    domain): requires `auth ∈ s.signers`, `splOwnerOnlyAuthOk (db account) auth`, `account ≠ mint`,
    `amount ≤ bal`, and `amount ≤ supply`, then decreases `account` balance (offset 64) and `mint`
    supply (offset 36) by `amount` with zero delegate-allowance writeback. -/
def splBurnContract (db : AccountDb) (account mint auth : Pubkey) (amount : UInt64) : Contract :=
  let bal0 := (db account).splAmount
  let sup0 := splSupply (db mint)
  .seq (.signed auth)
    (.seq (.require (decide (account ≠ mint ∧ amount ≤ bal0 ∧ amount ≤ sup0) &&
        splOwnerOnlyAuthOk (db account) auth))
      (.seq (.store account 64 (u64ToLeBytes (bal0 - amount)))
            (.store mint 36 (u64ToLeBytes (sup0 - amount)))))

section SplMintBurnContracts
variable {s : Scope} {db : AccountDb} {pda : Pubkey → Pubkey → Prop}

theorem splMintToContract_enabled (mint dst : Pubkey) (amount : UInt64) :
    (splMintToContract db mint dst amount).Enabled pda s db ↔
      mint ≠ dst ∧ (splSupply (db mint)).toNat + amount.toNat < 2 ^ 64 ∧
      (db dst).splAmount.toNat + amount.toNat < 2 ^ 64 ∧
      metaIsWritable s.metas mint = true ∧ (db mint).owner = s.program ∧ 44 ≤ (db mint).data.size ∧
      metaIsWritable s.metas dst = true ∧ (db dst).owner = s.program ∧ 72 ≤ (db dst).data.size := by
  unfold splMintToContract
  simp only [Contract.Enabled, Contract.apply, decide_eq_true_eq, u64ToLeBytes,
    List.length_cons, List.length_nil]
  constructor
  · rintro ⟨⟨ne, nwM, nwD⟩, ⟨wrM, ownM, fitM⟩, wrD, ownD, fitD⟩
    simp only [ne.symm, ↓reduceIte] at ownD fitD
    exact ⟨ne, nwM, nwD, wrM, ownM, fitM, wrD, ownD, fitD⟩
  · rintro ⟨ne, nwM, nwD, wrM, ownM, fitM, wrD, ownD, fitD⟩
    refine ⟨⟨ne, nwM, nwD⟩, ⟨wrM, ownM, fitM⟩, wrD, ?_, ?_⟩
    · simpa [ne.symm] using ownD
    · simpa [ne.symm] using fitD

theorem splMintToContract_foreign (mint dst : Pubkey) (amount : UInt64) {owner pid : Pubkey}
    (ne : pid ≠ owner) : (splMintToContract db mint dst amount).Foreign owner pid :=
  ⟨ne, ne, ne⟩

theorem splMintToContract_apply_other {mint dst k : Pubkey} {amount : UInt64}
    (hNeM : k ≠ mint) (hNeD : k ≠ dst) :
    (splMintToContract db mint dst amount).apply db k = db k := by
  simp [splMintToContract, Contract.apply, hNeM, hNeD]

theorem splMintToContract_amounts {mint dst : Pubkey} {amount : UInt64} (ne : mint ≠ dst)
    (fitM : 44 ≤ (db mint).data.size) (fitD : 72 ≤ (db dst).data.size) :
    splSupply ((splMintToContract db mint dst amount).apply db mint) = splSupply (db mint) + amount ∧
    ((splMintToContract db mint dst amount).apply db dst).splAmount = (db dst).splAmount + amount := by
  simp only [splMintToContract, Contract.apply, ne, ne.symm, ↓reduceIte, splSupply, ChainAcct.splAmount]
  exact ⟨Contract.byteArrayReadU64_patch_u64 fitM, Contract.byteArrayReadU64_patch_u64 fitD⟩

theorem splBurnContract_enabled (account mint auth : Pubkey) (amount : UInt64) :
    (splBurnContract db account mint auth amount).Enabled pda s db ↔
      auth ∈ s.signers ∧ account ≠ mint ∧ amount ≤ (db account).splAmount ∧
      amount ≤ splSupply (db mint) ∧ splOwnerOnlyAuthOk (db account) auth = true ∧
      metaIsWritable s.metas account = true ∧ (db account).owner = s.program ∧
        72 ≤ (db account).data.size ∧
      metaIsWritable s.metas mint = true ∧ (db mint).owner = s.program ∧ 44 ≤ (db mint).data.size := by
  unfold splBurnContract
  simp only [Contract.Enabled, Contract.apply, Bool.and_eq_true, decide_eq_true_eq, u64ToLeBytes,
    List.length_cons, List.length_nil]
  constructor
  · rintro ⟨hSg, ⟨⟨ne, leA, leM⟩, hOwnAuth⟩, ⟨wrA, ownA, fitA⟩, wrM, ownM, fitM⟩
    simp only [ne.symm, ↓reduceIte] at ownM fitM
    exact ⟨hSg, ne, leA, leM, hOwnAuth, wrA, ownA, fitA, wrM, ownM, fitM⟩
  · rintro ⟨hSg, ne, leA, leM, hOwnAuth, wrA, ownA, fitA, wrM, ownM, fitM⟩
    refine ⟨hSg, ⟨⟨ne, leA, leM⟩, hOwnAuth⟩, ⟨wrA, ownA, fitA⟩, wrM, ?_, ?_⟩
    · simpa [ne.symm] using ownM
    · simpa [ne.symm] using fitM

theorem splBurnContract_foreign (account mint auth : Pubkey) (amount : UInt64) {owner pid : Pubkey}
    (ne : pid ≠ owner) : (splBurnContract db account mint auth amount).Foreign owner pid :=
  ⟨ne, ne, ne, ne⟩

theorem splBurnContract_apply_other {account mint auth k : Pubkey} {amount : UInt64}
    (hNeA : k ≠ account) (hNeM : k ≠ mint) :
    (splBurnContract db account mint auth amount).apply db k = db k := by
  simp [splBurnContract, Contract.apply, hNeA, hNeM]

theorem splBurnContract_amounts {account mint auth : Pubkey} {amount : UInt64} (ne : account ≠ mint)
    (fitA : 72 ≤ (db account).data.size) (fitM : 44 ≤ (db mint).data.size) :
    ((splBurnContract db account mint auth amount).apply db account).splAmount =
      (db account).splAmount - amount ∧
    splSupply ((splBurnContract db account mint auth amount).apply db mint) =
      splSupply (db mint) - amount := by
  simp only [splBurnContract, Contract.apply, ne, ne.symm, ↓reduceIte, splSupply, ChainAcct.splAmount]
  exact ⟨Contract.byteArrayReadU64_patch_u64 fitA, Contract.byteArrayReadU64_patch_u64 fitM⟩

end SplMintBurnContracts

/-! ### 3. Declarative SPL `MintTo` Helper (`SplMintToCall`) -/

section Checked
variable {tokProg : AccountView} {body : SolanaM Unit} {s t : SvmState}

theorem checked_token (key : accKey s tokProg = splTokenProgId) :
    (requirePubkeyEq tokProg splTokenProgId Err.incorrectProgramId >>= fun _ => body) s = body s := by
  simp only [Bind.bind, SolanaM.bind, requirePubkeyEq_ok_iff.mpr ⟨rfl, key⟩]

theorem checked_other (other : accKey s tokProg ≠ splTokenProgId) :
    (requirePubkeyEq tokProg splTokenProgId Err.incorrectProgramId >>= fun _ => body) s =
      .err Err.incorrectProgramId s := by
  have h := requirePubkeyEq_eq tokProg splTokenProgId Err.incorrectProgramId s
  simp only [Bind.bind, SolanaM.bind, h, other, ↓reduceIte]

theorem checked_ok_iff :
    (requirePubkeyEq tokProg splTokenProgId Err.incorrectProgramId >>= fun _ => body) s = .ok () t ↔
      accKey s tokProg = splTokenProgId ∧ body s = .ok () t := by
  by_cases key : accKey s tokProg = splTokenProgId
  · rw [checked_token key]
    exact ⟨fun h => ⟨key, h⟩, fun h => h.2⟩
  · rw [checked_other key]
    exact ⟨fun h => (nomatch h), fun h => absurd h.1 key⟩

end Checked

/-- Declarative PDA-signed SPL Token `MintTo` CPI descriptor (opcode 7, 3-seed PDA signer
    `[tag, key(seedAcct), bump]`), matching `CPI.tokenMintToSigned`. -/
structure SplMintToCall (ι α β : Type) where
  tokProg  : ι
  mint     : ι
  dest     : ι
  auth     : ι
  tag      : UInt32
  seedAcct : ι
  bump     : α → UInt8
  amount   : α → β → UInt64

namespace SplMintToCall
variable {ι α β : Type} (call : SplMintToCall ι α β)

/-- The CPI alone: it calls `prog` without a check. Only `run` and `toCalleePostSpec` should use it. -/
@[inline, dsl_unroll] def send (prog : AccountView) (a : α) (b : β) (cur : Query.Cursor ι) : SolanaM Unit :=
  CPI.tokenMintToSigned prog (cur.slot call.mint) (cur.slot call.dest)
    (cur.slot call.auth) (call.amount a b) call.tag
    (AccountView.keyPtr (cur.slot call.seedAcct)) (call.bump a)

/-- Execute the SPL `MintTo` CPI. The program in slot `tokProg` must be SPL Token. It is checked first, so no
    other program is called or receives the signature. -/
@[inline, dsl_unroll] def run (a : α) (b : β) (cur : Query.Cursor ι) : SolanaM Unit := do
  requirePubkeyEq (cur.slot call.tokProg) splTokenProgId Err.incorrectProgramId
  call.send (cur.slot call.tokProg) a b cur

/-- A successful run called the SPL Token program. -/
theorem run_ok_iff {a : α} {b : β} {cur : Query.Cursor ι} {s t : SvmState} : call.run a b cur s = .ok () t ↔
    accKey s (cur.slot call.tokProg) = splTokenProgId ∧ call.send (cur.slot call.tokProg) a b cur s = .ok () t :=
  checked_ok_iff

/-- Any other program: the run fails in the state it started in, so nothing was called or signed. -/
theorem run_other_program {a : α} {b : β} {cur : Query.Cursor ι} {s : SvmState}
    (other : accKey s (cur.slot call.tokProg) ≠ splTokenProgId) :
    call.run a b cur s = .err Err.incorrectProgramId s :=
  checked_other other

/-- With SPL Token in the slot, the check passes and changes nothing. -/
theorem run_token {a : α} {b : β} {cur : Query.Cursor ι} {s : SvmState}
    (key : accKey s (cur.slot call.tokProg) = splTokenProgId) :
    call.run a b cur s = call.send (cur.slot call.tokProg) a b cur s :=
  checked_token key

/-- Convert `SplMintToCall` to a `SignedMint.Request` for `SignedMint.stage`. -/
def toSignedMintRequest (a : α) (b : β) (cur : Query.Cursor ι) : SignedMint.Request where
  token := cur.slot call.tokProg
  mint := cur.slot call.mint
  dest := cur.slot call.dest
  auth := cur.slot call.auth
  amount := call.amount a b
  tag := call.tag
  seed := AccountView.keyPtr (cur.slot call.seedAcct)
  bump := call.bump a

/-- Child CPI scope for `MintTo`: `[mint(W), dest(W), auth(S)]`. -/
def childScope (x : Query.Inputs ι) : Scope :=
  ⟨x.key call.tokProg,
    [⟨x.key call.mint, true⟩, ⟨x.key call.dest, true⟩, ⟨x.key call.auth, false⟩],
    [x.key call.auth]⟩

/-- Functional `Contract` for `MintTo`. -/
def contract (db : AccountDb) (x : Query.Inputs ι) (a : α) (b : β) : Contract :=
  splMintToContract db (x.key call.mint) (x.key call.dest) (call.amount a b)

/-- `CalleePostSpec` for `SplMintToCall` pinned to classic SPL Token (`splTokenProgId`).
    `invoke` calls the account that `CpiEffect.calleeCall` has just checked against `programId`. It spells
    out `call.send`, so that an unrolled entry needs no extra name. -/
@[inline, dsl_unroll] def toCalleePostSpec : CalleePostSpec ι α β where
  programId := splTokenProgId
  invoke := fun prog a _ b cur =>
    CPI.tokenMintToSigned prog (cur.slot call.mint) (cur.slot call.dest)
      (cur.slot call.auth) (call.amount a b) call.tag
      (AccountView.keyPtr (cur.slot call.seedAcct)) (call.bump a)
  childScope := call.childScope
  body := fun db x a _ b => call.contract db x a b
  Post := fun _ a _ b mid post => ∃ prog cur, call.send prog a b cur mid = .ok () post

/-- Unconditional `CpiEffect` for `SplMintToCall` (writable slots `[mint, dest]`). -/
@[inline] def toCpiEffect : CpiEffect ι α β :=
  .calleeCall call.tokProg [call.mint, call.dest] call.toCalleePostSpec

/-- Conditional `CpiEffect` for `SplMintToCall` that skips the CPI when `amount == 0` and uses
    `emptyChildScope` when `scopeActive x = false`. -/
@[inline, dsl_unroll] def toCpiEffectWhenNonZero (scopeActive : Query.Inputs ι → Bool) : CpiEffect ι α β :=
  .calleeCall call.tokProg [call.mint, call.dest]
    (whenCalleeSpec (fun a b => call.amount a b != 0) scopeActive call.toCalleePostSpec)

theorem childScope_grants_iff (x : Query.Inputs ι) (parent : Scope) (pda : Pubkey → Pubkey → Prop) :
    parent.grants (call.childScope x) pda ↔
      metaIsWritable parent.metas (x.key call.mint) = true ∧
      metaIsWritable parent.metas (x.key call.dest) = true ∧
      (x.key call.auth ∈ parent.signers ∨ pda parent.program (x.key call.auth)) := by
  unfold Scope.grants childScope
  constructor
  · rintro ⟨hWr, hSg⟩
    refine ⟨hWr (x.key call.mint) (by simp [metaIsWritable]),
      hWr (x.key call.dest) (by simp [metaIsWritable]),
      hSg (x.key call.auth) List.mem_cons_self⟩
  · rintro ⟨hM, hD, hA⟩
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · simp only [metaIsWritable, List.any_cons, List.any_nil, Bool.or_false,
        Bool.and_true, Bool.and_false, Bool.or_eq_true, beq_iff_eq] at hk
      rcases hk with rfl | rfl
      · exact hM
      · exact hD
    · simp only [List.mem_singleton] at hk
      exact hk ▸ hA

theorem footprintSafe (x : Query.Inputs ι) (a : α) (slot : UInt64) (b : β) (midDb : AccountDb) :
    CpiEffect.CalleeFootprintSafe [call.mint, call.dest] call.toCalleePostSpec x a slot b midDb := by
  intro k hOut
  have hNeM : k ≠ x.key call.mint := hOut call.mint List.mem_cons_self
  have hNeD : k ≠ x.key call.dest := hOut call.dest (List.mem_cons_of_mem _ List.mem_cons_self)
  exact splMintToContract_apply_other hNeM hNeD

theorem footprintSafe_whenNonZero (scopeActive : Query.Inputs ι → Bool) (x : Query.Inputs ι)
    (a : α) (slot : UInt64) (b : β) (midDb : AccountDb) :
    CpiEffect.CalleeFootprintSafe [call.mint, call.dest]
      (whenCalleeSpec (fun a b => call.amount a b != 0) scopeActive call.toCalleePostSpec)
      x a slot b midDb :=
  whenCalleeSpec_footprintSafe _ scopeActive (call.footprintSafe x a slot b midDb)

theorem foreign (db : AccountDb) (x : Query.Inputs ι) (a : α) (slot : UInt64) (b : β)
    {owner pid : Pubkey} (hNe : pid ≠ owner) :
    (call.toCalleePostSpec.body db x a slot b).Foreign owner pid :=
  splMintToContract_foreign (x.key call.mint) (x.key call.dest) (call.amount a b) hNe

theorem foreign_whenNonZero (scopeActive : Query.Inputs ι → Bool) (db : AccountDb)
    (x : Query.Inputs ι) (a : α) (slot : UInt64) (b : β) {owner pid : Pubkey} (hNe : pid ≠ owner) :
    ((whenCalleeSpec (fun a b => call.amount a b != 0) scopeActive call.toCalleePostSpec).body
      db x a slot b).Foreign owner pid :=
  whenCalleeSpec_foreign _ scopeActive hNe (fun _ => call.foreign db x a slot b hNe)

theorem skip_zero_cpiTrace (scopeActive : Query.Inputs ι → Bool) {progAcc : AccountView} {a : α}
    {slot : UInt64} {b : β} {cur : Query.Cursor ι} {mid post : SvmState}
    (hZero : call.amount a b = 0)
    (hOk : (whenCalleeSpec (fun a b => call.amount a b != 0) scopeActive
      call.toCalleePostSpec).invoke progAcc a slot b cur mid = .ok () post) :
    post = mid ∧ post.cpiTrace = mid.cpiTrace :=
  whenCalleeSpec_skip_post _ scopeActive _ (by simp [hZero]) hOk

/-- Direct bridge from `SplMintToCall.send` to `SignedMint.stage`: establishes the staged 9-byte
    SPL `MintTo` instruction `[7] ++ u64ToLeBytes amount` and 3 account metas `[mint(W), dest(W), auth(S)]`. -/
theorem stage_of_send (a : α) (b : β) (cur : Query.Cursor ι) (s : SvmState)
    (room : MathSpecs.StackRoom s 369)
    (mem : ∀ v ∈ SignedMint.views (call.toSignedMintRequest a b cur),
      LeanSVM.Verify.WireAuto.CpiBufAuto.inAccMem v 88) :
    let q := call.toSignedMintRequest a b cur
    let base := s.stackSp - 96
    let L := SignedMint.layout q base
    ∃ u, CpiInvokeAuto.CpiInvokeSpec (SignedMint.prepared q s base) u L.call q.token
        ⟨base - 272 + 256, 9⟩ L.entries L.views ∧
      memReadBytes u.mem (L.call.inv u).dataPtr 9 = [7] ++ u64ToLeBytes (call.amount a b) ∧
      call.send (cur.slot call.tokProg) a b cur s = SignedMint.invoke L.call u :=
  SignedMint.stage (call.toSignedMintRequest a b cur) s room mem

end SplMintToCall

/-! ### 4. Declarative SPL `Burn` Helper (`SplBurnCall`) -/

/-- Declarative owner-only, transaction-signer SPL Token `Burn` CPI descriptor (opcode 8), matching
    `CPI.tokenBurn` (which passes 0 PDA signer seeds). Scoped to the owner-only (no matching
    delegate) Burn domain where `defaultCpiHandler` performs no delegate-allowance writeback. -/
structure SplBurnCall (ι α β : Type) where
  tokProg : ι
  account : ι
  mint    : ι
  auth    : ι
  amount  : α → β → UInt64

namespace SplBurnCall
variable {ι α β : Type} (call : SplBurnCall ι α β)

/-- The CPI alone (0 PDA signer seeds): it calls `prog` without a check. Only `run` and
    `toCalleePostSpec` should use it. -/
@[inline, dsl_unroll] def send (prog : AccountView) (a : α) (b : β) (cur : Query.Cursor ι) : SolanaM Unit :=
  CPI.tokenBurn prog (cur.slot call.account) (cur.slot call.mint)
    (cur.slot call.auth) (call.amount a b)

/-- Execute the SPL `Burn` CPI. The program in slot `tokProg` must be SPL Token. It is checked first, so no
    other program is called. -/
@[inline, dsl_unroll] def run (a : α) (b : β) (cur : Query.Cursor ι) : SolanaM Unit := do
  requirePubkeyEq (cur.slot call.tokProg) splTokenProgId Err.incorrectProgramId
  call.send (cur.slot call.tokProg) a b cur

/-- A successful run called the SPL Token program. -/
theorem run_ok_iff {a : α} {b : β} {cur : Query.Cursor ι} {s t : SvmState} : call.run a b cur s = .ok () t ↔
    accKey s (cur.slot call.tokProg) = splTokenProgId ∧ call.send (cur.slot call.tokProg) a b cur s = .ok () t :=
  checked_ok_iff

/-- Any other program: the run fails in the state it started in, so nothing was called. -/
theorem run_other_program {a : α} {b : β} {cur : Query.Cursor ι} {s : SvmState}
    (other : accKey s (cur.slot call.tokProg) ≠ splTokenProgId) :
    call.run a b cur s = .err Err.incorrectProgramId s :=
  checked_other other

/-- With SPL Token in the slot, the check passes and changes nothing. -/
theorem run_token {a : α} {b : β} {cur : Query.Cursor ι} {s : SvmState}
    (key : accKey s (cur.slot call.tokProg) = splTokenProgId) :
    call.run a b cur s = call.send (cur.slot call.tokProg) a b cur s :=
  checked_token key

/-- Child CPI scope for `Burn`: `[account(W), mint(W), auth(S)]`. -/
def childScope (x : Query.Inputs ι) : Scope :=
  ⟨x.key call.tokProg,
    [⟨x.key call.account, true⟩, ⟨x.key call.mint, true⟩, ⟨x.key call.auth, false⟩],
    [x.key call.auth]⟩

/-- Functional `Contract` for owner-only, transaction-signer `Burn`. -/
def contract (db : AccountDb) (x : Query.Inputs ι) (a : α) (b : β) : Contract :=
  splBurnContract db (x.key call.account) (x.key call.mint) (x.key call.auth) (call.amount a b)

/-- `CalleePostSpec` for `SplBurnCall` pinned to classic SPL Token (`splTokenProgId`).
    `invoke` calls the account that `CpiEffect.calleeCall` has just checked against `programId`. It spells
    out `call.send`, so that an unrolled entry needs no extra name. -/
@[inline, dsl_unroll] def toCalleePostSpec : CalleePostSpec ι α β where
  programId := splTokenProgId
  invoke := fun prog a _ b cur =>
    CPI.tokenBurn prog (cur.slot call.account) (cur.slot call.mint)
      (cur.slot call.auth) (call.amount a b)
  childScope := call.childScope
  body := fun db x a _ b => call.contract db x a b
  Post := fun _ a _ b mid post => ∃ prog cur, call.send prog a b cur mid = .ok () post

/-- Unconditional `CpiEffect` for `SplBurnCall` (writable slots `[account, mint]`). -/
@[inline] def toCpiEffect : CpiEffect ι α β :=
  .calleeCall call.tokProg [call.account, call.mint] call.toCalleePostSpec

/-- Conditional `CpiEffect` for `SplBurnCall` that skips the CPI when `amount == 0` and uses
    `emptyChildScope` when `scopeActive x = false`. -/
@[inline, dsl_unroll] def toCpiEffectWhenNonZero (scopeActive : Query.Inputs ι → Bool) : CpiEffect ι α β :=
  .calleeCall call.tokProg [call.account, call.mint]
    (whenCalleeSpec (fun a b => call.amount a b != 0) scopeActive call.toCalleePostSpec)

/-- Because `CPI.tokenBurn` passes 0 PDA signer seeds (`pda := fun _ _ => False`), `childScope`
    strictly requires `auth` to be an outer transaction signer (`x.key call.auth ∈ parent.signers`). -/
theorem childScope_grants_noPda_iff (x : Query.Inputs ι) (parent : Scope) :
    parent.grants (call.childScope x) (fun _ _ => False) ↔
      metaIsWritable parent.metas (x.key call.account) = true ∧
      metaIsWritable parent.metas (x.key call.mint) = true ∧
      x.key call.auth ∈ parent.signers := by
  unfold Scope.grants childScope
  constructor
  · rintro ⟨hWr, hSg⟩
    have hAuth := hSg (x.key call.auth) List.mem_cons_self
    refine ⟨hWr (x.key call.account) (by simp [metaIsWritable]),
      hWr (x.key call.mint) (by simp [metaIsWritable]), ?_⟩
    rcases hAuth with hIn | hFalse
    · exact hIn
    · exact False.elim hFalse
  · rintro ⟨hA, hM, hAuth⟩
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · simp only [metaIsWritable, List.any_cons, List.any_nil, Bool.or_false,
        Bool.and_true, Bool.and_false, Bool.or_eq_true, beq_iff_eq] at hk
      rcases hk with rfl | rfl
      · exact hA
      · exact hM
    · simp only [List.mem_singleton] at hk
      exact Or.inl (hk ▸ hAuth)

theorem footprintSafe (x : Query.Inputs ι) (a : α) (slot : UInt64) (b : β) (midDb : AccountDb) :
    CpiEffect.CalleeFootprintSafe [call.account, call.mint] call.toCalleePostSpec x a slot b midDb := by
  intro k hOut
  have hNeA : k ≠ x.key call.account := hOut call.account List.mem_cons_self
  have hNeM : k ≠ x.key call.mint := hOut call.mint (List.mem_cons_of_mem _ List.mem_cons_self)
  exact splBurnContract_apply_other hNeA hNeM

theorem footprintSafe_whenNonZero (scopeActive : Query.Inputs ι → Bool) (x : Query.Inputs ι)
    (a : α) (slot : UInt64) (b : β) (midDb : AccountDb) :
    CpiEffect.CalleeFootprintSafe [call.account, call.mint]
      (whenCalleeSpec (fun a b => call.amount a b != 0) scopeActive call.toCalleePostSpec)
      x a slot b midDb :=
  whenCalleeSpec_footprintSafe _ scopeActive (call.footprintSafe x a slot b midDb)

theorem foreign (db : AccountDb) (x : Query.Inputs ι) (a : α) (slot : UInt64) (b : β)
    {owner pid : Pubkey} (hNe : pid ≠ owner) :
    (call.toCalleePostSpec.body db x a slot b).Foreign owner pid :=
  splBurnContract_foreign (x.key call.account) (x.key call.mint) (x.key call.auth)
    (call.amount a b) hNe

theorem foreign_whenNonZero (scopeActive : Query.Inputs ι → Bool) (db : AccountDb)
    (x : Query.Inputs ι) (a : α) (slot : UInt64) (b : β) {owner pid : Pubkey} (hNe : pid ≠ owner) :
    ((whenCalleeSpec (fun a b => call.amount a b != 0) scopeActive call.toCalleePostSpec).body
      db x a slot b).Foreign owner pid :=
  whenCalleeSpec_foreign _ scopeActive hNe (fun _ => call.foreign db x a slot b hNe)

theorem skip_zero_cpiTrace (scopeActive : Query.Inputs ι → Bool) {progAcc : AccountView} {a : α}
    {slot : UInt64} {b : β} {cur : Query.Cursor ι} {mid post : SvmState}
    (hZero : call.amount a b = 0)
    (hOk : (whenCalleeSpec (fun a b => call.amount a b != 0) scopeActive
      call.toCalleePostSpec).invoke progAcc a slot b cur mid = .ok () post) :
    post = mid ∧ post.cpiTrace = mid.cpiTrace :=
  whenCalleeSpec_skip_post _ scopeActive _ (by simp [hZero]) hOk

end SplBurnCall

end LeanSVM.Verify.DslCpiMintBurn

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslCpiMintBurn."
