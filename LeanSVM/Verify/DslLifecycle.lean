import LeanSVM.Verify.VerifiedCpiHandler
import LeanSVM.Verify.CpiInvokeAuto

/-!
Declarative account lifecycle combinators (Feature #7: create / realloc / close with System CPI
and lamport moves for Core 0/2/5/19 & InitPool), layered over `VerifiedHandler`, `Query.Close`,
`VerifiedCloseHandler`, and `CpiInvokeAuto.createAccount_pda_spec`.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslLifecycle

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.SvmPeel
open LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.AccountView (dataPtr)

/-! ### 1. Shared Lamport Conservation, Frame, and Prefix Helpers -/

/-- Solana runtime per-instruction account realloc cap (10 KiB = 10,240 bytes). -/
abbrev MAX_REALLOC_INCREASE : UInt64 := 10240

/-- Total lamports held by key `k` in an account map (`0` when absent/reaped). -/
def acctLamports (accts : Pubkey → Option ChainAcct) (k : Pubkey) : Nat :=
  match accts k with | some r => r.lamports.toNat | none => 0
theorem acctLamports_acctOrEmpty (c : Chain) (k : Pubkey) :
    (c.acctOrEmpty k).lamports.toNat = acctLamports c.accts k := by
  unfold Chain.acctOrEmpty acctLamports
  cases c.accts k with | none => rfl | some _ => rfl
private theorem acctLamports_commit_eq {ctr : Contract} {s : Scope} {c : Chain} {k : Pubkey}
    (hWr : metaIsWritable s.metas k = true) :
    acctLamports (ctr.commit s c) k = (ctr.apply c.acctOrEmpty k).lamports.toNat := by
  unfold Contract.commit acctLamports
  simp only [hWr, ↓reduceIte]
  by_cases hZ : (ctr.apply c.acctOrEmpty k).lamports = 0
  · simp only [beq_iff_eq, hZ, ↓reduceIte]
    rfl
  · simp only [beq_iff_eq, hZ, ↓reduceIte]
private theorem lamports_conserved_of_disabled {c : Chain} {s : Scope} {pda : Pubkey → Pubkey → Prop}
    {ok : Bool} {result : Pubkey → Option ChainAcct} {k₁ k₂ : Pubkey}
    (step : (Contract.require false).Outcome pda s c ok result) :
    acctLamports result k₁ + acctLamports result k₂ = acctLamports c.accts k₁ + acctLamports c.accts k₂ := by
  cases hOk : ok with
  | false => rw [show result = c.accts by simpa [hOk] using step.2]
  | true => exact Bool.noConfusion (step.1.mp hOk)
private theorem lamports_conserved_of_apply {c : Chain} {s : Scope} {pda : Pubkey → Pubkey → Prop}
    {ok : Bool} {result : Pubkey → Option ChainAcct} {ctr : Contract} {src dst : Pubkey} {amt : UInt64}
    (hWrS : metaIsWritable s.metas src = true) (hWrD : metaIsWritable s.metas dst = true)
    (hLe : amt ≤ (c.acctOrEmpty src).lamports) (hNoWrap : (c.acctOrEmpty dst).lamports.toNat + amt.toNat < 2 ^ 64)
    (hSrc : (ctr.apply c.acctOrEmpty src).lamports = (c.acctOrEmpty src).lamports - amt)
    (hDst : (ctr.apply c.acctOrEmpty dst).lamports = (c.acctOrEmpty dst).lamports + amt)
    (step : ctr.Outcome pda s c ok result) :
    acctLamports result src + acctLamports result dst = acctLamports c.accts src + acctLamports c.accts dst := by
  cases hOk : ok with
  | false => rw [show result = c.accts by simpa [hOk] using step.2]
  | true =>
    rw [show result = ctr.commit s c by simpa [hOk] using step.2,
      acctLamports_commit_eq hWrS, acctLamports_commit_eq hWrD, hSrc, hDst,
      UInt64.toNat_sub_of_le _ _ hLe, UInt64.toNat_add, Nat.mod_eq_of_lt hNoWrap,
      acctLamports_acctOrEmpty, acctLamports_acctOrEmpty]
    have hLeNat := UInt64.le_iff_toNat_le.mp hLe
    rw [acctLamports_acctOrEmpty] at hLeNat
    omega

/-- Unconditional lamport conservation across `.seq (.transfer src dst amt) (.words kW fs)`. -/
theorem transfer_words_lamports_conserved {c : Chain} {s : Scope} {pda : Pubkey → Pubkey → Prop}
    {ok : Bool} {result : Pubkey → Option ChainAcct} {src dst kW : Pubkey} {amt : UInt64} {fs : Contract.Words}
    (hNe : src ≠ dst) (hWrS : metaIsWritable s.metas src = true) (hWrD : metaIsWritable s.metas dst = true)
    (hLe : amt ≤ (c.acctOrEmpty src).lamports) (hNoWrap : (c.acctOrEmpty dst).lamports.toNat + amt.toNat < 2 ^ 64)
    (step : (Contract.seq (.transfer src dst amt) (.words kW fs)).Outcome pda s c ok result) :
    acctLamports result src + acctLamports result dst = acctLamports c.accts src + acctLamports c.accts dst :=
  lamports_conserved_of_apply hWrS hWrD hLe hNoWrap
    (by simp only [Contract.apply, Contract.words_lamports, ↓reduceIte])
    (by simp only [Contract.apply, Contract.words_lamports, hNe.symm, ↓reduceIte]) step

/-- Unconditional lamport conservation across `.seq (.words kW fs) (.transfer src dst amt)`. -/
theorem words_transfer_lamports_conserved {c : Chain} {s : Scope} {pda : Pubkey → Pubkey → Prop}
    {ok : Bool} {result : Pubkey → Option ChainAcct} {src dst kW : Pubkey} {amt : UInt64} {fs : Contract.Words}
    (hNe : src ≠ dst) (hWrS : metaIsWritable s.metas src = true) (hWrD : metaIsWritable s.metas dst = true)
    (hLe : amt ≤ (c.acctOrEmpty src).lamports) (hNoWrap : (c.acctOrEmpty dst).lamports.toNat + amt.toNat < 2 ^ 64)
    (step : (Contract.seq (.words kW fs) (.transfer src dst amt)).Outcome pda s c ok result) :
    acctLamports result src + acctLamports result dst = acctLamports c.accts src + acctLamports c.accts dst :=
  lamports_conserved_of_apply hWrS hWrD hLe hNoWrap
    (by simp only [Contract.apply, ↓reduceIte, Contract.words_lamports])
    (by simp only [Contract.apply, hNe.symm, ↓reduceIte, Contract.words_lamports]) step

private theorem foreign_words {kW owner pid : Pubkey} {fs : Contract.Words} (ne : pid ≠ owner) :
    (Contract.words kW fs).Foreign owner pid := by
  induction fs with
  | nil => exact ne
  | cons _ _ ih => exact ⟨ne, ih⟩

private theorem apply_transfer_words_other {src dst kW k : Pubkey} {amt : UInt64} {fs : Contract.Words}
    {db : AccountDb} (neS : k ≠ src) (neD : k ≠ dst) (neW : k ≠ kW) :
    (Contract.seq (.transfer src dst amt) (.words kW fs)).apply db k = db k := by
  simp only [Contract.apply]
  rw [Query.Update2.words_other kW k fs _ neW]
  simp [neS, neD]

private theorem peel_guarded_compute {ι α β : Type} {len : UInt64}
    {specs : List (ι × AccountSpec ι)} {errAlias : UInt64} {distinct : List (ι × ι)}
    {read : Query ι len.toNat α} {compute : α → UInt64 → Scalar β} {tail : α → UInt64 → β → SolanaM Unit}
    {x : Query.Inputs ι} {cur : Query.Cursor ι} {s w post : SvmState} {clock : SolanaM UInt64} {slot : UInt64}
    (bound : ∀ y : Query.Inputs ι, len.toNat ≤ y.ix.size → (guardedRead specs errAlias distinct read).bounded y)
    (packet : cur.ix.len.toNat = x.ix.size) (reads : len.toNat ≤ x.ix.size → Query.Decodes len.toNat x cur s)
    (time : clock s = .ok slot w)
    (hOk : (do
      SolanaM.require (cur.ix.len >= len) Err.invalidInstructionData
      let a ← (guardedRead specs errAlias distinct read).run cur
      let sl ← clock
      let b ← (compute a sl).run
      tail a sl b) s = .ok () post) :
    len.toNat ≤ x.ix.size ∧ (∀ q ∈ specs, q.2.Sat x q.1) ∧ (∀ q ∈ distinct, x.key q.1 ≠ x.key q.2) ∧
    match read.eval x with
    | .error _ => False
    | .ok a =>
      match (compute a slot).eval with
      | .error _ => False
      | .ok b => tail a slot b w = .ok () post := by
  obtain ⟨hIxB, hOk⟩ := bind_require_ok hOk
  have hIx : len.toNat ≤ x.ix.size := by
    have hGe : len ≤ cur.ix.len := of_decide_eq_true hIxB
    rw [UInt64.le_iff_toNat_le, packet] at hGe
    exact hGe
  have hValid := (guardedRead specs errAlias distinct read).valid (reads hIx) (bound x hIx)
  simp only [Bind.bind, SolanaM.bind, hValid] at hOk
  cases hG : (guardedRead specs errAlias distinct read).eval x with
  | error _ => simp [hG, Query.result] at hOk
  | ok a =>
    simp only [hG, Query.result, time, Scalar.valid] at hOk
    cases hC : (compute a slot).eval with
    | error _ => simp [hC] at hOk
    | ok b =>
      simp only [hC] at hOk
      obtain ⟨hSat, hDist, hReadOk⟩ := (guardedRead_eval_ok_iff specs errAlias distinct read x a).mp hG
      refine ⟨hIx, hSat, hDist, ?_⟩
      simp only [hReadOk, hC]
      exact hOk

/-! ### 2. `VerifiedCreateHandler` (System `CreateAccount` CPI + Init-Once + Stamped `Writes`) -/

/-- Declarative account-creation handler: enforces fresh-account init-once
    (`target.dataLen == 0 && target.lamports == 0`), invokes a System `CreateAccount` CPI
    (PDA or keypair-signed), and stamps initial header/state fields via `Writes`. -/
structure VerifiedCreateHandler (ι : Type) (len : UInt64) (α β : Type) where
  system    : ι
  payer     : ι
  target    : ι
  specs     : List (ι × AccountSpec ι)
  distinct  : List (ι × ι) := []
  errAlias  : UInt64 := Err.invalidAccountData
  errInit   : UInt64 := Err.accountAlreadyInitialized
  read      : Query ι len.toNat α
  compute   : α → UInt64 → Scalar β
  lamports  : α → UInt64 → β → UInt64
  space     : α → UInt64 → β → UInt64
  fields    : α → UInt64 → β → LeanSVM.Writes
  createCpi : α → UInt64 → β → Query.Cursor ι → SolanaM Unit
namespace VerifiedCreateHandler
variable {ι α β : Type} {len : UInt64} (h : VerifiedCreateHandler ι len α β)
@[inline] def run (clock : SolanaM UInt64) (p : Query.Cursor ι) : SolanaM Unit := do
  SolanaM.require (p.ix.len >= len) Err.invalidInstructionData
  let a ← (guardedRead h.specs h.errAlias h.distinct h.read).run p
  let slot ← clock
  let b ← (h.compute a slot).run
  let tLen ← AccountView.dataLen (p.slot h.target)
  let tLam ← AccountView.lamports (p.slot h.target)
  SolanaM.require (tLen == 0 && tLam == 0) h.errInit
  h.createCpi a slot b p
  (h.fields a slot b).emit (dataPtr (p.slot h.target)) (pure ())
@[inline] def entry {n : Nat} (h : VerifiedCreateHandler (Fin n) len α β)
    (clock : SolanaM UInt64) (dupErr : UInt64 := Err.invalidAccountData) (input : Ptr) : SolanaM Unit := do
  let cur ← parsePrefixStrict n input dupErr
  h.run clock cur
def eval (x : Query.Inputs ι) (slot : UInt64) :
    Except UInt64 (α × β × UInt64 × UInt64 × Contract.Words) :=
  if x.ix.size < len.toNat then .error Err.invalidInstructionData
  else match (guardedRead h.specs h.errAlias h.distinct h.read).eval x with
  | .error e => .error e
  | .ok a => match (h.compute a slot).eval with
    | .error e => .error e
    | .ok b =>
      if (x.acct h.target).data.size == 0 && (x.acct h.target).lamports == 0 then
        if h.lamports a slot b <= (x.acct h.payer).lamports &&
            (x.acct h.target).lamports.toNat + (h.lamports a slot b).toNat < 2 ^ 64 then
          .ok (a, b, h.lamports a slot b, h.space a slot b, (h.fields a slot b).words)
        else .error Err.insufficientFunds
      else .error h.errInit
def Bounded : Prop :=
  ∀ x : Query.Inputs ι, len.toNat ≤ x.ix.size → (guardedRead h.specs h.errAlias h.distinct h.read).bounded x
theorem bounded (hWf : ∀ p ∈ h.specs, p.2.WellFormed)
    (hRead : ∀ x, len.toNat ≤ x.ix.size →
      (∀ p ∈ h.specs, p.2.Sat x p.1) → (∀ p ∈ h.distinct, x.key p.1 ≠ x.key p.2) → h.read.bounded x) :
    h.Bounded := guardedRead_bounded h.specs h.errAlias h.distinct h.read hWf hRead
def model (x : Query.Inputs ι) (slot : UInt64) : Contract :=
  match h.eval x slot with
  | .error _ => .require false
  | .ok (_, _, lam, _, fs) => .seq (.transfer (x.key h.payer) (x.key h.target) lam) (.words (x.key h.target) fs)
def PostSpec (x : Query.Inputs ι) (slot : UInt64) (cur : Query.Cursor ι) (w post : SvmState) : Prop :=
  len.toNat ≤ x.ix.size ∧ (∀ q ∈ h.specs, q.2.Sat x q.1) ∧ (∀ q ∈ h.distinct, x.key q.1 ≠ x.key q.2) ∧
  w.readU64 (cur.slot h.target + ABI.accDataLenOffset) = 0 ∧
  w.readU64 (cur.slot h.target + ABI.accLamportsOffset) = 0 ∧
  match h.read.eval x with
  | .error _ => False
  | .ok a => match (h.compute a slot).eval with
    | .error _ => False
    | .ok b => ∃ created, h.createCpi a slot b cur w = .ok () created ∧
        post = Contract.writeWords (dataPtr (cur.slot h.target)) created (h.fields a slot b).words

/-- Generic backward soundness theorem for `VerifiedCreateHandler.run`. -/
theorem backward_ok (bound : h.Bounded) {x : Query.Inputs ι} {cur : Query.Cursor ι}
    {s w post : SvmState} {clock : SolanaM UInt64} {slot : UInt64}
    (packet : cur.ix.len.toNat = x.ix.size) (reads : len.toNat ≤ x.ix.size → Query.Decodes len.toNat x cur s)
    (time : clock s = .ok slot w) (hOk : h.run clock cur s = .ok () post) :
    h.PostSpec x slot cur w post := by
  obtain ⟨hIx, hSat, hDist, hRest⟩ := peel_guarded_compute bound packet reads time hOk
  cases hR : h.read.eval x with
  | error _ => simp [hR] at hRest
  | ok a =>
    rw [hR] at hRest
    dsimp only at hRest
    cases hC : (h.compute a slot).eval with
    | error _ => simp [hC] at hRest
    | ok b =>
      rw [hC] at hRest
      simp only [Bind.bind, SolanaM.bind, AccountView.dataLen, AccountView.lamports, rawLoadU64] at hRest
      obtain ⟨hFresh, hRest⟩ := bind_require_ok hRest
      simp only [Bool.and_eq_true, beq_iff_eq] at hFresh
      obtain ⟨_, created, hCpi, hEmit⟩ := (bind_ok_iff ..).mp hRest
      rw [congrFun ((h.fields a slot b).valid (dataPtr (cur.slot h.target)) (pure ())) created] at hEmit
      obtain ⟨_, hPostEq⟩ := (pure_ok_iff ..).mp (wordStores_ok_tail hEmit)
      refine ⟨hIx, hSat, hDist, hFresh.1, hFresh.2, ?_⟩
      simp only [hR, hC]
      exact ⟨created, hCpi, hPostEq⟩

/-- Fresh-account init-once guarantee: already-initialized or funded targets fail unconditionally. -/
theorem init_once_rejects_live (bound : h.Bounded) {x : Query.Inputs ι} {cur : Query.Cursor ι}
    {s w post : SvmState} {clock : SolanaM UInt64} {slot : UInt64}
    (packet : cur.ix.len.toNat = x.ix.size) (reads : len.toNat ≤ x.ix.size → Query.Decodes len.toNat x cur s)
    (time : clock s = .ok slot w)
    (hDirty : w.readU64 (cur.slot h.target + ABI.accDataLenOffset) ≠ 0 ∨
      w.readU64 (cur.slot h.target + ABI.accLamportsOffset) ≠ 0) :
    h.run clock cur s ≠ .ok () post := by
  intro hOk
  obtain ⟨_, _, _, hLenZ, hLamZ, _⟩ := h.backward_ok bound packet reads time hOk
  exact hDirty.elim (fun hl => hl hLenZ) (fun hl => hl hLamZ)

/-- Bridge to `CpiInvokeAuto.createAccount_pda_spec` for PDA-signed `SystemProgram.createAccount`. -/
theorem backward_ok_pda {owner group : Ptr} {parts : List ByteSlice}
    (hCpiEq : ∀ a slot b cur, h.createCpi a slot b cur =
      SystemProgram.createAccount (cur.slot h.system) (cur.slot h.payer) (cur.slot h.target)
        (h.lamports a slot b) (h.space a slot b) owner group)
    (bound : h.Bounded) {x : Query.Inputs ι} {cur : Query.Cursor ι} {s w post : SvmState}
    {clock : SolanaM UInt64} {slot : UInt64} (packet : cur.ix.len.toNat = x.ix.size)
    (reads : len.toNat ≤ x.ix.size → Query.Decodes len.toNat x cur s) (time : clock s = .ok slot w)
    (env : CreateAccountInputs w (cur.slot h.system) (cur.slot h.payer) (cur.slot h.target) owner group parts)
    (hOk : h.run clock cur s = .ok () post) :
    match h.read.eval x with
    | .error _ => False
    | .ok a => match (h.compute a slot).eval with
      | .error _ => False
      | .ok b => ∃ created u,
          w.cpiHandler u.mem ((createCall w (cur.slot h.payer) (cur.slot h.target) group).inv u) =
            (0, proposal (createCall w (cur.slot h.payer) (cur.slot h.target) group) u) ∧
          CreateAccountPdaSpec w u created (createCall w (cur.slot h.payer) (cur.slot h.target) group)
            (cur.slot h.system) (cur.slot h.payer) (cur.slot h.target)
            (h.lamports a slot b) (h.space a slot b) owner parts ∧
          post = Contract.writeWords (dataPtr (cur.slot h.target)) created (h.fields a slot b).words := by
  obtain ⟨_, _, _, _, _, hRest⟩ := h.backward_ok bound packet reads time hOk
  cases hR : h.read.eval x with
  | error _ => simp [hR] at hRest
  | ok a =>
    rw [hR] at hRest
    dsimp only at hRest ⊢
    cases hC : (h.compute a slot).eval with
    | error _ => simp [hC] at hRest
    | ok b =>
      rw [hC] at hRest
      obtain ⟨created, hCreate, hPost⟩ := hRest
      rw [hCpiEq a slot b cur] at hCreate
      obtain ⟨u, hHand, hSpec⟩ := createAccount_pda_spec env hCreate
      exact ⟨created, u, hHand, hSpec, hPost⟩

section CreateOutcome
variable {c : Chain} {s : Scope} {pda : Pubkey → Pubkey → Prop}
  {ok : Bool} {result : Pubkey → Option ChainAcct} {owner k : Pubkey}

private theorem eval_lamports_bounds {x : Query.Inputs ι} {slot lam space : UInt64} {a : α} {b : β}
    {fs : Contract.Words} (hEv : h.eval x slot = .ok (a, b, lam, space, fs)) :
    lam ≤ (x.acct h.payer).lamports ∧ (x.acct h.target).lamports.toNat + lam.toNat < 2 ^ 64 := by
  unfold eval at hEv
  split at hEv
  · cases hEv
  · split at hEv
    · cases hEv
    · split at hEv
      · cases hEv
      · split at hEv
        · split at hEv
          · next _ _ _ _ _ hFnd =>
            cases hEv
            simpa [Bool.and_eq_true, decide_eq_true_eq] using hFnd
          · cases hEv
        · cases hEv

theorem lamports_conserved (x : Query.Inputs ι) (slot : UInt64)
    (hAcctP : x.acct h.payer = c.acctOrEmpty (x.key h.payer))
    (hAcctT : x.acct h.target = c.acctOrEmpty (x.key h.target))
    (hNe : x.key h.payer ≠ x.key h.target) (hWrP : metaIsWritable s.metas (x.key h.payer) = true)
    (hWrT : metaIsWritable s.metas (x.key h.target) = true) (step : (h.model x slot).Outcome pda s c ok result) :
    acctLamports result (x.key h.payer) + acctLamports result (x.key h.target) =
      acctLamports c.accts (x.key h.payer) + acctLamports c.accts (x.key h.target) := by
  unfold model at step
  cases hEv : h.eval x slot with
  | error _ =>
    rw [hEv] at step
    exact lamports_conserved_of_disabled step
  | ok r =>
    obtain ⟨_, _, lam, _, _⟩ := r
    rw [hEv] at step
    obtain ⟨hLe, hNw⟩ := h.eval_lamports_bounds hEv
    rw [hAcctP] at hLe
    rw [hAcctT] at hNw
    exact transfer_words_lamports_conserved hNe hWrP hWrT hLe hNw step
theorem nonTarget_unchanged (x : Query.Inputs ι) (slot : UInt64)
    (step : (h.model x slot).Outcome pda s c ok result) (neP : k ≠ x.key h.payer) (neT : k ≠ x.key h.target)
    (live : ∀ r, c.accts k = some r → r.lamports ≠ 0) : result k = c.accts k := by
  refine outcome_unchanged_of_apply_eq step ?_ live
  unfold model
  cases h.eval x slot with | error _ => rfl | ok _ => exact apply_transfer_words_other neP neT neT
theorem protects (x : Query.Inputs ι) (slot : UInt64)
    (step : (h.model x slot).Outcome pda s c ok result) (other : s.program ≠ owner)
    (live : ∀ k, metaIsWritable s.metas k = true → ∀ r, c.accts k = some r → r.lamports ≠ 0) :
    Contract.Protects owner c result := by
  refine step.protects ?_ live
  unfold model
  cases h.eval x slot with | error _ => exact other | ok _ => exact ⟨other, foreign_words other⟩

end CreateOutcome
end VerifiedCreateHandler

/-! ### 3. `VerifiedReallocHandler` (Bounded Resize + Lamport Move + Stamped `Writes`) -/

inductive LamportMove where
  | none | fundFromPayer (lamports : UInt64) | refundToPayer (lamports : UInt64)
/-- Declarative account-realloc handler with optional lamport top-up/refund and field writes. -/
structure VerifiedReallocHandler (ι : Type) (len : UInt64) (α β : Type) where
  system   : ι
  payer    : ι
  target   : ι
  specs    : List (ι × AccountSpec ι)
  distinct : List (ι × ι) := []
  errAlias : UInt64 := Err.invalidAccountData
  read     : Query ι len.toNat α
  compute  : α → UInt64 → Scalar β
  newLen   : α → UInt64 → β → UInt64
  move     : α → UInt64 → β → LamportMove
  fields   : α → UInt64 → β → LeanSVM.Writes
namespace VerifiedReallocHandler
variable {ι α β : Type} {len : UInt64} (h : VerifiedReallocHandler ι len α β)
@[inline] def runMove (sys payer target : AccountView) : LamportMove → SolanaM Unit
  | .none => pure ()
  | .fundFromPayer lam => CPI.systemTransfer sys payer target lam
  | .refundToPayer lam => do
    let tLam ← AccountView.lamports target
    let pLam ← AccountView.lamports payer
    SolanaM.require (lam <= tLam) Err.insufficientFunds
    let newPLam ← checkedAdd64 pLam lam
    AccountView.setLamports target (tLam - lam)
    AccountView.setLamports payer newPLam
@[inline] def run (clock : SolanaM UInt64) (p : Query.Cursor ι) : SolanaM Unit := do
  SolanaM.require (p.ix.len >= len) Err.invalidInstructionData
  let a ← (guardedRead h.specs h.errAlias h.distinct h.read).run p
  let slot ← clock
  let b ← (h.compute a slot).run
  let oldLen ← AccountView.dataLen (p.slot h.target)
  let tgtLen := h.newLen a slot b
  let maxLen ← checkedAdd64 oldLen MAX_REALLOC_INCREASE
  SolanaM.require (tgtLen <= maxLen) Err.invalidRealloc
  runMove (p.slot h.system) (p.slot h.payer) (p.slot h.target) (h.move a slot b)
  rawStoreU64 (p.slot h.target + ABI.accDataLenOffset) tgtLen
  (h.fields a slot b).emit (dataPtr (p.slot h.target)) (pure ())
def Bounded : Prop :=
  ∀ x : Query.Inputs ι, len.toNat ≤ x.ix.size → (guardedRead h.specs h.errAlias h.distinct h.read).bounded x
theorem bounded (hWf : ∀ p ∈ h.specs, p.2.WellFormed)
    (hRead : ∀ x, len.toNat ≤ x.ix.size →
      (∀ p ∈ h.specs, p.2.Sat x p.1) → (∀ p ∈ h.distinct, x.key p.1 ≠ x.key p.2) → h.read.bounded x) :
    h.Bounded := guardedRead_bounded h.specs h.errAlias h.distinct h.read hWf hRead
def eval (x : Query.Inputs ι) (slot : UInt64) :
    Except UInt64 (α × β × UInt64 × LamportMove × Contract.Words) := do
  if x.ix.size < len.toNat then throw Err.invalidInstructionData
  let a ← (guardedRead h.specs h.errAlias h.distinct h.read).eval x
  let b ← (h.compute a slot).eval
  let tgtLen := h.newLen a slot b
  if tgtLen.toNat ≤ (x.acct h.target).data.size + MAX_REALLOC_INCREASE.toNat then
    return (a, b, tgtLen, h.move a slot b, (h.fields a slot b).words)
  else throw Err.invalidRealloc
def model (x : Query.Inputs ι) (slot : UInt64) : Contract :=
  match h.eval x slot with
  | .error _ => .require false
  | .ok (_, _, _, mv, fs) => match mv with
    | .none => Contract.words (x.key h.target) fs
    | .fundFromPayer lam => .seq (.transfer (x.key h.payer) (x.key h.target) lam) (.words (x.key h.target) fs)
    | .refundToPayer lam => .seq (.transfer (x.key h.target) (x.key h.payer) lam) (.words (x.key h.target) fs)
def PostSpec (x : Query.Inputs ι) (slot : UInt64) (cur : Query.Cursor ι) (w post : SvmState) : Prop :=
  len.toNat ≤ x.ix.size ∧ (∀ q ∈ h.specs, q.2.Sat x q.1) ∧ (∀ q ∈ h.distinct, x.key q.1 ≠ x.key q.2) ∧
  match h.read.eval x with
  | .error _ => False
  | .ok a => match (h.compute a slot).eval with
    | .error _ => False
    | .ok b =>
      let oldLen := w.readU64 (cur.slot h.target + ABI.accDataLenOffset)
      oldLen.toNat + MAX_REALLOC_INCREASE.toNat < 2 ^ 64 ∧ h.newLen a slot b ≤ oldLen + MAX_REALLOC_INCREASE ∧
      ∃ moved, runMove (cur.slot h.system) (cur.slot h.payer) (cur.slot h.target) (h.move a slot b) w = .ok () moved ∧
        post = Contract.writeWords (dataPtr (cur.slot h.target))
          (moved.writeU64 (cur.slot h.target + ABI.accDataLenOffset) (h.newLen a slot b))
          (h.fields a slot b).words

theorem backward_ok (bound : h.Bounded) {x : Query.Inputs ι} {cur : Query.Cursor ι}
    {s w post : SvmState} {clock : SolanaM UInt64} {slot : UInt64}
    (packet : cur.ix.len.toNat = x.ix.size) (reads : len.toNat ≤ x.ix.size → Query.Decodes len.toNat x cur s)
    (time : clock s = .ok slot w) (hOk : h.run clock cur s = .ok () post) :
    h.PostSpec x slot cur w post := by
  obtain ⟨hIx, hSat, hDist, hRest⟩ := peel_guarded_compute bound packet reads time hOk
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
      simp only [Bind.bind, SolanaM.bind, AccountView.dataLen, rawLoadU64] at hRest
      obtain ⟨maxLen, w1, hAdd, hRest⟩ := (bind_ok_iff ..).mp hRest
      unfold checkedAdd64 at hAdd
      obtain ⟨hNwB, hAdd⟩ := bind_require_ok hAdd
      obtain ⟨hMax, hW1⟩ := (pure_ok_iff ..).mp hAdd
      subst maxLen
      subst w1
      have hNw : (w.readU64 (cur.slot h.target + ABI.accDataLenOffset)).toNat + MAX_REALLOC_INCREASE.toNat < 2 ^ 64 :=
        (u64_add_ge_self_iff ..).mp (of_decide_eq_true hNwB)
      obtain ⟨hCapB, hRest⟩ := bind_require_ok hRest
      obtain ⟨_, moved, hMv, hRest⟩ := (bind_ok_iff ..).mp hRest
      simp only [rawStoreU64] at hRest
      rw [congrFun ((h.fields a slot b).valid (dataPtr (cur.slot h.target)) (pure ()))
        (moved.writeU64 (cur.slot h.target + ABI.accDataLenOffset) (h.newLen a slot b))] at hRest
      obtain ⟨_, hPostEq⟩ := (pure_ok_iff ..).mp (wordStores_ok_tail hRest)
      exact ⟨hNw, of_decide_eq_true hCapB, moved, hMv, hPostEq⟩

section ReallocOutcome
variable {c : Chain} {s : Scope} {pda : Pubkey → Pubkey → Prop}
  {ok : Bool} {result : Pubkey → Option ChainAcct} {owner k : Pubkey}

theorem lamports_conserved (x : Query.Inputs ι) (slot : UInt64) (hNe : x.key h.payer ≠ x.key h.target)
    (hWrP : metaIsWritable s.metas (x.key h.payer) = true) (hWrT : metaIsWritable s.metas (x.key h.target) = true)
    (hBounds : ∀ a b tgtLen mv fs, h.eval x slot = .ok (a, b, tgtLen, mv, fs) →
      match mv with
      | .none => True
      | .fundFromPayer lam => lam ≤ (c.acctOrEmpty (x.key h.payer)).lamports ∧
          (c.acctOrEmpty (x.key h.target)).lamports.toNat + lam.toNat < 2 ^ 64
      | .refundToPayer lam => lam ≤ (c.acctOrEmpty (x.key h.target)).lamports ∧
          (c.acctOrEmpty (x.key h.payer)).lamports.toNat + lam.toNat < 2 ^ 64)
    (step : (h.model x slot).Outcome pda s c ok result) :
    acctLamports result (x.key h.payer) + acctLamports result (x.key h.target) =
      acctLamports c.accts (x.key h.payer) + acctLamports c.accts (x.key h.target) := by
  unfold model at step
  cases hEv : h.eval x slot with
  | error _ =>
    rw [hEv] at step
    exact lamports_conserved_of_disabled step
  | ok r =>
    obtain ⟨a, b, tgtLen, mv, fs⟩ := r
    rw [hEv] at step
    have hB := hBounds a b tgtLen mv fs hEv
    cases mv with
    | none =>
      cases hOk : ok with
      | false => rw [show result = c.accts by simpa [hOk] using step.2]
      | true =>
        rw [show result = (Contract.words (x.key h.target) fs).commit s c by simpa [hOk] using step.2,
          acctLamports_commit_eq hWrP, acctLamports_commit_eq hWrT, Contract.words_lamports,
          Contract.words_lamports, acctLamports_acctOrEmpty, acctLamports_acctOrEmpty]
    | fundFromPayer lam => exact transfer_words_lamports_conserved hNe hWrP hWrT hB.1 hB.2 step
    | refundToPayer lam =>
      have hC := transfer_words_lamports_conserved hNe.symm hWrT hWrP hB.1 hB.2 step
      omega
theorem nonTarget_unchanged (x : Query.Inputs ι) (slot : UInt64)
    (step : (h.model x slot).Outcome pda s c ok result) (neP : k ≠ x.key h.payer) (neT : k ≠ x.key h.target)
    (live : ∀ r, c.accts k = some r → r.lamports ≠ 0) : result k = c.accts k := by
  refine outcome_unchanged_of_apply_eq step ?_ live
  unfold model
  cases h.eval x slot with
  | error _ => rfl
  | ok r =>
    obtain ⟨_, _, _, mv, fs⟩ := r
    cases mv with
    | none => exact Query.Update2.words_other (x.key h.target) k fs _ neT
    | fundFromPayer _ => exact apply_transfer_words_other neP neT neT
    | refundToPayer _ => exact apply_transfer_words_other neT neP neT
theorem protects (x : Query.Inputs ι) (slot : UInt64)
    (step : (h.model x slot).Outcome pda s c ok result) (other : s.program ≠ owner)
    (live : ∀ k, metaIsWritable s.metas k = true → ∀ r, c.accts k = some r → r.lamports ≠ 0) :
    Contract.Protects owner c result := by
  refine step.protects ?_ live
  unfold model
  cases h.eval x slot with
  | error _ => exact other
  | ok r =>
    obtain ⟨_, _, _, mv, _⟩ := r
    cases mv with
    | none => exact foreign_words other
    | fundFromPayer _ => exact ⟨other, foreign_words other⟩
    | refundToPayer _ => exact ⟨other, foreign_words other⟩

end ReallocOutcome
end VerifiedReallocHandler

/-! ### 4. `CloseWithTombstone` (Permanent Nonzero Tombstone Bridge over `VerifiedCloseHandler`) -/

/-- Account-close handler stamping a permanent nonzero tombstone before draining lamports to `dest`. -/
structure CloseWithTombstone (ι : Type) (len : UInt64) (α β : Type) where
  target       : ι
  dest         : ι
  specs        : List (ι × AccountSpec ι)
  distinct     : List (ι × ι) := []
  errAlias     : UInt64 := Err.invalidAccountData
  tombstoneOff : UInt64 := 0
  tombstone    : UInt64
  tombstone_ne : tombstone ≠ 0
  read         : Query ι len.toNat α
  compute      : α → UInt64 → Scalar β
  clearFields  : α → UInt64 → β → LeanSVM.Writes
  event        : α → UInt64 → β → UInt64 → Event

namespace CloseWithTombstone
variable {ι α β : Type} {len : UInt64} (h : CloseWithTombstone ι len α β)

@[inline] def toCloseHandler : VerifiedCloseHandler ι len α β :=
  ⟨h.target, h.dest, h.specs, h.distinct, h.errAlias, h.read, h.compute,
    fun a slot b => Writes.put h.tombstoneOff h.tombstone (h.clearFields a slot b), h.event⟩
@[inline] def run (clock : SolanaM UInt64) (p : Query.Cursor ι) : SolanaM Unit := h.toCloseHandler.run clock p
def eval (x : Query.Inputs ι) (slot : UInt64) : Except UInt64 Contract.Words := h.toCloseHandler.eval x slot
def model (x : Query.Inputs ι) (slot : UInt64) : Contract := h.toCloseHandler.model x slot

theorem tombstone_head {x : Query.Inputs ι} {slot : UInt64} {fs : Contract.Words}
    (hEv : h.eval x slot = .ok fs) : ∃ rest, fs = (h.tombstoneOff, h.tombstone) :: rest ∧ h.tombstone ≠ 0 := by
  obtain ⟨_, _, a, _, b, _, hFs⟩ := (Query.Close.eval_ok ..).mp hEv
  exact ⟨(h.clearFields a slot b).words, hFs.symm, h.tombstone_ne⟩
theorem backward_ok (bound : h.toCloseHandler.toClose.Bounded) {x : Query.Inputs ι} {cur : Query.Cursor ι}
    {s w post : SvmState} {clock : SolanaM UInt64} {slot : UInt64}
    (packet : cur.ix.len.toNat = x.ix.size) (reads : len.toNat ≤ x.ix.size → Query.Decodes len.toNat x cur s)
    (time : clock s = .ok slot w)
    (lamT : AccountView.lamports (cur.slot h.target) w = .ok (x.acct h.target).lamports w)
    (lamD : AccountView.lamports (cur.slot h.dest) w = .ok (x.acct h.dest).lamports w)
    (hOk : h.run clock cur s = .ok () post) :
    h.toCloseHandler.PostSpec x slot w post (cur.slot h.target) (cur.slot h.dest) :=
  h.toCloseHandler.backward_ok bound packet reads time lamT lamD hOk
theorem lamports_conserved {c : Chain} {s : Scope} {pda : Pubkey → Pubkey → Prop}
    {ok : Bool} {result : Pubkey → Option ChainAcct} (x : Query.Inputs ι) (slot : UInt64)
    (hAcctT : x.acct h.target = c.acctOrEmpty (x.key h.target))
    (hAcctD : x.acct h.dest = c.acctOrEmpty (x.key h.dest))
    (hNe : x.key h.target ≠ x.key h.dest) (hWrT : metaIsWritable s.metas (x.key h.target) = true)
    (hWrD : metaIsWritable s.metas (x.key h.dest) = true) (step : (h.model x slot).Outcome pda s c ok result) :
    acctLamports result (x.key h.target) + acctLamports result (x.key h.dest) =
      acctLamports c.accts (x.key h.target) + acctLamports c.accts (x.key h.dest) := by
  unfold model VerifiedCloseHandler.model Query.Close.model at step
  cases hEv : h.toCloseHandler.toClose.eval x slot with
  | error _ =>
    rw [hEv] at step
    exact lamports_conserved_of_disabled (by simpa [Query.Close.contract] using step)
  | ok fs =>
    rw [hEv] at step
    have hNw := ((Query.Close.eval_ok ..).mp hEv).2.1
    dsimp only [toCloseHandler, VerifiedCloseHandler.toClose] at hNw
    rw [hAcctT, hAcctD] at hNw
    have hStep : (Contract.seq (.words (x.key h.target) fs)
        (.transfer (x.key h.target) (x.key h.dest) (c.acctOrEmpty (x.key h.target)).lamports)).Outcome
        pda s c ok result := by
      simpa [Query.Close.contract, toCloseHandler, VerifiedCloseHandler.toClose, hAcctT] using step
    exact words_transfer_lamports_conserved hNe hWrT hWrD (UInt64.le_refl _) hNw hStep
theorem nonTarget_unchanged {c : Chain} {s : Scope} {pda : Pubkey → Pubkey → Prop}
    {ok : Bool} {result : Pubkey → Option ChainAcct} {k : Pubkey} (x : Query.Inputs ι) (slot : UInt64)
    (step : (h.model x slot).Outcome pda s c ok result) (neT : k ≠ x.key h.target)
    (neD : k ≠ x.key h.dest) (live : ∀ r, c.accts k = some r → r.lamports ≠ 0) : result k = c.accts k :=
  h.toCloseHandler.nonTarget_unchanged x slot step neT neD live
theorem protects {c : Chain} {s : Scope} {pda : Pubkey → Pubkey → Prop}
    {ok : Bool} {result : Pubkey → Option ChainAcct} {owner : Pubkey} (x : Query.Inputs ι) (slot : UInt64)
    (step : (h.model x slot).Outcome pda s c ok result) (other : s.program ≠ owner)
    (live : ∀ k, metaIsWritable s.metas k = true → ∀ r, c.accts k = some r → r.lamports ≠ 0) :
    Contract.Protects owner c result :=
  h.toCloseHandler.protects x slot step other live

end CloseWithTombstone
end LeanSVM.Verify.DslLifecycle
