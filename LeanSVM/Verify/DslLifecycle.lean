import LeanSVM.Verify.VerifiedCpiHandler
import LeanSVM.Verify.CpiInvokeAuto
/-! Declarative account lifecycle combinators (Feature #7: create / realloc / close with System CPI
and lamport moves for Core 0/2/5/19 & InitPool), layered over `VerifiedHandler`, `Query.Close`,
`VerifiedCloseHandler`, and `CpiInvokeAuto.createAccount_pda_spec`. -/
set_option autoImplicit false
namespace LeanSVM.Verify.DslLifecycle
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
  LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.CpiInvokeAuto
  LeanSVM.Verify.SvmPeel LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.AccountView (dataPtr)
/-! ### 1. Shared Byte/Word, Lamport Conservation, and Prefix Helpers -/
abbrev MAX_REALLOC_INCREASE : UInt64 := 10240
def wordsFit (size : Nat) (fs : Contract.Words) : Bool := fs.all (fun p => decide (p.1.toNat + 8 ≤ size))
theorem wordsFit_eq_true_iff (size : Nat) (fs : Contract.Words) :
    wordsFit size fs = true ↔ Contract.Fits size fs := by simp [wordsFit, Contract.Fits]
def acctLamports (accts : Pubkey → Option ChainAcct) (k : Pubkey) : Nat :=
  match accts k with | some r => r.lamports.toNat | none => 0
theorem acctLamports_acctOrEmpty (c : Chain) (k : Pubkey) :
    (c.acctOrEmpty k).lamports.toNat = acctLamports c.accts k := by
  unfold Chain.acctOrEmpty acctLamports
  cases c.accts k with | none => rfl | some _ => rfl
private def stepPair (kP kT : Pubkey) (pL tL : UInt64) (aP aT : ChainAcct)
    (base : Pubkey → Option ChainAcct) : Pubkey → Option ChainAcct := fun k =>
  if k = kT then (if tL == 0 then none else some aT)
  else if k = kP then (if pL == 0 then none else some aP) else base k
private theorem acctLamports_pair_ite {kP kT : Pubkey} (hNe : kP ≠ kT)
    (pL tL : UInt64) (aP aT : ChainAcct) (hP : aP.lamports = pL) (hT : aT.lamports = tL)
    (rest : Pubkey → Option ChainAcct) :
    acctLamports (stepPair kP kT pL tL aP aT rest) kP +
      acctLamports (stepPair kP kT pL tL aP aT rest) kT = pL.toNat + tL.toNat := by
  dsimp only [acctLamports, stepPair]
  simp only [hNe, ↓reduceIte]
  by_cases hp : pL = 0
  · by_cases ht : tL = 0
    · simp [hp, ht]
    · simp [hp, ht, hT]
  · by_cases ht : tL = 0
    · simp [hp, ht, hP]
    · simp [hp, ht, hP, hT]
private theorem acctOrEmpty_owner_ne {c : Chain} {k owner : Pubkey}
    (h : (c.acctOrEmpty k).owner ≠ owner) {old : ChainAcct} (hC : c.accts k = some old) : old.owner ≠ owner :=
  fun hOwn => h (by simp [Chain.acctOrEmpty, hC, hOwn])
private theorem pair_step_protects {owner kP kT : Pubkey} {c : Chain} {pL tL : UInt64} {aP aT : ChainAcct}
    (hOwnT : aT.owner ≠ owner) (hOwnP : aP.owner ≠ owner)
    (hNoOldT : ∀ old, c.accts kT = some old → old.owner ≠ owner)
    (hNoOldP : ∀ old, c.accts kP = some old → old.owner ≠ owner) :
    Contract.Protects owner c (stepPair kP kT pL tL aP aT c.accts) := by
  refine ⟨fun k old hC hOwn => ?_, fun k new hNew hOwn _ => ?_⟩
  · by_cases hT : k = kT
    · exact absurd hOwn (hNoOldT old (hT ▸ hC))
    · by_cases hP : k = kP
      · exact absurd hOwn (hNoOldP old (hP ▸ hC))
      · exact ⟨old.lamports, by simp [stepPair, hT, hP, hC]⟩
  · dsimp only [stepPair] at hNew
    by_cases hT : k = kT
    · simp only [hT, ↓reduceIte] at hNew
      split at hNew
      · cases hNew
      · cases hNew
        exact absurd hOwn hOwnT
    · simp only [hT, ↓reduceIte] at hNew
      by_cases hP : k = kP
      · simp only [hP, ↓reduceIte] at hNew
        split at hNew
        · cases hNew
        · cases hNew
          exact absurd hOwn hOwnP
      · simp only [hP, ↓reduceIte] at hNew
        exact ⟨new, new.lamports, hNew, rfl⟩
private theorem protects_refl (owner : Pubkey) (c : Chain) : Contract.Protects owner c c.accts :=
  ⟨fun _ old hC _ => ⟨old.lamports, hC⟩, fun _ new hC _ _ => ⟨new, new.lamports, hC, rfl⟩⟩
private def evalReadCompute {ι α β : Type} (len : UInt64) (specs : List (ι × AccountSpec ι))
    (errAlias : UInt64) (distinct : List (ι × ι)) (read : Query ι len.toNat α)
    (compute : α → UInt64 → Scalar β) (x : Query.Inputs ι) (slot : UInt64) : Except UInt64 (α × β) :=
  if x.ix.size < len.toNat then .error Err.invalidInstructionData
  else match (guardedRead specs errAlias distinct read).eval x with
  | .error e => .error e
  | .ok a => match (compute a slot).eval with | .error e => .error e | .ok b => .ok (a, b)
private theorem except_if_ok {γ : Type} {c : Bool} {e : UInt64} {a : Except UInt64 γ} {r : γ}
    (h : (if c = true then a else .error e) = .ok r) : c = true ∧ a = .ok r := by
  cases c with | true => exact ⟨rfl, h⟩ | false => cases h
def applyWordsBytes (data : ByteArray) : Contract.Words → ByteArray
  | [] => data | (off, val) :: rest => applyWordsBytes (patch data off.toNat (u64ToLeBytes val)) rest
@[simp] theorem applyWordsBytes_size (data : ByteArray) (fs : Contract.Words) :
    (applyWordsBytes data fs).size = data.size := by
  induction fs generalizing data with
  | nil => rfl | cons p _ ih => simpa [applyWordsBytes, patch_size] using ih (patch data p.1.toNat (u64ToLeBytes p.2))
theorem applyWordsBytes_append (data : ByteArray) (fs₁ fs₂ : Contract.Words) :
    applyWordsBytes data (fs₁ ++ fs₂) = applyWordsBytes (applyWordsBytes data fs₁) fs₂ := by
  induction fs₁ generalizing data with
  | nil => rfl | cons p _ ih => exact ih (patch data p.1.toNat (u64ToLeBytes p.2))
theorem applyWordsBytes_snoc_byte {data : ByteArray} {fs : Contract.Words} {off val : UInt64} {j : Nat}
    (hj : j < 8) (hFit : off.toNat + 8 ≤ data.size) :
    byteArrayRead (applyWordsBytes data (fs ++ [(off, val)])) (off.toNat + j) = (u64ToLeBytes val)[j]'hj := by
  have hSz : off.toNat + j < (applyWordsBytes data fs).size := by
    rw [applyWordsBytes_size]
    omega
  rw [applyWordsBytes_append, applyWordsBytes, applyWordsBytes, patch_byte hSz]
  have hL : j < (u64ToLeBytes val).length := hj
  simp only [Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left, List.getElem?_eq_getElem hL, Option.getD_some]
  rfl
theorem contract_words_apply_data (k : Pubkey) (fs : Contract.Words) (db : AccountDb) :
    ((Contract.words k fs).apply db k).data = applyWordsBytes (db k).data fs := by
  induction fs generalizing db with
  | nil => rfl
  | cons p _ ih =>
    simpa [Contract.words, Contract.apply, applyWordsBytes] using
      ih ((Contract.store k p.1.toNat (u64ToLeBytes p.2)).apply db)
def resizeBytes (data : ByteArray) (newLen : Nat) : ByteArray :=
  ⟨Array.ofFn fun i : Fin newLen => if h : i.val < data.size then data[i.val] else 0⟩
@[simp] theorem resizeBytes_size (data : ByteArray) (newLen : Nat) :
    (resizeBytes data newLen).size = newLen := by simp only [resizeBytes, ByteArray.size, Array.size_ofFn]
@[inline] def writesSnoc (w : LeanSVM.Writes) (off val : UInt64) : LeanSVM.Writes where
  emit := fun base next => w.emit base (rawStoreU64 (base + off) val >>= fun _ => next)
  words := w.words ++ [(off, val)]
  valid := fun base next => by
    funext s
    rw [congrFun (w.valid base (rawStoreU64 (base + off) val >>= fun _ => next)) s]
    induction w.words generalizing s with
    | nil => rfl | cons p _ ih => exact ih (s.writeU64 (base + p.1) p.2)
private theorem acctLamports_commit_eq {ctr : Contract} {s : Scope} {c : Chain} {k : Pubkey}
    (hWr : metaIsWritable s.metas k = true) :
    acctLamports (ctr.commit s c) k = (ctr.apply c.acctOrEmpty k).lamports.toNat := by
  unfold Contract.commit acctLamports
  by_cases hZ : (ctr.apply c.acctOrEmpty k).lamports = 0
  · simp [hWr, hZ]
  · simp [hWr, hZ]
theorem words_transfer_lamports_conserved {c : Chain} {s : Scope} {pda : Pubkey → Pubkey → Prop}
    {ok : Bool} {result : Pubkey → Option ChainAcct} {src dst kW : Pubkey} {amt : UInt64} {fs : Contract.Words}
    (hNe : src ≠ dst) (hWrS : metaIsWritable s.metas src = true) (hWrD : metaIsWritable s.metas dst = true)
    (hLe : amt ≤ (c.acctOrEmpty src).lamports) (hNoWrap : (c.acctOrEmpty dst).lamports.toNat + amt.toNat < 2 ^ 64)
    (step : (Contract.seq (.words kW fs) (.transfer src dst amt)).Outcome pda s c ok result) :
    acctLamports result src + acctLamports result dst = acctLamports c.accts src + acctLamports c.accts dst := by
  cases hOk : ok with
  | false => rw [show result = c.accts by simpa [hOk] using step.2]
  | true =>
    rw [show result = (Contract.seq (.words kW fs) (.transfer src dst amt)).commit s c by simpa [hOk] using step.2,
      acctLamports_commit_eq hWrS, acctLamports_commit_eq hWrD]
    simp only [Contract.apply, ↓reduceIte, hNe.symm, Contract.words_lamports]
    rw [UInt64.toNat_sub_of_le _ _ hLe, UInt64.toNat_add, Nat.mod_eq_of_lt hNoWrap,
      acctLamports_acctOrEmpty, acctLamports_acctOrEmpty]
    have := acctLamports_acctOrEmpty c src ▸ UInt64.le_iff_toNat_le.mp hLe
    omega
private theorem peel_guarded_compute {ι α β : Type} {len : UInt64}
    {specs : List (ι × AccountSpec ι)} {errAlias : UInt64} {distinct : List (ι × ι)}
    {read : Query ι len.toNat α} {compute : α → UInt64 → Scalar β} {tail : α → UInt64 → β → SolanaM Unit}
    {x : Query.Inputs ι} {cur : Query.Cursor ι} {s w post : SvmState} {clock : SolanaM UInt64} {slot : UInt64}
    (bound : ∀ y : Query.Inputs ι, len.toNat ≤ y.ix.size → (guardedRead specs errAlias distinct read).bounded y)
    (packet : cur.ix.len.toNat = x.ix.size) (reads : len.toNat ≤ x.ix.size → Query.Decodes len.toNat x cur s)
    (time : clock s = .ok slot w)
    (hOk : (do SolanaM.require (cur.ix.len >= len) Err.invalidInstructionData
               let a ← (guardedRead specs errAlias distinct read).run cur
               let sl ← clock
               let b ← (compute a sl).run
               tail a sl b) s = .ok () post) :
    len.toNat ≤ x.ix.size ∧ (∀ q ∈ specs, q.2.Sat x q.1) ∧ (∀ q ∈ distinct, x.key q.1 ≠ x.key q.2) ∧
    match read.eval x with
    | .error _ => False
    | .ok a => match (compute a slot).eval with | .error _ => False | .ok b => tail a slot b w = .ok () post := by
  obtain ⟨hIxB, hOk⟩ := bind_require_ok hOk
  have hIx : len.toNat ≤ x.ix.size := by
    have hGe := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hIxB)
    rwa [packet] at hGe
  have hValid := (guardedRead specs errAlias distinct read).valid (reads hIx) (bound x hIx)
  simp only [Bind.bind, SolanaM.bind, hValid] at hOk
  cases hG : (guardedRead specs errAlias distinct read).eval x with
  | error _ => simp [hG, Query.result] at hOk
  | ok a =>
    simp only [hG, Query.result, time, Scalar.valid] at hOk
    cases hC : (compute a slot).eval with
    | error _ => simp [hC] at hOk
    | ok b =>
      obtain ⟨hSat, hDist, hReadOk⟩ := (guardedRead_eval_ok_iff specs errAlias distinct read x a).mp hG
      exact ⟨hIx, hSat, hDist, by simpa [hReadOk, hC] using hOk⟩
/-! ### 2. `VerifiedCreateHandler` (Non-Vacuous Allocation + Owner Assignment + Init-Once) -/
def mkCreatedAcct (key pid : Pubkey) (lam space : UInt64) (fs : Contract.Words) : ChainAcct :=
  ⟨key, pid, lam, applyWordsBytes ⟨Array.replicate space.toNat 0⟩ fs, false⟩
@[simp] theorem mkCreatedAcct_size (key pid : Pubkey) (lam space : UInt64) (fs : Contract.Words) :
    (mkCreatedAcct key pid lam space fs).data.size = space.toNat :=
  (applyWordsBytes_size ..).trans Array.size_replicate
/-- `createCpi` is arbitrary code. It must check the programs it calls. `SystemProgram.createAccount`
    checks the System program. `CPI.systemTransfer`, `CPI.systemAllocateSigned` and
    `CPI.systemAssignSigned` do not, so code using them must call `CPI.checkSystemProg` first. -/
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
  match evalReadCompute len h.specs h.errAlias h.distinct h.read h.compute x slot with
  | .error e => .error e
  | .ok (a, b) =>
    if (x.acct h.target).data.size == 0 && (x.acct h.target).lamports == 0 then
      let lam := h.lamports a slot b
      let sp := h.space a slot b
      let fs := (h.fields a slot b).words
      if lam <= (x.acct h.payer).lamports && wordsFit sp.toNat fs then .ok (a, b, lam, sp, fs)
      else .error Err.insufficientFunds
    else .error h.errInit
def Bounded : Prop :=
  ∀ x : Query.Inputs ι, len.toNat ≤ x.ix.size → (guardedRead h.specs h.errAlias h.distinct h.read).bounded x
theorem bounded (hWf : ∀ p ∈ h.specs, p.2.WellFormed)
    (hRead : ∀ x, len.toNat ≤ x.ix.size →
      (∀ p ∈ h.specs, p.2.Sat x p.1) → (∀ p ∈ h.distinct, x.key p.1 ≠ x.key p.2) → h.read.bounded x) :
    h.Bounded := guardedRead_bounded h.specs h.errAlias h.distinct h.read hWf hRead
def stepAccts (c : Chain) (x : Query.Inputs ι) (slot : UInt64) : Pubkey → Option ChainAcct :=
  match h.eval x slot with
  | .error _ => c.accts
  | .ok (_, _, lam, space, fs) =>
    let rem := (c.acctOrEmpty (x.key h.payer)).lamports - lam
    stepPair (x.key h.payer) (x.key h.target) rem lam
      { c.acctOrEmpty (x.key h.payer) with lamports := rem }
      (mkCreatedAcct (x.key h.target) x.pid lam space fs) c.accts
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
theorem backward_ok (bound : h.Bounded) {x : Query.Inputs ι} {cur : Query.Cursor ι}
    {s w post : SvmState} {clock : SolanaM UInt64} {slot : UInt64}
    (packet : cur.ix.len.toNat = x.ix.size) (reads : len.toNat ≤ x.ix.size → Query.Decodes len.toNat x cur s)
    (time : clock s = .ok slot w) (hOk : h.run clock cur s = .ok () post) : h.PostSpec x slot cur w post := by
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
theorem init_once_rejects_live (bound : h.Bounded) {x : Query.Inputs ι} {cur : Query.Cursor ι}
    {s w post : SvmState} {clock : SolanaM UInt64} {slot : UInt64}
    (packet : cur.ix.len.toNat = x.ix.size) (reads : len.toNat ≤ x.ix.size → Query.Decodes len.toNat x cur s)
    (time : clock s = .ok slot w)
    (hDirty : w.readU64 (cur.slot h.target + ABI.accDataLenOffset) ≠ 0 ∨
      w.readU64 (cur.slot h.target + ABI.accLamportsOffset) ≠ 0) : h.run clock cur s ≠ .ok () post :=
  fun hOk => let ⟨_, _, _, hLenZ, hLamZ, _⟩ := h.backward_ok bound packet reads time hOk
    hDirty.elim (fun hl => hl hLenZ) (fun hl => hl hLamZ)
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
      obtain ⟨created, hCreate, hPost⟩ := by simpa [hC] using hRest
      obtain ⟨u, hHand, hSpec⟩ := createAccount_pda_spec env (hCpiEq a slot b cur ▸ hCreate)
      exact ⟨created, u, hHand, hSpec, hPost⟩
private theorem eval_bounds {x : Query.Inputs ι} {slot lam space : UInt64} {a : α} {b : β}
    {fs : Contract.Words} (hEv : h.eval x slot = .ok (a, b, lam, space, fs)) :
    (x.acct h.target).lamports = 0 ∧ lam ≤ (x.acct h.payer).lamports := by
  unfold eval at hEv
  cases hRC : evalReadCompute len h.specs h.errAlias h.distinct h.read h.compute x slot with
  | error _ => simp [hRC] at hEv
  | ok ab =>
    rw [hRC] at hEv
    dsimp only at hEv
    obtain ⟨hFresh, hEv⟩ := except_if_ok hEv
    obtain ⟨hFnd, hOk⟩ := except_if_ok hEv
    cases hOk
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hFresh hFnd
    exact ⟨hFresh.2, hFnd.1⟩
theorem stepAccts_target_created {c : Chain} {x : Query.Inputs ι} {slot lam space : UInt64}
    {a : α} {b : β} {fs : Contract.Words} (hEv : h.eval x slot = .ok (a, b, lam, space, fs)) (hNz : lam ≠ 0) :
    h.stepAccts c x slot (x.key h.target) = some (mkCreatedAcct (x.key h.target) x.pid lam space fs) := by
  simp [stepAccts, stepPair, hEv, hNz]
theorem lamports_conserved (c : Chain) (x : Query.Inputs ι) (slot : UInt64)
    (hAcctP : x.acct h.payer = c.acctOrEmpty (x.key h.payer))
    (hAcctT : x.acct h.target = c.acctOrEmpty (x.key h.target)) (hNe : x.key h.payer ≠ x.key h.target) :
    acctLamports (h.stepAccts c x slot) (x.key h.payer) + acctLamports (h.stepAccts c x slot) (x.key h.target) =
      acctLamports c.accts (x.key h.payer) + acctLamports c.accts (x.key h.target) := by
  unfold stepAccts
  cases hEv : h.eval x slot with
  | error _ => rfl
  | ok r =>
    obtain ⟨_, _, lam, space, fs⟩ := r
    obtain ⟨hTZ, hLe⟩ := h.eval_bounds hEv
    rw [hAcctT] at hTZ
    rw [hAcctP] at hLe
    dsimp only
    rw [acctLamports_pair_ite hNe ((c.acctOrEmpty (x.key h.payer)).lamports - lam) lam
        { c.acctOrEmpty (x.key h.payer) with lamports := (c.acctOrEmpty (x.key h.payer)).lamports - lam }
        (mkCreatedAcct (x.key h.target) x.pid lam space fs) rfl rfl c.accts,
      UInt64.toNat_sub_of_le _ _ hLe, ← acctLamports_acctOrEmpty, ← acctLamports_acctOrEmpty, hTZ]
    have := UInt64.le_iff_toNat_le.mp hLe
    have : (0 : UInt64).toNat = 0 := rfl
    omega
theorem nonTarget_unchanged (c : Chain) (x : Query.Inputs ι) (slot : UInt64) {k : Pubkey}
    (neP : k ≠ x.key h.payer) (neT : k ≠ x.key h.target) : h.stepAccts c x slot k = c.accts k := by
  cases hEv : h.eval x slot with | error _ => simp [stepAccts, hEv] | ok _ => simp [stepAccts, stepPair, hEv, neT, neP]
theorem protects {owner : Pubkey} (c : Chain) (x : Query.Inputs ι) (slot : UInt64)
    (other : x.pid ≠ owner) (hPayerOwn : (c.acctOrEmpty (x.key h.payer)).owner ≠ owner)
    (hAcctT : x.acct h.target = c.acctOrEmpty (x.key h.target))
    (live : ∀ r, c.accts (x.key h.target) = some r → r.lamports ≠ 0) :
    Contract.Protects owner c (h.stepAccts c x slot) := by
  unfold stepAccts
  cases hEv : h.eval x slot with
  | error _ => exact protects_refl owner c
  | ok r =>
    have hTZ := hAcctT ▸ (h.eval_bounds hEv).1
    exact pair_step_protects other hPayerOwn
      (fun old hC _ => absurd ((by simp [Chain.acctOrEmpty, hC] : (c.acctOrEmpty (x.key h.target)).lamports =
        old.lamports).symm.trans hTZ) (live old hC)) (fun _ hC => acctOrEmpty_owner_ne hPayerOwn hC)
end VerifiedCreateHandler
/-! ### 3. `VerifiedReallocHandler` (Bounded Resize Reflecting `tgtLen` + Lamport Move) -/
inductive LamportMove where
  | none | fundFromPayer (lamports : UInt64) | refundToPayer (lamports : UInt64)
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
/-- Funding from the payer checks the System program first. Another program in that slot would receive
    the payer's signature. -/
@[inline] def runMove (sys payer target : AccountView) : LamportMove → SolanaM Unit
  | .none => pure ()
  | .fundFromPayer lam => do
    CPI.checkSystemProg sys
    CPI.systemTransfer sys payer target lam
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
  SolanaM.require (wordsFit tgtLen.toNat (h.fields a slot b).words) Err.invalidRealloc
  runMove (p.slot h.system) (p.slot h.payer) (p.slot h.target) (h.move a slot b)
  rawStoreU64 (p.slot h.target + ABI.accDataLenOffset) tgtLen
  (h.fields a slot b).emit (dataPtr (p.slot h.target)) (pure ())
def Bounded : Prop :=
  ∀ x : Query.Inputs ι, len.toNat ≤ x.ix.size → (guardedRead h.specs h.errAlias h.distinct h.read).bounded x
theorem bounded (hWf : ∀ p ∈ h.specs, p.2.WellFormed)
    (hRead : ∀ x, len.toNat ≤ x.ix.size →
      (∀ p ∈ h.specs, p.2.Sat x p.1) → (∀ p ∈ h.distinct, x.key p.1 ≠ x.key p.2) → h.read.bounded x) :
    h.Bounded := guardedRead_bounded h.specs h.errAlias h.distinct h.read hWf hRead
/-- Whether `mv` may use `sysKey` as the System program. Only funding calls it. -/
private def moveProgramOk (sysKey : Pubkey) : LamportMove → Bool
  | .fundFromPayer _ => sysKey == systemProgId
  | _ => true
private def moveOkBool (pLam tLam : UInt64) : LamportMove → Bool
  | .none => true
  | .fundFromPayer lam => decide (lam ≤ pLam) && decide (tLam.toNat + lam.toNat < 2 ^ 64)
  | .refundToPayer lam => decide (lam ≤ tLam) && decide (pLam.toNat + lam.toNat < 2 ^ 64)
private def moveLamports (pLam tLam : UInt64) : LamportMove → UInt64 × UInt64
  | .none => (pLam, tLam)
  | .fundFromPayer lam => (pLam - lam, tLam + lam)
  | .refundToPayer lam => (pLam + lam, tLam - lam)
def eval (x : Query.Inputs ι) (slot : UInt64) :
    Except UInt64 (α × β × UInt64 × LamportMove × Contract.Words) :=
  match evalReadCompute len h.specs h.errAlias h.distinct h.read h.compute x slot with
  | .error e => .error e
  | .ok (a, b) =>
    let tgtLen := h.newLen a slot b
    let mv := h.move a slot b
    let fs := (h.fields a slot b).words
    if tgtLen.toNat ≤ (x.acct h.target).data.size + MAX_REALLOC_INCREASE.toNat && wordsFit tgtLen.toNat fs then
      if moveProgramOk (x.key h.system) mv then
        if moveOkBool (x.acct h.payer).lamports (x.acct h.target).lamports mv then .ok (a, b, tgtLen, mv, fs)
        else .error Err.insufficientFunds
      else .error Err.incorrectProgramId
    else .error Err.invalidRealloc
def stepAccts (c : Chain) (x : Query.Inputs ι) (slot : UInt64) : Pubkey → Option ChainAcct :=
  match h.eval x slot with
  | .error _ => c.accts
  | .ok (_, _, tgtLen, mv, fs) =>
    let t0 := c.acctOrEmpty (x.key h.target)
    let p0 := c.acctOrEmpty (x.key h.payer)
    let pair := moveLamports p0.lamports t0.lamports mv
    stepPair (x.key h.payer) (x.key h.target) pair.1 pair.2 { p0 with lamports := pair.1 }
      { t0 with lamports := pair.2, data := applyWordsBytes (resizeBytes t0.data tgtLen.toNat) fs } c.accts
def PostSpec (x : Query.Inputs ι) (slot : UInt64) (cur : Query.Cursor ι) (w post : SvmState) : Prop :=
  len.toNat ≤ x.ix.size ∧ (∀ q ∈ h.specs, q.2.Sat x q.1) ∧ (∀ q ∈ h.distinct, x.key q.1 ≠ x.key q.2) ∧
  match h.read.eval x with
  | .error _ => False
  | .ok a => match (h.compute a slot).eval with
    | .error _ => False
    | .ok b =>
      let oldLen := w.readU64 (cur.slot h.target + ABI.accDataLenOffset)
      oldLen.toNat + MAX_REALLOC_INCREASE.toNat < 2 ^ 64 ∧ h.newLen a slot b ≤ oldLen + MAX_REALLOC_INCREASE ∧
      Contract.Fits (h.newLen a slot b).toNat (h.fields a slot b).words ∧
      ∃ moved, runMove (cur.slot h.system) (cur.slot h.payer) (cur.slot h.target) (h.move a slot b) w = .ok () moved ∧
        post = Contract.writeWords (dataPtr (cur.slot h.target))
          (moved.writeU64 (cur.slot h.target + ABI.accDataLenOffset) (h.newLen a slot b)) (h.fields a slot b).words
theorem backward_ok (bound : h.Bounded) {x : Query.Inputs ι} {cur : Query.Cursor ι}
    {s w post : SvmState} {clock : SolanaM UInt64} {slot : UInt64}
    (packet : cur.ix.len.toNat = x.ix.size) (reads : len.toNat ≤ x.ix.size → Query.Decodes len.toNat x cur s)
    (time : clock s = .ok slot w) (hOk : h.run clock cur s = .ok () post) : h.PostSpec x slot cur w post := by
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
      obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp hAdd
      obtain ⟨hCapB, hRest⟩ := bind_require_ok hRest
      obtain ⟨hFitB, hRest⟩ := bind_require_ok hRest
      obtain ⟨_, moved, hMv, hRest⟩ := (bind_ok_iff ..).mp hRest
      simp only [rawStoreU64] at hRest
      rw [congrFun ((h.fields a slot b).valid (dataPtr (cur.slot h.target)) (pure ()))
        (moved.writeU64 (cur.slot h.target + ABI.accDataLenOffset) (h.newLen a slot b))] at hRest
      obtain ⟨_, hPostEq⟩ := (pure_ok_iff ..).mp (wordStores_ok_tail hRest)
      exact ⟨(u64_add_ge_self_iff ..).mp (of_decide_eq_true hNwB), of_decide_eq_true hCapB,
        (wordsFit_eq_true_iff ..).mp hFitB, moved, hMv, hPostEq⟩
private theorem eval_move_bounds {x : Query.Inputs ι} {slot tgtLen : UInt64} {a : α} {b : β}
    {mv : LamportMove} {fs : Contract.Words} (hEv : h.eval x slot = .ok (a, b, tgtLen, mv, fs)) :
    moveOkBool (x.acct h.payer).lamports (x.acct h.target).lamports mv = true := by
  unfold eval at hEv
  cases hRC : evalReadCompute len h.specs h.errAlias h.distinct h.read h.compute x slot with
  | error _ => simp [hRC] at hEv
  | ok ab =>
    rw [hRC] at hEv
    dsimp only at hEv
    obtain ⟨_, hEv⟩ := except_if_ok hEv
    obtain ⟨_, hEv⟩ := except_if_ok hEv
    obtain ⟨hOk, hEq⟩ := except_if_ok hEv
    cases hEq
    exact hOk
/-- When the model accepts a funding move, the System slot holds the real System program. -/
theorem eval_ok_program {x : Query.Inputs ι} {slot tgtLen : UInt64} {a : α} {b : β} {mv : LamportMove}
    {fs : Contract.Words} {lam : UInt64} (hEv : h.eval x slot = .ok (a, b, tgtLen, mv, fs))
    (hL : mv = .fundFromPayer lam) : x.key h.system = systemProgId := by
  unfold eval at hEv
  cases hRC : evalReadCompute len h.specs h.errAlias h.distinct h.read h.compute x slot with
  | error _ => simp [hRC] at hEv
  | ok ab =>
    rw [hRC] at hEv
    dsimp only at hEv
    obtain ⟨_, hEv⟩ := except_if_ok hEv
    obtain ⟨hP, hEv⟩ := except_if_ok hEv
    obtain ⟨_, hEq⟩ := except_if_ok hEv
    cases hEq
    rw [hL] at hP
    exact eq_of_beq hP
/-- A successful funding move called the real System program. -/
theorem runMove_fund_ok {sys payer target : AccountView} {lam : UInt64} {s t : SvmState}
    (hOk : runMove sys payer target (.fundFromPayer lam) s = .ok () t) :
    readPubkey s (AccountView.keyPtr sys) = systemProgId ∧ CPI.systemTransfer sys payer target lam s = .ok () t :=
  SymExec.step_checkSystemProg hOk
theorem stepAccts_target_size {c : Chain} {x : Query.Inputs ι} {slot tgtLen : UInt64}
    {a : α} {b : β} {mv : LamportMove} {fs : Contract.Words}
    (hEv : h.eval x slot = .ok (a, b, tgtLen, mv, fs))
    (hLive : (moveLamports (c.acctOrEmpty (x.key h.payer)).lamports
      (c.acctOrEmpty (x.key h.target)).lamports mv).2 ≠ 0) :
    ∃ acct, h.stepAccts c x slot (x.key h.target) = some acct ∧ acct.data.size = tgtLen.toNat :=
  ⟨{ c.acctOrEmpty (x.key h.target) with
      lamports := (moveLamports (c.acctOrEmpty (x.key h.payer)).lamports
        (c.acctOrEmpty (x.key h.target)).lamports mv).2,
      data := applyWordsBytes (resizeBytes (c.acctOrEmpty (x.key h.target)).data tgtLen.toNat) fs },
    by simp [stepAccts, stepPair, hEv, hLive], by simp⟩
theorem lamports_conserved (c : Chain) (x : Query.Inputs ι) (slot : UInt64)
    (hAcctP : x.acct h.payer = c.acctOrEmpty (x.key h.payer))
    (hAcctT : x.acct h.target = c.acctOrEmpty (x.key h.target)) (hNe : x.key h.payer ≠ x.key h.target) :
    acctLamports (h.stepAccts c x slot) (x.key h.payer) + acctLamports (h.stepAccts c x slot) (x.key h.target) =
      acctLamports c.accts (x.key h.payer) + acctLamports c.accts (x.key h.target) := by
  unfold stepAccts
  cases hEv : h.eval x slot with
  | error _ => rfl
  | ok r =>
    obtain ⟨_, _, tgtLen, mv, fs⟩ := r
    have hB := h.eval_move_bounds hEv
    rw [hAcctP, hAcctT] at hB
    let t0 := c.acctOrEmpty (x.key h.target)
    let p0 := c.acctOrEmpty (x.key h.payer)
    let pair := moveLamports p0.lamports t0.lamports mv
    dsimp only
    rw [acctLamports_pair_ite hNe pair.1 pair.2 { p0 with lamports := pair.1 }
        { t0 with lamports := pair.2, data := applyWordsBytes (resizeBytes t0.data tgtLen.toNat) fs }
        rfl rfl c.accts, ← acctLamports_acctOrEmpty, ← acctLamports_acctOrEmpty]
    cases mv with
    | none => rfl
    | fundFromPayer lam =>
      simp only [moveOkBool, Bool.and_eq_true, decide_eq_true_eq] at hB
      dsimp only [pair, moveLamports, p0, t0]
      simp only [UInt64.toNat_sub_of_le _ _ hB.1, UInt64.toNat_add, Nat.mod_eq_of_lt hB.2]
      have := UInt64.le_iff_toNat_le.mp hB.1
      omega
    | refundToPayer lam =>
      simp only [moveOkBool, Bool.and_eq_true, decide_eq_true_eq] at hB
      dsimp only [pair, moveLamports, p0, t0]
      simp only [UInt64.toNat_add, Nat.mod_eq_of_lt hB.2, UInt64.toNat_sub_of_le _ _ hB.1]
      have := UInt64.le_iff_toNat_le.mp hB.1
      omega
theorem nonTarget_unchanged (c : Chain) (x : Query.Inputs ι) (slot : UInt64) {k : Pubkey}
    (neP : k ≠ x.key h.payer) (neT : k ≠ x.key h.target) : h.stepAccts c x slot k = c.accts k := by
  cases hEv : h.eval x slot with | error _ => simp [stepAccts, hEv] | ok _ => simp [stepAccts, stepPair, hEv, neT, neP]
theorem protects {owner : Pubkey} (c : Chain) (x : Query.Inputs ι) (slot : UInt64)
    (hTargetOwn : (c.acctOrEmpty (x.key h.target)).owner ≠ owner)
    (hPayerOwn : (c.acctOrEmpty (x.key h.payer)).owner ≠ owner) :
    Contract.Protects owner c (h.stepAccts c x slot) := by
  unfold stepAccts
  cases h.eval x slot with
  | error _ => exact protects_refl owner c
  | ok _ =>
    exact pair_step_protects hTargetOwn hPayerOwn
      (fun _ hC => acctOrEmpty_owner_ne hTargetOwn hC) (fun _ hC => acctOrEmpty_owner_ne hPayerOwn hC)
end VerifiedReallocHandler
/-! ### 4. `CloseWithTombstone` (Permanent Final-Write Tombstone over `VerifiedCloseHandler`) -/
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
    fun a slot b => writesSnoc (h.clearFields a slot b) h.tombstoneOff h.tombstone, h.event⟩
@[inline] def run (clock : SolanaM UInt64) (p : Query.Cursor ι) : SolanaM Unit := h.toCloseHandler.run clock p
def eval (x : Query.Inputs ι) (slot : UInt64) : Except UInt64 Contract.Words := h.toCloseHandler.eval x slot
def model (x : Query.Inputs ι) (slot : UInt64) : Contract := h.toCloseHandler.model x slot
theorem tombstone_last {x : Query.Inputs ι} {slot : UInt64} {fs : Contract.Words}
    (hEv : h.eval x slot = .ok fs) : ∃ init, fs = init ++ [(h.tombstoneOff, h.tombstone)] ∧ h.tombstone ≠ 0 :=
  let ⟨_, _, a, _, b, _, hFs⟩ := (Query.Close.eval_ok ..).mp hEv
  ⟨(h.clearFields a slot b).words, hFs.symm, h.tombstone_ne⟩
theorem tombstone_final_mem (w : SvmState) (target : AccountView) (a : α) (slot : UInt64) (b : β) :
    (Contract.writeWords (dataPtr target) w
      (writesSnoc (h.clearFields a slot b) h.tombstoneOff h.tombstone).words).readU64
      (dataPtr target + h.tombstoneOff) = h.tombstone ∧ h.tombstone ≠ 0 := by
  refine ⟨?_, h.tombstone_ne⟩
  dsimp only [writesSnoc]
  have hApp : ∀ (fs : Contract.Words) (st : SvmState),
      Contract.writeWords (dataPtr target) st (fs ++ [(h.tombstoneOff, h.tombstone)]) =
      (Contract.writeWords (dataPtr target) st fs).writeU64 (dataPtr target + h.tombstoneOff) h.tombstone := by
    intro fs st
    induction fs generalizing st with
    | nil => rfl | cons p _ ih => exact ih (st.writeU64 (dataPtr target + p.1) p.2)
  rw [hApp]
  exact SvmState.readU64_writeU64_same _ _ _
theorem tombstone_final_data {c : Chain} {x : Query.Inputs ι} {slot : UInt64} {fs : Contract.Words} {j : Nat}
    (hEv : h.eval x slot = .ok fs) (hj : j < 8)
    (hFit : h.tombstoneOff.toNat + 8 ≤ (c.acctOrEmpty (x.key h.target)).data.size) :
    byteArrayRead (((h.model x slot).apply c.acctOrEmpty (x.key h.target)).data) (h.tombstoneOff.toNat + j) =
      (u64ToLeBytes h.tombstone)[j]'hj ∧ h.tombstone ≠ 0 := by
  obtain ⟨init, rfl, hNz⟩ := h.tombstone_last hEv
  refine ⟨?_, hNz⟩
  unfold model VerifiedCloseHandler.model Query.Close.model
  rw [show h.toCloseHandler.toClose.eval x slot = .ok (init ++ [(h.tombstoneOff, h.tombstone)]) from hEv]
  simp only [Query.Close.contract, Contract.apply, toCloseHandler, VerifiedCloseHandler.toClose, ↓reduceIte,
    contract_words_apply_data]
  exact applyWordsBytes_snoc_byte hj hFit

/-- Combined single-step `model`/`Outcome` theorem for `CloseWithTombstone`:
    1. **Single-step pre-reap state (`h.model.apply`):** `target` keeps its program `owner`,
       `data.size`, `lamports = 0`, AND has `h.tombstone ≠ 0` written at `h.tombstoneOff`
       (the pre-reap state exposed to subsequent instructions inside a multi-instruction tx,
       see `CloseRevivalTest.tombstone_blocks_sameTx_reaccept` for full multi-ix trace rejection).
    2. **End-of-transaction single-instruction `Outcome` (`Contract.commit`):** when no subsequent
       same-tx instruction refunds `target`, `target` is reaped to `none` and `dest` receives
       `dest.lamports + target.lamports`. -/
theorem midTx_tombstone_and_endOfTx_reclaimed {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {ok : Bool} {result : Pubkey → Option ChainAcct} {fs : Contract.Words}
    (safe : h.toCloseHandler.toClose.Safe) (index : ι → Fin ms.length) (slot : UInt64)
    (hEv : h.eval (Query.inputs c ms sg ix pid index) slot = .ok fs)
    (hDestLive : (c.acctOrEmpty ((Query.inputs c ms sg ix pid index).key h.dest)).lamports +
      (c.acctOrEmpty ((Query.inputs c ms sg ix pid index).key h.target)).lamports ≠ 0)
    (hFit : h.tombstoneOff.toNat + 8 ≤ (c.acctOrEmpty ((Query.inputs c ms sg ix pid index).key h.target)).data.size)
    (step : (h.model (Query.inputs c ms sg ix pid index) slot).Outcome (fun _ _ => False)
      ⟨pid, ms, sg⟩ c ok result) :
    let x := Query.inputs c ms sg ix pid index
    let preReap := (h.model x slot).apply c.acctOrEmpty (x.key h.target)
    preReap.owner = (x.acct h.target).owner ∧
    preReap.lamports = 0 ∧
    preReap.data.size = (x.acct h.target).data.size ∧
    (∀ (j : Nat) (hj : j < 8),
      byteArrayRead preReap.data (h.tombstoneOff.toNat + j) = (u64ToLeBytes h.tombstone)[j]'hj) ∧
    h.tombstone ≠ 0 ∧
    ok = true ∧
    result (x.key h.target) = none ∧
    result (x.key h.dest) = some
      { x.acct h.dest with lamports := (x.acct h.dest).lamports + (x.acct h.target).lamports } := by
  have hMid := h.toCloseHandler.midTx_preserved index slot hEv
  have hEnd := h.toCloseHandler.outcome_reclaimed safe index slot hEv hDestLive step
  exact ⟨hMid.1, hMid.2.1, hMid.2.2.1,
    fun j hj => (h.tombstone_final_data hEv hj hFit).1, h.tombstone_ne,
    hEnd.1, hEnd.2.1, hEnd.2.2.1⟩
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
    cases hOk : ok with
    | false => rw [show result = c.accts by simpa [Query.Close.contract, hOk] using step.2]
    | true => exact Bool.noConfusion ((show (Contract.require false).Outcome pda s c true result by
        simpa [Query.Close.contract, hOk] using step).1.mp rfl)
  | ok fs =>
    rw [hEv] at step
    have hNw : (c.acctOrEmpty (x.key h.dest)).lamports.toNat + (c.acctOrEmpty (x.key h.target)).lamports.toNat <
        2 ^ 64 := by simpa [toCloseHandler, VerifiedCloseHandler.toClose, hAcctT, hAcctD] using
          ((Query.Close.eval_ok ..).mp hEv).2.1
    exact words_transfer_lamports_conserved hNe hWrT hWrD (UInt64.le_refl _) hNw
      (by simpa [Query.Close.contract, toCloseHandler, VerifiedCloseHandler.toClose, hAcctT] using step)
theorem nonTarget_unchanged {c : Chain} {s : Scope} {pda : Pubkey → Pubkey → Prop}
    {ok : Bool} {result : Pubkey → Option ChainAcct} {k : Pubkey} (x : Query.Inputs ι) (slot : UInt64)
    (step : (h.model x slot).Outcome pda s c ok result) (neT : k ≠ x.key h.target)
    (neD : k ≠ x.key h.dest) (live : ∀ r, c.accts k = some r → r.lamports ≠ 0) :
    result k = c.accts k := h.toCloseHandler.nonTarget_unchanged x slot step neT neD live
theorem protects {c : Chain} {s : Scope} {pda : Pubkey → Pubkey → Prop}
    {ok : Bool} {result : Pubkey → Option ChainAcct} {owner : Pubkey} (x : Query.Inputs ι) (slot : UInt64)
    (step : (h.model x slot).Outcome pda s c ok result) (other : s.program ≠ owner)
    (live : ∀ k, metaIsWritable s.metas k = true → ∀ r, c.accts k = some r → r.lamports ≠ 0) :
    Contract.Protects owner c result := h.toCloseHandler.protects x slot step other live
end CloseWithTombstone
end LeanSVM.Verify.DslLifecycle
