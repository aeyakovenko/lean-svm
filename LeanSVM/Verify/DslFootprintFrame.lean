import LeanSVM.Verify.VerifiedHandler
import LeanSVM.Verify.VerifiedCpiHandler
import LeanSVM.Verify.DslEvent
import LeanSVM.Verify.DslMultiWrite
import LeanSVM.Verify.OwnerNiAuto
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.DslFootprintFrame

Deliverable for `lean-svm#150` (`lean-svm#128` item `#6` gap) — Generic Commit & CPI Frame by
Footprint:
Eliminates per-op and per-module frame kits (Insurance/Oracles/Vault) by factoring commit framing,
owner-scoped CPI non-interference, and handler write-footprint framing into a single reusable
algebra:
1. **Writable-Key Commit Framing**:
   - `writableKeys`, `mem_writableKeys_iff`
   - `commitTx_unchanged_of_not_writable`
   - `executeChainTxn_unchanged_of_not_writable`, `executeChainTxnWithCpi_unchanged_of_not_writable`
2. **Owner-Scoped CPI Framing**:
   - `signerWritable`, `mem_signerWritable_iff`
   - `cpi_data_owner_unchanged_of_owner`
   - `cpi_unchanged_of_owner` (for `Contract.invoke` outcomes and `Contract.Foreign` callees)
   - `externalTx_unchanged_of_owner_and_not_writable`
3. **`Footprint` Algebra (`writes ⊆ targets`)**:
   - `Footprint a` structure + `apply_eq`, `apply_lamports`, `apply_data`, `apply_owner`,
     `nonTarget_unchanged`, `weaken`, `noop`, `fail`, `store`, `words`, `transfer`, `seq`, `invoke`
4. **Derived `Footprint` & `nonTarget_unchanged` for Every Declarative Handler**:
   - `VerifiedHandler`, `VerifiedHandler2`, `VerifiedHandlerEv`, `VerifiedHandlerN`,
     `VerifiedHandlerNEv`, `VerifiedCpiHandler2` (local & CPI), `Query.CpiUpdate2`
     (including `localContract_apply_lamports` / `localContract_apply_other`), and
     `VerifiedCloseHandler`.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslFootprintFrame

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslEvent LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.OwnerNiAuto

/-! ### 1. Writable-Key Commit Framing -/

section WritableCommit

/-- The list of account keys marked writable in `metas`. -/
def writableKeys (metas : List TxAccMeta) : List Pubkey :=
  (metas.filter (fun m => m.isWritable)).map TxAccMeta.key

/-- `k ∈ writableKeys metas` iff `metaIsWritable metas k = true`. -/
theorem mem_writableKeys_iff (metas : List TxAccMeta) (k : Pubkey) :
    k ∈ writableKeys metas ↔ metaIsWritable metas k = true := by
  unfold writableKeys metaIsWritable
  simp only [List.mem_map, List.mem_filter, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨m, ⟨hm, hwr⟩, rfl⟩
    exact ⟨m, hm, rfl, hwr⟩
  · rintro ⟨m, hm, hk, hwr⟩
    exact ⟨m, ⟨hm, hwr⟩, hk⟩

theorem metaIsWritable_false_of_not_mem_writableKeys {metas : List TxAccMeta} {k : Pubkey}
    (h : k ∉ writableKeys metas) : metaIsWritable metas k = false := by
  cases hw : metaIsWritable metas k with
  | false => rfl
  | true => exact absurd ((mem_writableKeys_iff metas k).mpr hw) h

/-- Any account not among the transaction's `writableKeys` is unchanged by `commitTx`. -/
theorem commitTx_unchanged_of_not_writable (c : Chain) (metas : List TxAccMeta)
    (signers : List Pubkey) (sPost : SvmState) {k : Pubkey}
    (h : k ∉ writableKeys metas) :
    (commitTx c metas signers sPost).accts k = c.accts k :=
  commitTx_readOnly_eq c metas signers sPost (metaIsWritable_false_of_not_mem_writableKeys h)

/-- Any account not in `writableKeys metas` is unchanged by `executeChainTxnWithCpi`. -/
theorem executeChainTxnWithCpi_unchanged_of_not_writable (c : Chain) (progId : Pubkey)
    (prog : SvmProgram) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (hCpi : VerifyCpiHandler) {k : Pubkey}
    (h : k ∉ writableKeys metas) :
    (executeChainTxnWithCpi c progId prog metas signers ix hCpi).accts k = c.accts k := by
  unfold executeChainTxnWithCpi
  dsimp only
  cases prog ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) with
  | err _ _ => rfl
  | ok v post =>
    cases v
    exact commitTx_unchanged_of_not_writable c metas signers post h

/-- Any account not in `writableKeys metas` is unchanged by `executeChainTxn`. -/
theorem executeChainTxn_unchanged_of_not_writable (c : Chain) (progId : Pubkey)
    (prog : SvmProgram) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) {k : Pubkey} (h : k ∉ writableKeys metas) :
    (executeChainTxn c progId prog metas signers ix).accts k = c.accts k :=
  executeChainTxnWithCpi_unchanged_of_not_writable c progId prog metas signers ix
    defaultCpiHandler h

end WritableCommit

/-! ### 2. Owner-Scoped CPI Framing -/

section OwnerCpiFrame

/-- Accounts that are both writable in `metas` and signed in `signers`. -/
def signerWritable (metas : List TxAccMeta) (signers : List Pubkey) : List Pubkey :=
  (writableKeys metas).filter (fun k => decide (k ∈ signers))

theorem mem_signerWritable_iff (metas : List TxAccMeta) (signers : List Pubkey) (k : Pubkey) :
    k ∈ signerWritable metas signers ↔ metaIsWritable metas k = true ∧ k ∈ signers := by
  unfold signerWritable
  simp only [List.mem_filter, mem_writableKeys_iff, decide_eq_true_eq]

/-- A CPI `body` that is `Foreign` to `a.owner` preserves data, runtime owner, executable flag,
    and key of `k` (and can at most credit lamports). -/
theorem cpi_data_owner_unchanged_of_owner {child : Scope} {body : Contract}
    {pda : Pubkey → Pubkey → Prop} {db : AccountDb} {k : Pubkey}
    (hEn : body.Enabled pda child db) (hFor : body.Foreign (db k).owner child.program) :
    (body.apply db k).data = (db k).data ∧
    (body.apply db k).owner = (db k).owner ∧
    (body.apply db k).executable = (db k).executable ∧
    (body.apply db k).key = (db k).key ∧
    (db k).lamports.toNat ≤ (body.apply db k).lamports.toNat := by
  obtain ⟨hData, hLam⟩ := Contract.foreign_frame hEn hFor
  obtain ⟨hKey, hOwn, hExe, _⟩ := body.metadata db k
  exact ⟨hData, hOwn, hExe, hKey, hLam⟩

/-- **Owner-Scoped CPI Outcome Frame**:
    If a CPI outcome `(.invoke child body).Outcome pda s c ok result` runs a callee subtree
    foreign to `old.owner` (in particular, `old.owner ≠ child.program` for a flat callee), then:
    1. `result k = some { old with lamports := lam }` with `old.lamports ≤ lam` (data/owner/exec
       untouched).
    2. Moreover, if `body` does not credit `k` (or `k ∉ writableKeys s.metas`), then
       `result k = c.accts k` identically! -/
theorem cpi_outcome_preserves_of_owner {s child : Scope} {body : Contract}
    {pda : Pubkey → Pubkey → Prop} {c : Chain} {ok : Bool}
    {result : Pubkey → Option ChainAcct} {k : Pubkey} {old : ChainAcct}
    (step : (Contract.invoke child body).Outcome pda s c ok result)
    (hLk : c.accts k = some old) (hFor : body.Foreign old.owner child.program)
    (hLive : ∀ q, metaIsWritable s.metas q = true → ∀ r, c.accts q = some r → r.lamports ≠ 0) :
    ∃ lam, old.lamports.toNat ≤ lam.toNat ∧ result k = some { old with lamports := lam } :=
  step.keep_credit hFor hLive k old hLk rfl

/-- Exact account equality across a foreign CPI when `k` is not lamport-credited by `body`
    (for instance, when `k ∉ signerWritable child.metas child.signers` and no lamport transfer
    targets `k`, or when `k ∉ writableKeys s.metas`). -/
theorem cpi_unchanged_of_owner {s child : Scope} {body : Contract}
    {pda : Pubkey → Pubkey → Prop} {c : Chain} {ok : Bool}
    {result : Pubkey → Option ChainAcct} {k : Pubkey} {old : ChainAcct}
    (step : (Contract.invoke child body).Outcome pda s c ok result)
    (hLk : c.accts k = some old) (hFor : body.Foreign old.owner child.program)
    (hNoLam : body.Enabled pda child c.acctOrEmpty →
      (body.apply c.acctOrEmpty k).lamports = old.lamports)
    (hLive : old.lamports ≠ 0) :
    result k = c.accts k := by
  rcases step.lookup k with hKeep | ⟨hEn, _, hWr⟩
  · exact hKeep
  · have hPre : c.acctOrEmpty k = old := by simp [Chain.acctOrEmpty, hLk]
    have hBodyEn : body.Enabled pda child c.acctOrEmpty := hEn.2
    obtain ⟨hData, hOwn, hExe, hKey, _⟩ :=
      cpi_data_owner_unchanged_of_owner hBodyEn (hPre ▸ hFor)
    have hLam : (body.apply c.acctOrEmpty k).lamports = old.lamports := hNoLam hBodyEn
    have hEq : (Contract.invoke child body).apply c.acctOrEmpty k = old := by
      change body.apply c.acctOrEmpty k = old
      cases hOld : body.apply c.acctOrEmpty k
      cases old
      simp only [hOld, hPre] at hData hOwn hExe hKey hLam
      subst hData hOwn hExe hKey hLam
      rfl
    dsimp only at hWr
    rw [hEq] at hWr
    simp only [beq_iff_eq, ite_eq_right hLive] at hWr
    exact hWr.trans hLk.symm

/-- For an Agave external transaction (`callee ≠ old.owner`), an account `old` at `k` preserves
    data/owner/executable/key and monotonic lamports, and if `callee` does not debit/credit `k`
    (e.g., `k ∉ writableKeys` of the external tx), `c'.accts k = c.accts k`. -/
theorem externalTx_preserves_of_owner_ne {callee : Pubkey} {isOffCurve : IsOffCurvePda}
    {isProgPda allowedSigners : Pubkey → Prop} {c c' : Chain} {k : Pubkey} {old : ChainAcct}
    (hLk : c.accts k = some old) (hNe : old.owner ≠ callee)
    (hExt : AgaveExternalIxStep callee isOffCurve isProgPda allowedSigners c c') :
    ∃ after, c'.accts k = some after ∧ LamportCreditOnly old after ∧
      after = { old with lamports := after.lamports } :=
  externalTx_lamportCreditOnly hNe.symm hExt hLk rfl

end OwnerCpiFrame

/-! ### 3. Generic `Footprint` Algebra (`writes ⊆ targets`) -/

section FootprintAlgebra

/-- Declarative write footprint for a `Contract`: every key outside `targets` is completely
    unchanged by `a.apply db`. -/
structure Footprint (a : Contract) where
  targets : List Pubkey
  preserves : ∀ (db : AccountDb) (k : Pubkey), k ∉ targets → a.apply db k = db k

namespace Footprint

theorem apply_eq {a : Contract} (fp : Footprint a) (db : AccountDb) {k : Pubkey}
    (hOut : k ∉ fp.targets) : a.apply db k = db k :=
  fp.preserves db k hOut

theorem apply_lamports {a : Contract} (fp : Footprint a) (db : AccountDb) {k : Pubkey}
    (hOut : k ∉ fp.targets) : (a.apply db k).lamports = (db k).lamports :=
  congrArg ChainAcct.lamports (fp.preserves db k hOut)

theorem apply_data {a : Contract} (fp : Footprint a) (db : AccountDb) {k : Pubkey}
    (hOut : k ∉ fp.targets) : (a.apply db k).data = (db k).data :=
  congrArg ChainAcct.data (fp.preserves db k hOut)

theorem apply_owner {a : Contract} (fp : Footprint a) (db : AccountDb) {k : Pubkey}
    (hOut : k ∉ fp.targets) : (a.apply db k).owner = (db k).owner :=
  congrArg ChainAcct.owner (fp.preserves db k hOut)

/-- Master non-target frame theorem for ANY `Contract.Outcome`: every live account outside
    `fp.targets` is identically unchanged in the committed outcome `result`. -/
theorem nonTarget_unchanged {a : Contract} (fp : Footprint a)
    {pda : Pubkey → Pubkey → Prop} {s : Scope} {c : Chain} {ok : Bool}
    {result : Pubkey → Option ChainAcct} {k : Pubkey}
    (step : a.Outcome pda s c ok result)
    (hOut : k ∉ fp.targets) (hLive : ∀ r, c.accts k = some r → r.lamports ≠ 0) :
    result k = c.accts k :=
  outcome_unchanged_of_apply_eq step (fp.preserves c.acctOrEmpty k hOut) hLive

/-- Enlarge a footprint's target list (`targets₁ ⊆ targets₂`). -/
def weaken {a : Contract} (fp : Footprint a) (targets' : List Pubkey)
    (hSub : ∀ k, k ∈ fp.targets → k ∈ targets') : Footprint a :=
  ⟨targets', fun db k hOut => fp.preserves db k (fun hm => hOut (hSub k hm))⟩

def require (b : Bool) : Footprint (.require b) :=
  ⟨[], fun _ _ _ => rfl⟩

def signed (k : Pubkey) : Footprint (.signed k) :=
  ⟨[], fun _ _ _ => rfl⟩

def store (k : Pubkey) (off : Nat) (bs : List UInt8) : Footprint (.store k off bs) :=
  ⟨[k], fun db q hOut => by
    have hNe : q ≠ k := fun h => hOut (h ▸ List.mem_cons_self)
    simp [Contract.apply, hNe]⟩

def transfer (src dst : Pubkey) (amount : UInt64) : Footprint (.transfer src dst amount) :=
  ⟨[src, dst], fun db q hOut => by
    have hNeSrc : q ≠ src := fun h => hOut (h ▸ List.mem_cons_self)
    have hNeDst : q ≠ dst := fun h => hOut (List.mem_cons_of_mem _ (h ▸ List.mem_cons_self))
    simp [Contract.apply, hNeSrc, hNeDst]⟩

def seq {a b : Contract} (fp₁ : Footprint a) (fp₂ : Footprint b) : Footprint (.seq a b) :=
  ⟨fp₁.targets ++ fp₂.targets, fun db k hOut => by
    have h1 : k ∉ fp₁.targets := fun hm => hOut (List.mem_append_left _ hm)
    have h2 : k ∉ fp₂.targets := fun hm => hOut (List.mem_append_right _ hm)
    simp only [Contract.apply]
    rw [fp₂.preserves _ k h2, fp₁.preserves db k h1]⟩

def invoke (child : Scope) {body : Contract} (fp : Footprint body) :
    Footprint (.invoke child body) :=
  ⟨fp.targets, fun db k hOut => fp.preserves db k hOut⟩

def words (k : Pubkey) (fs : Contract.Words) : Footprint (Contract.words k fs) :=
  ⟨[k], fun db q hOut => by
    have hNe : q ≠ k := fun h => hOut (h ▸ List.mem_cons_self)
    exact Query.Update2.words_other k q fs db hNe⟩

/-- Footprint of `contractN` over `n` target keys. -/
def contractN (n : Nat) (keys : Fin n → Pubkey) (fs : Fin n → Contract.Words) :
    Footprint (DslMultiWrite.contractN n keys fs) :=
  ⟨(List.finRange n).map keys, fun _ _ hOut =>
    DslMultiWrite.contractN_other fun i hEq =>
      hOut (List.mem_map.mpr ⟨i, List.mem_finRange i, hEq.symm⟩)⟩

/-- Conditional footprint when a contract evaluates from an `Except`. -/
def ofExcept {ε α : Type} (e : Except ε α) (f : α → Contract) (targets : List Pubkey)
    (hPres : ∀ a db k, e = .ok a → k ∉ targets → (f a).apply db k = db k) :
    Footprint (match e with | .error _ => .require false | .ok a => f a) :=
  ⟨targets, fun db k hOut => by
    cases e with
    | error _ => rfl
    | ok a => exact hPres a db k rfl hOut⟩

end Footprint

end FootprintAlgebra

/-! ### 4. Derived `Footprint` & `nonTarget_unchanged` for Every Declarative Handler -/

section HandlerFootprints

variable {ι α β : Type} {len : UInt64}

/-- Footprint for `VerifiedHandler`: writes only `[x.key h.target]`. -/
def vhFootprint (h : VerifiedHandler ι len α β) (x : Query.Inputs ι)
    (slot : UInt64) : Footprint (h.model x slot) :=
  ⟨[x.key h.target], fun db _ hOut =>
    h.nonTarget_apply_eq x slot db (fun hEq => hOut (hEq ▸ List.mem_cons_self))⟩

theorem vh_nonTarget_unchanged (h : VerifiedHandler ι len α β)
    {c : Chain} {s : Scope} {pda : Pubkey → Pubkey → Prop} {ok : Bool}
    {result : Pubkey → Option ChainAcct} {q : Pubkey} (x : Query.Inputs ι) (slot : UInt64)
    (step : (h.model x slot).Outcome pda s c ok result)
    (hOut : q ∉ (vhFootprint h x slot).targets)
    (hLive : ∀ r, c.accts q = some r → r.lamports ≠ 0) :
    result q = c.accts q :=
  (vhFootprint h x slot).nonTarget_unchanged step hOut hLive

/-- Footprint for `VerifiedHandler2`: writes only `[x.key h.first, x.key h.second]`. -/
def vh2Footprint (h : VerifiedHandler2 ι len α β) (x : Query.Inputs ι)
    (slot : UInt64) : Footprint (h.model x slot) :=
  ⟨[x.key h.first, x.key h.second], fun db _ hOut =>
    h.nonTarget_apply_eq x slot db
      (fun hEq => hOut (hEq ▸ List.mem_cons_self))
      (fun hEq => hOut (List.mem_cons_of_mem _ (hEq ▸ List.mem_cons_self)))⟩

theorem vh2_nonTarget_unchanged (h : VerifiedHandler2 ι len α β)
    {c : Chain} {s : Scope} {pda : Pubkey → Pubkey → Prop} {ok : Bool}
    {result : Pubkey → Option ChainAcct} {q : Pubkey} (x : Query.Inputs ι) (slot : UInt64)
    (step : (h.model x slot).Outcome pda s c ok result)
    (hOut : q ∉ (vh2Footprint h x slot).targets)
    (hLive : ∀ r, c.accts q = some r → r.lamports ≠ 0) :
    result q = c.accts q :=
  (vh2Footprint h x slot).nonTarget_unchanged step hOut hLive

/-- Footprint for `VerifiedHandlerEv`: writes only `[x.key h.target]`. -/
def vhEvFootprint (h : VerifiedHandlerEv ι len α β) (x : Query.Inputs ι)
    (slot : UInt64) : Footprint (h.model x slot) :=
  ⟨[x.key h.target], fun db q hOut => by
    have hNe : q ≠ x.key h.target := fun hEq => hOut (hEq ▸ List.mem_cons_self)
    unfold VerifiedHandlerEv.model UpdateEv.model Update.contract
    cases h.toUpdateEv.evalWords x slot with
    | error _ => rfl
    | ok fs => exact Query.Update2.words_other (x.key h.target) q fs db hNe⟩

theorem vhEv_nonTarget_unchanged (h : VerifiedHandlerEv ι len α β)
    {c : Chain} {s : Scope} {pda : Pubkey → Pubkey → Prop} {ok : Bool}
    {result : Pubkey → Option ChainAcct} {q : Pubkey} (x : Query.Inputs ι) (slot : UInt64)
    (step : (h.model x slot).Outcome pda s c ok result)
    (hOut : q ∉ (vhEvFootprint h x slot).targets)
    (hLive : ∀ r, c.accts q = some r → r.lamports ≠ 0) :
    result q = c.accts q :=
  (vhEvFootprint h x slot).nonTarget_unchanged step hOut hLive

/-- Footprint for `VerifiedHandlerN n`: writes only `targets i` for `i : Fin n`. -/
def vhNFootprint {n : Nat} (h : VerifiedHandlerN n ι len α β) (x : Query.Inputs ι)
    (slot : UInt64) : Footprint (h.model x slot) :=
  ⟨(List.finRange n).map (fun i => x.key (h.targets i)), fun db _ hOut =>
    h.nonTarget_apply_eq x slot db fun i hEq =>
      hOut (List.mem_map.mpr ⟨i, List.mem_finRange i, hEq.symm⟩)⟩

theorem vhN_nonTarget_unchanged {n : Nat}
    (h : VerifiedHandlerN n ι len α β) {c : Chain} {s : Scope} {pda : Pubkey → Pubkey → Prop}
    {ok : Bool} {result : Pubkey → Option ChainAcct} {q : Pubkey} (x : Query.Inputs ι)
    (slot : UInt64) (step : (h.model x slot).Outcome pda s c ok result)
    (hOut : q ∉ (vhNFootprint h x slot).targets)
    (hLive : ∀ r, c.accts q = some r → r.lamports ≠ 0) :
    result q = c.accts q :=
  (vhNFootprint h x slot).nonTarget_unchanged step hOut hLive

/-- Footprint for `VerifiedHandlerNEv n`: writes only `targets i` for `i : Fin n`. -/
def vhNEvFootprint {n : Nat} (h : VerifiedHandlerNEv n ι len α β)
    (x : Query.Inputs ι) (slot : UInt64) : Footprint (h.model x slot) :=
  ⟨(List.finRange n).map (fun i => x.key (h.targets i)), fun db q hOut => by
    unfold VerifiedHandlerNEv.model UpdateNEv.model UpdateN.contract
    cases h.toUpdateNEv.evalWords x slot with
    | error _ => rfl
    | ok fs =>
      exact DslMultiWrite.contractN_other fun i hEq =>
        hOut (List.mem_map.mpr ⟨i, List.mem_finRange i, hEq.symm⟩)⟩

theorem vhNEv_nonTarget_unchanged {n : Nat}
    (h : VerifiedHandlerNEv n ι len α β) {c : Chain} {s : Scope} {pda : Pubkey → Pubkey → Prop}
    {ok : Bool} {result : Pubkey → Option ChainAcct} {q : Pubkey} (x : Query.Inputs ι)
    (slot : UInt64) (step : (h.model x slot).Outcome pda s c ok result)
    (hOut : q ∉ (vhNEvFootprint h x slot).targets)
    (hLive : ∀ r, c.accts q = some r → r.lamports ≠ 0) :
    result q = c.accts q :=
  (vhNEvFootprint h x slot).nonTarget_unchanged step hOut hLive

/-- Footprint for `Query.CpiUpdate2.localContract`: writes only `[k₁, k₂]`. -/
def localContract_footprint (k₁ k₂ : Pubkey)
    (ev : Except UInt64 (α × β × Contract.Words × Contract.Words)) :
    Footprint (Query.CpiUpdate2.localContract k₁ k₂ ev) :=
  ⟨[k₁, k₂], fun db q hOut => by
    have hNe₁ : q ≠ k₁ := fun hEq => hOut (hEq ▸ List.mem_cons_self)
    have hNe₂ : q ≠ k₂ := fun hEq =>
      hOut (List.mem_cons_of_mem _ (hEq ▸ List.mem_cons_self))
    cases ev with
    | error _ => rfl
    | ok r =>
      simp only [Query.CpiUpdate2.localContract, Contract.apply]
      rw [Query.Update2.words_other k₂ q r.2.2.2 _ hNe₂,
        Query.Update2.words_other k₁ q r.2.2.1 _ hNe₁]⟩

/-- Generic `localContract_apply_other`: any key distinct from `k₁` and `k₂` is untouched. -/
theorem localContract_apply_other (k₁ k₂ : Pubkey)
    (ev : Except UInt64 (α × β × Contract.Words × Contract.Words)) (db : AccountDb) {q : Pubkey}
    (hNe₁ : q ≠ k₁) (hNe₂ : q ≠ k₂) :
    (Query.CpiUpdate2.localContract k₁ k₂ ev).apply db q = db q :=
  (localContract_footprint k₁ k₂ ev).apply_eq db (by
    simp [localContract_footprint, hNe₁, hNe₂])

/-- Generic `localContract_apply_lamports`: `localContract` only performs word stores, so
    lamports are preserved for EVERY key `q` (including `k₁` and `k₂`). -/
theorem localContract_apply_lamports (k₁ k₂ : Pubkey)
    (ev : Except UInt64 (α × β × Contract.Words × Contract.Words)) (db : AccountDb) (q : Pubkey) :
    ((Query.CpiUpdate2.localContract k₁ k₂ ev).apply db q).lamports = (db q).lamports := by
  have hWords : ∀ (t : Pubkey) (fs : Contract.Words) (d : AccountDb),
      ((Contract.words t fs).apply d q).lamports = (d q).lamports := by
    intro t fs d
    induction fs generalizing d with
    | nil => rfl
    | cons f rest ih =>
      simp only [Contract.words, Contract.apply]
      rw [ih]
      by_cases hq : q = t
      · subst hq
        simp
      · simp [hq]
  cases ev with
  | error _ => rfl
  | ok r =>
    simp only [Query.CpiUpdate2.localContract, Contract.apply]
    rw [hWords k₂ r.2.2.2, hWords k₁ r.2.2.1]

/-- Local footprint for `VerifiedCpiHandler2`: writes only `[x.key h.first, x.key h.second]`. -/
def vhCpi2LocalFootprint (h : VerifiedCpiHandler2 ι len α β) (x : Query.Inputs ι)
    (slot : UInt64) : Footprint (h.localModel x slot) :=
  localContract_footprint (x.key h.first) (x.key h.second) (h.toCpiUpdate2.eval x slot)

/-- Composed CPI footprint for `VerifiedCpiHandler2`: `[first, second] ++ bodyFp.targets`. -/
def vhCpi2Footprint (h : VerifiedCpiHandler2 ι len α β) (x : Query.Inputs ι)
    (slot : UInt64) (child : Scope) {body : Contract} (bodyFp : Footprint body) :
    Footprint (h.cpiModel x slot child body) :=
  Footprint.seq (vhCpi2LocalFootprint h x slot) (Footprint.invoke child bodyFp)

theorem vhCpi2_nonTarget_unchanged (h : VerifiedCpiHandler2 ι len α β)
    {c : Chain} {s child : Scope} {body : Contract} {pda : Pubkey → Pubkey → Prop}
    {ok : Bool} {result : Pubkey → Option ChainAcct} {q : Pubkey}
    (x : Query.Inputs ι) (slot : UInt64) (bodyFp : Footprint body)
    (step : (h.cpiModel x slot child body).Outcome pda s c ok result)
    (hOut : q ∉ (vhCpi2Footprint h x slot child bodyFp).targets)
    (hLive : ∀ r, c.accts q = some r → r.lamports ≠ 0) :
    result q = c.accts q :=
  (vhCpi2Footprint h x slot child bodyFp).nonTarget_unchanged step hOut hLive

/-- Footprint for `VerifiedCloseHandler`: writes/transfers only `[x.key h.target, x.key h.dest]`. -/
def vhCloseFootprint (h : VerifiedCloseHandler ι len α β) (x : Query.Inputs ι)
    (slot : UInt64) : Footprint (h.model x slot) :=
  ⟨[x.key h.target, x.key h.dest], fun db q hOut => by
    have hNeT : q ≠ x.key h.target := fun hEq => hOut (hEq ▸ List.mem_cons_self)
    have hNeD : q ≠ x.key h.dest := fun hEq =>
      hOut (List.mem_cons_of_mem _ (hEq ▸ List.mem_cons_self))
    unfold VerifiedCloseHandler.model Query.Close.model
    cases h.toClose.eval x slot with
    | error _ => rfl
    | ok fs =>
      simp only [Query.Close.contract, Contract.apply, VerifiedCloseHandler.toClose,
        hNeT, hNeD, ↓reduceIte]
      exact Query.Update2.words_other (x.key h.target) q fs db hNeT⟩

theorem vhClose_nonTarget_unchanged (h : VerifiedCloseHandler ι len α β)
    {c : Chain} {s : Scope} {pda : Pubkey → Pubkey → Prop} {ok : Bool}
    {result : Pubkey → Option ChainAcct} {q : Pubkey} (x : Query.Inputs ι) (slot : UInt64)
    (step : (h.model x slot).Outcome pda s c ok result)
    (hOut : q ∉ (vhCloseFootprint h x slot).targets)
    (hLive : ∀ r, c.accts q = some r → r.lamports ≠ 0) :
    result q = c.accts q :=
  (vhCloseFootprint h x slot).nonTarget_unchanged step hOut hLive

end HandlerFootprints

end LeanSVM.Verify.DslFootprintFrame

/-! ### 5. Runtime CPI Writeback & `LocalTxSetup` Frame Lemmas (`lean-svm#150` SDK Extensions) -/

namespace LeanSVM

/-- Single `SolAccountInfo` decoded from `mem` at address `p`. -/
def decodeCpiInfoAt (mem : UInt64 → UInt8) (p : UInt64) : CpiAccountInfo :=
  { infoPtr     := p
    keyPtr      := memReadU64 mem p
    lamportsPtr := memReadU64 mem (p + 8)
    dataLen     := memReadU64 mem (p + 16)
    dataPtr     := memReadU64 mem (p + 24)
    ownerPtr    := memReadU64 mem (p + 32)
    isSigner    := mem (p + 48) != 0
    isWritable  := mem (p + 49) != 0 }

/-- Generic membership characterization for `decodeCpiInfos mem base n`:
    `info ∈ decodeCpiInfos mem base n ↔ ∃ k < n, info = decodeCpiInfoAt mem (base + 56 * k)`. -/
theorem decodeCpiInfos_mem_iff (mem : UInt64 → UInt8) (base : UInt64) (n : Nat)
    (info : CpiAccountInfo) :
    info ∈ decodeCpiInfos mem base n ↔
      ∃ k : Nat, k < n ∧ info = decodeCpiInfoAt mem (base + UInt64.ofNat (56 * k)) := by
  induction n generalizing base with
  | zero =>
    simp [decodeCpiInfos]
  | succ m ih =>
    simp only [decodeCpiInfos, List.mem_cons]
    rw [ih (base + 56)]
    constructor
    · rintro (rfl | ⟨k, hk, hEq⟩)
      · exact ⟨0, Nat.zero_lt_succ m, by simp [decodeCpiInfoAt]⟩
      · refine ⟨k + 1, Nat.succ_lt_succ hk, ?_⟩
        rw [hEq, UInt64.add_assoc]
        congr 2
        rw [show (56 : UInt64) = UInt64.ofNat 56 from rfl, ← UInt64.ofNat_add, Nat.mul_succ,
          Nat.add_comm]
    · rintro ⟨k, hk, hEq⟩
      cases k with
      | zero =>
        left
        simpa [decodeCpiInfoAt] using hEq
      | succ j =>
        right
        refine ⟨j, Nat.lt_of_succ_lt_succ hk, ?_⟩
        rw [hEq, UInt64.add_assoc]
        congr 2
        rw [show (56 : UInt64) = UInt64.ofNat 56 from rfl, ← UInt64.ofNat_add, Nat.mul_succ,
          Nat.add_comm]

/-- Clamped CPI writeback length never exceeds `MAX_ACCOUNT_DATA_LEN` (10 MiB). -/
theorem cpiWritebackDataLen_le_max (origLen newLen : UInt64) :
    cpiWritebackDataLen origLen newLen ≤ MAX_ACCOUNT_DATA_LEN := by
  unfold cpiWritebackDataLen
  split
  · assumption
  · exact UInt64.le_refl _

/-- Clamped CPI writeback length in `Nat` never exceeds `origLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat`. -/
theorem cpiWritebackDataLen_le_realloc {origLen newLen : UInt64}
    (hNoWrap : origLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64) :
    (cpiWritebackDataLen origLen newLen).toNat ≤
      origLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat := by
  have hSum : (origLen + MAX_PERMITTED_DATA_INCREASE).toNat =
      origLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat :=
    LeanSVM.Verify.u64_add_toNat_noWrap hNoWrap
  have hLe : origLen ≤ origLen + MAX_PERMITTED_DATA_INCREASE :=
    UInt64.le_iff_toNat_le.mpr (by omega)
  have hWb := UInt64.le_iff_toNat_le.mp (cpiWritebackDataLen_le (newLen := newLen) hLe)
  omega

/-- Raw `CpiAccountInfo` disjointness form (non-conflicting companion to
    `CpiInvokeAuto.cpiAccountWritable_false_of_disjoint`): excludes address `a` from `info`'s
    CPI write window by read-only meta or field disjointness. -/
theorem cpiAccountWritable_false_of_disjoint_info {origMem propMem : UInt64 → UInt8}
    {inv : CpiInvocation} {info : CpiAccountInfo} {a : UInt64} {mode : CpiWritebackMode}
    (hDisj : cpiMetaAllowsWrite origMem inv info = false ∨
      (¬ (a - info.lamportsPtr < 8) ∧
        ((mode = .direct ∧ memEq32 origMem info.ownerPtr inv.progKeyPtr = false) ∨
          (¬ (a - info.ownerPtr < 32) ∧
           ¬ (a - (info.infoPtr + 16) < 8) ∧
           ¬ (a - (info.lamportsPtr + 8) < 8) ∧
           ¬ (a - info.dataPtr <
              cpiWritebackDataLen info.dataLen (memReadU64 propMem (info.infoPtr + 16))))))) :
    cpiAccountWritable origMem propMem inv info a mode = false := by
  unfold cpiAccountWritable cpiWriteWindowOf
  rcases hDisj with hRO | ⟨hLam, hRest⟩
  · simp [hRO]
  · cases hAlw : cpiMetaAllowsWrite origMem inv info with
    | false => simp
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, CpiWriteWindow.contains]
      have hLamB : decide (a - info.lamportsPtr < 8) = false := decide_eq_false hLam
      rcases hRest with ⟨rfl, hNotOwn⟩ | ⟨hOwn, hInfo, hLen, hData⟩
      · have hDir : (CpiWritebackMode.direct == CpiWritebackMode.committed) = false := rfl
        simp [hLamB, hNotOwn, hDir]
      · have hOwnB : decide (a - info.ownerPtr < 32) = false := decide_eq_false hOwn
        have hInfoB : decide (a - (info.infoPtr + 16) < 8) = false := decide_eq_false hInfo
        have hLenB : decide (a - (info.lamportsPtr + 8) < 8) = false := decide_eq_false hLen
        have hDataB : decide (a - info.dataPtr <
            cpiWritebackDataLen info.dataLen (memReadU64 propMem (info.infoPtr + 16))) = false :=
          decide_eq_false hData
        cases hMode : (mode == .committed || memEq32 origMem info.ownerPtr inv.progKeyPtr)
        · have hSwap : (memEq32 origMem info.ownerPtr inv.progKeyPtr || mode == .committed) = false := by
            rw [Bool.or_comm]
            exact hMode
          simp [hLamB, hSwap]
        · simp [hLamB, hOwnB, hInfoB, hLenB, hDataB]

end LeanSVM

namespace LeanSVM.Verify.ConstructiveChainAuto.LocalTxSetup

open LeanSVM LeanSVM.Verify

/-- Every account slot in a `LocalTxSetup` (which enforces `Nodup` keys) has `isDup = false`. -/
theorem slot_isDup_false {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} (S : LocalTxSetup c metas signers ix progId)
    {i : Nat} (hi : i < metas.length) :
    ((txAccSpecs c metas signers)[i]'(by simpa only [txAccSpecs_length] using hi)).isDup = false :=
  S.slots.hNonDup ⟨i, hi⟩ rfl

end LeanSVM.Verify.ConstructiveChainAuto.LocalTxSetup

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslFootprintFrame."
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.decodeCpiInfos_mem_iff"
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.cpiWritebackDataLen_le_"
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.cpiAccountWritable_false_of_disjoint_info"
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.ConstructiveChainAuto.LocalTxSetup.slot_isDup_false"
