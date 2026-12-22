import LeanSVM.Verify.DslMultiWrite
import LeanSVM.Verify.DslPlanRefine
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.DslPostStage

Deliverable for `lean-svm#128` Blocker `#37` — Declarative DSL Post-Stage After a Prefix:
Exact dual of `#30` (`DslPlanRefine.VerifiedTailHandler`):
- `VerifiedPostStageN k ι len γ α β` (and 1-target alias `VerifiedPostStage ι len γ α β`):
  runs an arbitrary pre-stage `prefixStage : Query.Cursor ι → SolanaM γ` (CPIs, account
  mutations, or hand-written checks producing witness `g : γ` and intermediate state `sMid`),
  followed by a declarative `k`-target DSL post-stage `(specs g, distinct g, read g, compute g,
  fields · g, event g)` with optional `DeclEvent` (default `DeclEvent.silent`, 0 CU).
- `performs`, `run_ok_iff`, `run_ok_elim`, `run_ok_of_eval`, `run_prefix_error`, `run_error`:
  exact execution and error-code propagation linking `prefixStage p s = .ok g sMid` and post-stage
  `evalPost g xMid slot` on post-prefix `Query.Decodes` without losing prefix frame facts.
- `stage_frame`, `stage_frame_dirty`, `verify_post_stage_contract`, `verify_post_stage_prefix`:
  unified `MemStackOr` frame and contract-validation composition across `prefixStage >>= postStage`.
- `unroll_post_stage`: compiles a composed post-stage handler to straight-line zero-allocation
  `SolanaM` anchored to its declarative spec by kernel `Eq.refl`.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslPostStage

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslEvent LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward TxCommitFrame

/-! ### 1. Exact State-Metadata Preservation & Total `wordStoresN` Execution Helpers -/

/-- Exact preservation of non-memory, non-log runtime metadata across pure word-store/event steps. -/
structure StageMetaEq (s₁ s₂ : SvmState) : Prop where
  stackSp       : s₂.stackSp = s₁.stackSp
  cpiHandler    : s₂.cpiHandler = s₁.cpiHandler
  cpiTrace      : s₂.cpiTrace = s₁.cpiTrace
  rent          : s₂.rent = s₁.rent
  slot          : s₂.slot = s₁.slot
  unixTimestamp : s₂.unixTimestamp = s₁.unixTimestamp
  epoch         : s₂.epoch = s₁.epoch

theorem StageMetaEq.refl (s : SvmState) : StageMetaEq s s :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem StageMetaEq.trans {s₁ s₂ s₃ : SvmState} (h₁ : StageMetaEq s₁ s₂) (h₂ : StageMetaEq s₂ s₃) :
    StageMetaEq s₁ s₃ :=
  ⟨h₂.stackSp.trans h₁.stackSp, h₂.cpiHandler.trans h₁.cpiHandler, h₂.cpiTrace.trans h₁.cpiTrace,
   h₂.rent.trans h₁.rent, h₂.slot.trans h₁.slot, h₂.unixTimestamp.trans h₁.unixTimestamp,
   h₂.epoch.trans h₁.epoch⟩

theorem wordStores_eq (p : Ptr) (fs : Contract.Words) (tail : SolanaM Unit) (s : SvmState) :
    wordStores p fs tail s = tail (Contract.writeWords p s fs) := by
  induction fs generalizing s with
  | nil => rfl
  | cons f rest ih =>
    simp only [wordStores, storeU64, rawStoreU64, Bind.bind, SolanaM.bind]
    exact ih (s.writeU64 (p + f.1) f.2)

theorem wordStoresN_eq :
    ∀ (k : Nat) (ps : Fin k → Ptr) (fs : Fin k → Contract.Words) (tail : SolanaM Unit) (s : SvmState),
    wordStoresN k ps fs tail s = tail (writeWordsN k ps fs s)
  | 0, _, _, _, _ => rfl
  | k + 1, ps, fs, tail, s => by
    dsimp only [wordStoresN, writeWordsN]
    rw [wordStores_eq]
    exact wordStoresN_eq k (fun i => ps i.succ) (fun i => fs i.succ) tail
      (Contract.writeWords (ps 0) s (fs 0))

theorem writeWords_metaEq (p : Ptr) (fs : Contract.Words) (s : SvmState) :
    StageMetaEq s (Contract.writeWords p s fs) := by
  induction fs generalizing s with
  | nil => exact StageMetaEq.refl s
  | cons f rest ih =>
    have hStep : StageMetaEq s (s.writeU64 (p + f.1) f.2) :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact StageMetaEq.trans hStep (ih (s.writeU64 (p + f.1) f.2))

theorem writeWordsN_metaEq :
    ∀ (k : Nat) (ps : Fin k → Ptr) (fs : Fin k → Contract.Words) (s : SvmState),
    StageMetaEq s (writeWordsN k ps fs s)
  | 0, _, _, s => StageMetaEq.refl s
  | k + 1, ps, fs, s =>
    StageMetaEq.trans (writeWords_metaEq (ps 0) (fs 0) s)
      (writeWordsN_metaEq k (fun i => ps i.succ) (fun i => fs i.succ)
        (Contract.writeWords (ps 0) s (fs 0)))

theorem declEvent_nextState_metaEq (ev : DeclEvent) (s : SvmState) :
    StageMetaEq s (ev.nextState s) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem writeWords_memStackOr {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {b : TxSlotBundle c ms sg ix pid ms.length}
    {i : Fin ms.length} {fs : Contract.Words} (w : SvmState)
    (hNd : b.nonDup i = true) (hFit : Contract.Fits (b.acct i).data.size fs) :
    MemStackOr w (Contract.writeWords (b.dataPtr i) w fs) (dirtyData b [i]) :=
  (Contract.run_stores (b := b) (i := i) (fields := fs) (st := w) hNd hFit
    (fwd_pure (Contract.writeWords (b.dataPtr i) w fs) ())).mem

theorem writeWordsN_memStackOr {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {b : TxSlotBundle c ms sg ix pid ms.length}
    {k : Nat} (idx : Fin k → Fin ms.length) (fs : Fin k → Contract.Words) (w : SvmState)
    (hNd : ∀ i : Fin k, b.nonDup (idx i) = true)
    (hFit : ∀ i : Fin k, Contract.Fits (b.acct (idx i)).data.size (fs i)) :
    MemStackOr w (writeWordsN k (fun i => b.dataPtr (idx i)) fs w)
      (dirtyData b (slotsListN k idx)) :=
  (run_storesN (b := b) k idx fs hNd hFit
    (fwd_pure (writeWordsN k (fun i => b.dataPtr (idx i)) fs w) ())).mem

theorem memStackOr_dirty_append {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {b : TxSlotBundle c ms sg ix pid ms.length}
    {s₁ s₂ s₃ : SvmState} {d₁ d₂ : List (Fin ms.length)}
    (h₁ : MemStackOr s₁ s₂ (dirtyData b d₁)) (h₂ : MemStackOr s₂ s₃ (dirtyData b d₂)) :
    MemStackOr s₁ s₃ (dirtyData b (d₁ ++ d₂)) :=
  (h₁.trans h₂).weaken fun _ hx => hx.elim
    (WireAuto.dirtyData_subset_of_mem fun _ hm => List.mem_append_left _ hm)
    (WireAuto.dirtyData_subset_of_mem fun _ hm => List.mem_append_right _ hm)

/-! ### 2. `VerifiedPostStageN` & 1-Target Alias `VerifiedPostStage` -/

/-- Declarative `k`-target DSL post-stage running AFTER an arbitrary pre-stage
    `prefixStage : Query.Cursor ι → SolanaM γ`, carrying the prefix witness `g : γ`
    and post-prefix memory state `sMid` directly into `specs`, `distinct`, `read`,
    `compute`, multi-account `fields`, and optional `DeclEvent`. -/
structure VerifiedPostStageN (k : Nat) (ι : Type) (len : UInt64) (γ α β : Type) where
  prefixStage : Query.Cursor ι → SolanaM γ
  targets     : Fin k → ι
  specs       : γ → List (ι × AccountSpec ι) := fun _ => []
  distinct    : γ → List (ι × ι) := fun _ => []
  errAlias    : UInt64 := Err.invalidAccountData
  read        : γ → Query ι len.toNat α
  compute     : γ → α → UInt64 → Query.Scalar β
  fields      : Fin k → γ → α → UInt64 → β → LeanSVM.Writes
  event       : γ → α → UInt64 → β → DeclEvent := fun _ _ _ _ => DeclEvent.silent

/-- Single-target declarative post-stage (`k = 1` specialization of `VerifiedPostStageN`). -/
abbrev VerifiedPostStage (ι : Type) (len : UInt64) (γ α β : Type) :=
  VerifiedPostStageN 1 ι len γ α β

namespace VerifiedPostStageN

variable {k : Nat} {ι γ α β : Type} {len : UInt64} (h : VerifiedPostStageN k ι len γ α β)

/-- Zero-target post-stage constructor (guards + optional event after prefix). -/
@[inline] def mk0 (prefixStage : Query.Cursor ι → SolanaM γ)
    (specs : γ → List (ι × AccountSpec ι) := fun _ => [])
    (distinct : γ → List (ι × ι) := fun _ => [])
    (read : γ → Query ι len.toNat α)
    (compute : γ → α → UInt64 → Query.Scalar β)
    (event : γ → α → UInt64 → β → DeclEvent := fun _ _ _ _ => DeclEvent.silent)
    (errAlias : UInt64 := Err.invalidAccountData) :
    VerifiedPostStageN 0 ι len γ α β :=
  ⟨prefixStage, Fin.elim0, specs, distinct, errAlias, read, compute, fun i => Fin.elim0 i, event⟩

/-- Single-target post-stage constructor (`VerifiedPostStage`). -/
@[inline] def mk1 (prefixStage : Query.Cursor ι → SolanaM γ) (target : ι)
    (specs : γ → List (ι × AccountSpec ι) := fun _ => [])
    (distinct : γ → List (ι × ι) := fun _ => [])
    (read : γ → Query ι len.toNat α)
    (compute : γ → α → UInt64 → Query.Scalar β)
    (fields : γ → α → UInt64 → β → LeanSVM.Writes)
    (event : γ → α → UInt64 → β → DeclEvent := fun _ _ _ _ => DeclEvent.silent)
    (errAlias : UInt64 := Err.invalidAccountData) :
    VerifiedPostStage ι len γ α β :=
  ⟨prefixStage, fun _ => target, specs, distinct, errAlias, read, compute, fun _ => fields, event⟩

/-- Two-target post-stage constructor. -/
@[inline] def mk2 (prefixStage : Query.Cursor ι → SolanaM γ) (t₁ t₂ : ι)
    (specs : γ → List (ι × AccountSpec ι) := fun _ => [])
    (distinct : γ → List (ι × ι) := fun _ => [])
    (read : γ → Query ι len.toNat α)
    (compute : γ → α → UInt64 → Query.Scalar β)
    (f₁ f₂ : γ → α → UInt64 → β → LeanSVM.Writes)
    (event : γ → α → UInt64 → β → DeclEvent := fun _ _ _ _ => DeclEvent.silent)
    (errAlias : UInt64 := Err.invalidAccountData) :
    VerifiedPostStageN 2 ι len γ α β :=
  ⟨prefixStage, fun i => match i.val with | 0 => t₁ | _ => t₂, specs, distinct, errAlias,
   read, compute, fun i => match i.val with | 0 => f₁ | _ => f₂, event⟩

/-- Three-target post-stage constructor. -/
@[inline] def mk3 (prefixStage : Query.Cursor ι → SolanaM γ) (t₁ t₂ t₃ : ι)
    (specs : γ → List (ι × AccountSpec ι) := fun _ => [])
    (distinct : γ → List (ι × ι) := fun _ => [])
    (read : γ → Query ι len.toNat α)
    (compute : γ → α → UInt64 → Query.Scalar β)
    (f₁ f₂ f₃ : γ → α → UInt64 → β → LeanSVM.Writes)
    (event : γ → α → UInt64 → β → DeclEvent := fun _ _ _ _ => DeclEvent.silent)
    (errAlias : UInt64 := Err.invalidAccountData) :
    VerifiedPostStageN 3 ι len γ α β :=
  ⟨prefixStage, vec3 t₁ t₂ t₃, specs, distinct, errAlias, read, compute, vec3 f₁ f₂ f₃, event⟩

/-- Four-target post-stage constructor. -/
@[inline] def mk4 (prefixStage : Query.Cursor ι → SolanaM γ) (t₁ t₂ t₃ t₄ : ι)
    (specs : γ → List (ι × AccountSpec ι) := fun _ => [])
    (distinct : γ → List (ι × ι) := fun _ => [])
    (read : γ → Query ι len.toNat α)
    (compute : γ → α → UInt64 → Query.Scalar β)
    (f₁ f₂ f₃ f₄ : γ → α → UInt64 → β → LeanSVM.Writes)
    (event : γ → α → UInt64 → β → DeclEvent := fun _ _ _ _ => DeclEvent.silent)
    (errAlias : UInt64 := Err.invalidAccountData) :
    VerifiedPostStageN 4 ι len γ α β :=
  ⟨prefixStage, vec4 t₁ t₂ t₃ t₄, specs, distinct, errAlias, read, compute, vec4 f₁ f₂ f₃ f₄, event⟩

/-- Instantiate the declarative post-stage as a `VerifiedHandlerNEv` parameterized by prefix witness `g`. -/
@[inline] def postHandler (g : γ) : VerifiedHandlerNEv k ι len α β where
  targets  := h.targets
  specs    := h.specs g
  distinct := h.distinct g
  errAlias := h.errAlias
  read     := h.read g
  compute  := h.compute g
  fields   := fun i => h.fields i g
  event    := h.event g

/-- Execute `prefixStage` followed by the declarative post-stage on cursor `p`.

    `specs` are checked after `prefixStage`. The prefix must check for itself every account it uses, including
    that it holds lamports (`Query.requireLamports`). -/
@[inline] def run (clock : SolanaM UInt64) (p : Query.Cursor ι) : SolanaM Unit := do
  let g ← h.prefixStage p
  (h.postHandler g).run clock p

/-- Handler view of `run` compatible with `unroll_post_stage` / `unroll_handler`. -/
@[inline] def toHandler (clock : SolanaM UInt64) : Query.Cursor ι → SolanaM Unit :=
  h.run clock

/-- Full serialized-input entrypoint for a `Fin n`-indexed `VerifiedPostStageN`. -/
@[inline] def entry {n : Nat} (h : VerifiedPostStageN k (Fin n) len γ α β)
    (clock : SolanaM UInt64) (dupErr : UInt64 := Err.invalidAccountData) (input : Ptr) : SolanaM Unit :=
  parsePrefixStrict n input dupErr >>= h.run clock

/-- Pure evaluation of the post-stage given prefix witness `g`, post-prefix `Inputs`, and `slot`. -/
def evalPost (g : γ) (xMid : Query.Inputs ι) (slot : UInt64) :
    Except UInt64 ((Fin k → Contract.Words) × DeclEvent) :=
  (h.postHandler g).toUpdateNEv.eval xMid slot

/-- Pure post-stage contract model given prefix witness `g` and post-prefix `Inputs`. -/
def postModel (g : γ) (xMid : Query.Inputs ι) (slot : UInt64) : Contract :=
  (h.postHandler g).model xMid slot

/-- Exact post-stage target write pointers for cursor `p`. -/
def targetPtrs (p : Query.Cursor ι) : Fin k → Ptr :=
  fun i => AccountView.dataPtr (p.slot (h.targets i))

/-- Deterministic post-state produced by executing the post-stage writes and event from clock state `w`. -/
def postState (p : Query.Cursor ι) (w : SvmState) (g : γ) (a : α) (slot : UInt64) (b : β) : SvmState :=
  (h.event g a slot b).nextState
    (writeWordsN k (h.targetPtrs p) (fun i => (h.fields i g a slot b).words) w)

/-- Validated post-stage facts unpacked by `evalPost_ok_iff`. -/
structure PostOk (g : γ) (xMid : Query.Inputs ι) (slot : UInt64) (a : α) (b : β) : Prop where
  ixFits  : len.toNat ≤ xMid.ix.size
  specsOk : ∀ p ∈ h.specs g, p.2.Sat xMid p.1
  distOk  : ∀ p ∈ h.distinct g, xMid.key p.1 ≠ xMid.key p.2
  readOk  : (h.read g).eval xMid = .ok a
  compOk  : (h.compute g a slot).eval = .ok b

theorem evalPost_ok_iff (g : γ) (xMid : Query.Inputs ι) (slot : UInt64)
    (fs : Fin k → Contract.Words) (ev : DeclEvent) :
    h.evalPost g xMid slot = .ok (fs, ev) ↔
      ∃ a b, h.PostOk g xMid slot a b ∧
        (fun i => (h.fields i g a slot b).words) = fs ∧ h.event g a slot b = ev := by
  unfold evalPost
  rw [UpdateNEv.eval_ok_iff]
  constructor
  · rintro ⟨hIx, a, hFull, b, hComp, hFs, hEv⟩
    obtain ⟨hS, hD, hR⟩ :=
      (guardedRead_eval_ok_iff (h.specs g) h.errAlias (h.distinct g) (h.read g) xMid a).mp hFull
    exact ⟨a, b, ⟨hIx, hS, hD, hR, hComp⟩, hFs, hEv⟩
  · rintro ⟨a, b, hOk, hFs, hEv⟩
    refine ⟨hOk.ixFits, a, ?_, b, hOk.compOk, hFs, hEv⟩
    exact (guardedRead_eval_ok_iff (h.specs g) h.errAlias (h.distinct g) (h.read g) xMid a).mpr
      ⟨hOk.specsOk, hOk.distOk, hOk.readOk⟩

/-- Read-bounds obligation for the post-stage under prefix witness `g`. -/
def Bounded (g : γ) : Prop :=
  (h.postHandler g).toUpdateNEv.Bounded

theorem bounded_of (g : γ)
    (hWf : ∀ p ∈ h.specs g, p.2.WellFormed)
    (hRead : ∀ x, len.toNat ≤ x.ix.size → (∀ p ∈ h.specs g, p.2.Sat x p.1) →
      (∀ p ∈ h.distinct g, x.key p.1 ≠ x.key p.2) → (h.read g).bounded x) :
    h.Bounded g :=
  (h.postHandler g).bounded hWf hRead

/-- Write-safety obligation for the post-stage under prefix witness `g`. -/
def Safe (g : γ) : Prop :=
  (h.postHandler g).toUpdateNEv.Safe

theorem safe_of (g : γ) {tSpecs : Fin k → AccountSpec ι}
    (hDist : ∀ i j : Fin k, i ≠ j →
      (h.targets i, h.targets j) ∈ h.distinct g ∨ (h.targets j, h.targets i) ∈ h.distinct g)
    (hMem : ∀ i : Fin k, (h.targets i, tSpecs i) ∈ h.specs g)
    (hWr : ∀ i : Fin k, (tSpecs i).writable = true)
    (hOwn : ∀ i : Fin k, (tSpecs i).owner = .program)
    (hFields : ∀ x a slot b, len.toNat ≤ x.ix.size → (∀ p ∈ h.specs g, p.2.Sat x p.1) →
      (∀ p ∈ h.distinct g, x.key p.1 ≠ x.key p.2) →
      (h.read g).eval x = .ok a → (h.compute g a slot).eval = .ok b →
      ∀ i : Fin k, Contract.Fits (tSpecs i).minSize.toNat (h.fields i g a slot b).words) :
    h.Safe g :=
  (h.postHandler g).safe hDist hMem hWr hOwn hFields

/-! ### 3. Exact Execution, Bidirectional `run_ok_iff`, and Error Propagation -/

/-- Exact error propagation when `prefixStage` rejects: `h.run` returns the exact same error and state. -/
theorem run_prefix_error {p : Query.Cursor ι} {s t : SvmState} {clock : SolanaM UInt64} {e : UInt64}
    (hPre : h.prefixStage p s = .err e t) :
    h.run clock p s = .err e t := by
  unfold run
  simp only [Bind.bind, SolanaM.bind, hPre]

/-- **Core Post-Stage Execution Theorem (`performs`)**:
    Links `h.prefixStage p s = .ok g sMid` with `(h.postHandler g).toUpdateNEv.Performs`
    evaluated on the post-prefix decoded `Query.Inputs` `xMid`. -/
theorem performs {g : γ} {xMid : Query.Inputs ι} {p : Query.Cursor ι} {s sMid w : SvmState}
    {clock : SolanaM UInt64} {slot : UInt64}
    (bound : h.Bounded g)
    (hPre : h.prefixStage p s = .ok g sMid)
    (packet : p.ix.len.toNat = xMid.ix.size)
    (readsMid : len.toNat ≤ xMid.ix.size → Query.Decodes len.toNat xMid p sMid)
    (time : clock sMid = .ok slot w) :
    UpdateNEv.Performs (h.run clock p s) w (h.targetPtrs p) (h.evalPost g xMid slot) := by
  have hStep : h.run clock p s = (h.postHandler g).run clock p sMid := by
    unfold run
    simp only [Bind.bind, SolanaM.bind, hPre]
  rw [hStep]
  exact (h.postHandler g).toUpdateNEv.performs bound packet readsMid time

/-- Exact error propagation when `prefixStage` succeeds and `evalPost` rejects with `e`. -/
theorem run_post_error {g : γ} {xMid : Query.Inputs ι} {p : Query.Cursor ι} {s sMid w : SvmState}
    {clock : SolanaM UInt64} {slot e : UInt64}
    (bound : h.Bounded g)
    (hPre : h.prefixStage p s = .ok g sMid)
    (packet : p.ix.len.toNat = xMid.ix.size)
    (readsMid : len.toNat ≤ xMid.ix.size → Query.Decodes len.toNat xMid p sMid)
    (time : clock sMid = .ok slot w)
    (hErr : h.evalPost g xMid slot = .error e) :
    ∃ t, h.run clock p s = .err e t := by
  have hp := h.performs bound hPre packet readsMid time
  rwa [hErr] at hp

/-- Combined error propagation: either `prefixStage` fails with `e` OR `prefixStage` succeeds and
    `evalPost` rejects with `e`, in both cases producing `∃ t, h.run clock p s = .err e t`. -/
theorem run_error {p : Query.Cursor ι} {s : SvmState} {clock : SolanaM UInt64} {e : UInt64}
    (hFail : (∃ t, h.prefixStage p s = .err e t) ∨
      ∃ g sMid w xMid slot,
        h.Bounded g ∧
        h.prefixStage p s = .ok g sMid ∧
        p.ix.len.toNat = xMid.ix.size ∧
        (len.toNat ≤ xMid.ix.size → Query.Decodes len.toNat xMid p sMid) ∧
        clock sMid = .ok slot w ∧
        h.evalPost g xMid slot = .error e) :
    ∃ t, h.run clock p s = .err e t := by
  rcases hFail with ⟨t, hPre⟩ | ⟨g, sMid, w, xMid, slot, bound, hPre, pkt, readsMid, time, hErr⟩
  · exact ⟨t, h.run_prefix_error hPre⟩
  · exact h.run_post_error bound hPre pkt readsMid time hErr

/-- Exact deterministic execution of `h.run` when `PostOk` holds after `prefixStage`. -/
theorem run_ok_of_postOk {g : γ} {xMid : Query.Inputs ι} {p : Query.Cursor ι}
    {s sMid w : SvmState} {clock : SolanaM UInt64} {slot : UInt64} {a : α} {b : β}
    (bound : h.Bounded g)
    (hPre : h.prefixStage p s = .ok g sMid)
    (packet : p.ix.len.toNat = xMid.ix.size)
    (readsMid : len.toNat ≤ xMid.ix.size → Query.Decodes len.toNat xMid p sMid)
    (time : clock sMid = .ok slot w)
    (hOk : h.PostOk g xMid slot a b) :
    h.run clock p s = .ok () (h.postState p w g a slot b) := by
  have hEv : h.evalPost g xMid slot =
      .ok (fun i => (h.fields i g a slot b).words, h.event g a slot b) :=
    (h.evalPost_ok_iff g xMid slot _ _).mpr ⟨a, b, hOk, rfl, rfl⟩
  have hp := h.performs bound hPre packet readsMid time
  rw [hEv] at hp
  dsimp only [UpdateNEv.Performs] at hp
  rw [hp, wordStoresN_eq, DeclEvent.emit_eq]
  rfl

/-- **Exact Biconditional Semantics (`run_ok_iff`)**:
    Given `h.prefixStage p s = .ok g sMid` and post-prefix decoding `xMid`,
    `h.run clock p s = .ok () sPost` holds iff `∃ a b, h.PostOk g xMid slot a b ∧ sPost = h.postState ...`! -/
theorem run_ok_iff {g : γ} {xMid : Query.Inputs ι} {p : Query.Cursor ι}
    {s sMid w sPost : SvmState} {clock : SolanaM UInt64} {slot : UInt64}
    (bound : h.Bounded g)
    (hPre : h.prefixStage p s = .ok g sMid)
    (packet : p.ix.len.toNat = xMid.ix.size)
    (readsMid : len.toNat ≤ xMid.ix.size → Query.Decodes len.toNat xMid p sMid)
    (time : clock sMid = .ok slot w) :
    h.run clock p s = .ok () sPost ↔
      ∃ a b, h.PostOk g xMid slot a b ∧ sPost = h.postState p w g a slot b := by
  constructor
  · intro hRun
    have hp := h.performs bound hPre packet readsMid time
    cases hEv : h.evalPost g xMid slot with
    | error e =>
      rw [hEv] at hp
      obtain ⟨t, hErr⟩ := hp
      rw [hRun] at hErr
      cases hErr
    | ok pair =>
      rcases pair with ⟨fs, ev⟩
      rw [hEv] at hp
      dsimp only [UpdateNEv.Performs] at hp
      rw [wordStoresN_eq, DeclEvent.emit_eq] at hp
      rw [hRun] at hp
      cases hp
      obtain ⟨a, b, hOk, rfl, rfl⟩ := (h.evalPost_ok_iff g xMid slot fs ev).mp hEv
      exact ⟨a, b, hOk, rfl⟩
  · rintro ⟨a, b, hOk, rfl⟩
    exact h.run_ok_of_postOk bound hPre packet readsMid time hOk

/-- Bundled backward extraction result from `h.run clock p s = .ok () sPost`. -/
structure RunOkResult (p : Query.Cursor ι) (w sPost : SvmState)
    (g : γ) (xMid : Query.Inputs ι) (slot : UInt64) (a : α) (b : β) : Prop where
  postOk : h.PostOk g xMid slot a b
  state  : sPost = h.postState p w g a slot b
  mem    : sPost.mem = (writeWordsN k (h.targetPtrs p) (fun i => (h.fields i g a slot b).words) w).mem
  logs   : sPost.logs = (h.event g a slot b).applyLogs w.logs
  metaEq : StageMetaEq w sPost

theorem run_ok_elim {g : γ} {xMid : Query.Inputs ι} {p : Query.Cursor ι}
    {s sMid w sPost : SvmState} {clock : SolanaM UInt64} {slot : UInt64}
    (bound : h.Bounded g)
    (hPre : h.prefixStage p s = .ok g sMid)
    (packet : p.ix.len.toNat = xMid.ix.size)
    (readsMid : len.toNat ≤ xMid.ix.size → Query.Decodes len.toNat xMid p sMid)
    (time : clock sMid = .ok slot w)
    (hRun : h.run clock p s = .ok () sPost) :
    ∃ a b, h.RunOkResult p w sPost g xMid slot a b := by
  obtain ⟨a, b, hOk, rfl⟩ := (h.run_ok_iff bound hPre packet readsMid time).mp hRun
  refine ⟨a, b, hOk, rfl, rfl, ?_, ?_⟩
  · simp [postState, DeclEvent.nextState, writeWordsN_logs_eq]
  · exact StageMetaEq.trans (writeWordsN_metaEq k _ _ w) (declEvent_nextState_metaEq _ _)

/-- Split any successful `h.run clock p s = .ok () sPost` into its prefix output `(g, sMid)`
    and post-stage execution `(h.postHandler g).run clock p sMid = .ok () sPost`. -/
theorem run_ok_split {p : Query.Cursor ι} {s sPost : SvmState} {clock : SolanaM UInt64}
    (hRun : h.run clock p s = .ok () sPost) :
    ∃ g sMid, h.prefixStage p s = .ok g sMid ∧ (h.postHandler g).run clock p sMid = .ok () sPost := by
  unfold run at hRun
  simp only [Bind.bind, SolanaM.bind] at hRun
  cases hPre : h.prefixStage p s with
  | err e t =>
    rw [hPre] at hRun
    cases hRun
  | ok g sMid =>
    rw [hPre] at hRun
    exact ⟨g, sMid, rfl, hRun⟩

/-! ### 4. Unified Frame & Contract Composition (`stage_frame`, `verify_post_stage_contract`) -/

/-- **Unified `MemStackOr` Frame Composition (`stage_frame`)**:
    Composes prefix `MemStackOr s₀ sMid Wpre`, clock `MemStackOr sMid w (fun _ => False)`,
    and post-stage `writeWordsN` footprint into ONE `MemStackOr` from `s₀` to `sPost`. -/
theorem stage_frame {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {b : TxSlotBundle c ms sg ix pid ms.length} {index : ι → Fin ms.length}
    {g : γ} {xMid : Query.Inputs ι} {s₀ s sMid w sPost : SvmState}
    {clock : SolanaM UInt64} {slot : UInt64} {Wpre : Ptr → Prop}
    (bound : h.Bounded g)
    (hPre : h.prefixStage (slotCursor b index) s = .ok g sMid)
    (hPreFrame : MemStackOr s₀ sMid Wpre)
    (hClockMem : MemStackOr sMid w (fun _ => False))
    (packet : (slotCursor b index).ix.len.toNat = xMid.ix.size)
    (readsMid : len.toNat ≤ xMid.ix.size → Query.Decodes len.toNat xMid (slotCursor b index) sMid)
    (time : clock sMid = .ok slot w)
    (hNd : ∀ i : Fin k, b.nonDup (index (h.targets i)) = true)
    (hFit : ∀ a bVal, h.PostOk g xMid slot a bVal →
      ∀ i : Fin k, Contract.Fits (b.acct (index (h.targets i))).data.size
        (h.fields i g a slot bVal).words)
    (hRun : h.run clock (slotCursor b index) s = .ok () sPost) :
    MemStackOr s₀ sPost (fun x => Wpre x ∨ dirtyData b (slotsListN k fun i => index (h.targets i)) x) := by
  obtain ⟨a, bVal, res⟩ := h.run_ok_elim bound hPre packet readsMid time hRun
  have hWrite : MemStackOr w (writeWordsN k (fun i => b.dataPtr (index (h.targets i)))
      (fun i => (h.fields i g a slot bVal).words) w)
      (dirtyData b (slotsListN k fun i => index (h.targets i))) :=
    writeWordsN_memStackOr (b := b) (fun i => index (h.targets i))
      (fun i => (h.fields i g a slot bVal).words) w hNd (hFit a bVal res.postOk)
  have hPostMem : MemStackOr w sPost (dirtyData b (slotsListN k fun i => index (h.targets i))) := by
    intro x hx
    rw [res.mem]
    exact hWrite x hx
  have hMidPost := MemStackOr.stack_then hClockMem hPostMem
  exact hPreFrame.trans hMidPost

/-- Specialized `dirtyData` frame composition when the prefix writes slots `preDirty`:
    yields ONE unified `MemStackOr s₀ sPost (dirtyData b (preDirty ++ targetSlots))`. -/
theorem stage_frame_dirty {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {b : TxSlotBundle c ms sg ix pid ms.length} {index : ι → Fin ms.length}
    {g : γ} {xMid : Query.Inputs ι} {s₀ s sMid w sPost : SvmState}
    {clock : SolanaM UInt64} {slot : UInt64} {preDirty : List (Fin ms.length)}
    (bound : h.Bounded g)
    (hPre : h.prefixStage (slotCursor b index) s = .ok g sMid)
    (hPreFrame : MemStackOr s₀ sMid (dirtyData b preDirty))
    (hClockMem : MemStackOr sMid w (fun _ => False))
    (packet : (slotCursor b index).ix.len.toNat = xMid.ix.size)
    (readsMid : len.toNat ≤ xMid.ix.size → Query.Decodes len.toNat xMid (slotCursor b index) sMid)
    (time : clock sMid = .ok slot w)
    (hNd : ∀ i : Fin k, b.nonDup (index (h.targets i)) = true)
    (hFit : ∀ a bVal, h.PostOk g xMid slot a bVal →
      ∀ i : Fin k, Contract.Fits (b.acct (index (h.targets i))).data.size
        (h.fields i g a slot bVal).words)
    (hRun : h.run clock (slotCursor b index) s = .ok () sPost) :
    MemStackOr s₀ sPost (dirtyData b (preDirty ++ slotsListN k fun i => index (h.targets i))) :=
  (h.stage_frame bound hPre hPreFrame hClockMem packet readsMid time hNd hFit hRun).weaken
    fun _ hx => hx.elim
      (WireAuto.dirtyData_subset_of_mem fun _ hm => List.mem_append_left _ hm)
      (WireAuto.dirtyData_subset_of_mem fun _ hm => List.mem_append_right _ hm)

/-- **Unified Post-Stage Contract Verification (`verify_post_stage_contract`)**:
    Composes a prefix outcome (either prefix rejects OR prefix yields `(g, sMid)` with `xMid`)
    with the declarative post-stage into ONE `Contract.Validates` theorem! -/
theorem verify_post_stage_contract
    {pda : Pubkey → Pubkey → Prop} {scope : Scope} {c : Chain}
    {p : Query.Cursor ι} {s : SvmState} {clock : SolanaM UInt64}
    (contract : Contract)
    (hSpec :
      (∃ e t, h.prefixStage p s = .err e t ∧ ¬ contract.Enabled pda scope c.acctOrEmpty) ∨
      ∃ g sMid w xMid slot,
        h.Bounded g ∧
        h.prefixStage p s = .ok g sMid ∧
        p.ix.len.toNat = xMid.ix.size ∧
        (len.toNat ≤ xMid.ix.size → Query.Decodes len.toNat xMid p sMid) ∧
        clock sMid = .ok slot w ∧
        ((∃ e, h.evalPost g xMid slot = .error e ∧ ¬ contract.Enabled pda scope c.acctOrEmpty) ∨
         (∃ a b, h.PostOk g xMid slot a b ∧
           contract.Enabled pda scope c.acctOrEmpty ∧
           Contract.Encodes c scope (contract.apply c.acctOrEmpty) (h.postState p w g a slot b)))) :
    contract.Validates pda scope c (h.run clock p s) := by
  rcases hSpec with ⟨e, t, hPre, hDis⟩ | ⟨g, sMid, w, xMid, slot, bound, hPre, pkt, readsMid, time, hPost⟩
  · rw [h.run_prefix_error hPre]
    exact .err hDis
  · rcases hPost with ⟨e, hErr, hDis⟩ | ⟨a, b, hOk, hEn, hEnc⟩
    · obtain ⟨t, hRunErr⟩ := h.run_post_error bound hPre pkt readsMid time hErr
      rw [hRunErr]
      exact .err hDis
    · rw [h.run_ok_of_postOk bound hPre pkt readsMid time hOk]
      exact .ok hEn hEnc

/-- Prefix-entrypoint contract verification lifting `verify_post_stage_contract` through
    `parsePrefixStrict n` to `h.entry clock dupErr ACC_MEM_LO st`. -/
theorem verify_post_stage_prefix {n : Nat} (h : VerifiedPostStageN k (Fin n) len γ α β)
    {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (S : StrictInput.Prefix n c ms sg ix pid) {st : SvmState}
    (hMem : st.mem = S.slots.sPre.mem) (dupErr : UInt64) (hLen : n ≤ ms.length)
    {clock : SolanaM UInt64} {pda : Pubkey → Pubkey → Prop} (contract : Contract)
    (hSpec :
      let p := Query.slotCursor S.slots (prefixIndex n hLen)
      (∃ e t, h.prefixStage p st = .err e t ∧ ¬ contract.Enabled pda ⟨pid, ms, sg⟩ c.acctOrEmpty) ∨
      ∃ g sMid w xMid slot,
        h.Bounded g ∧
        h.prefixStage p st = .ok g sMid ∧
        p.ix.len.toNat = xMid.ix.size ∧
        (len.toNat ≤ xMid.ix.size → Query.Decodes len.toNat xMid p sMid) ∧
        clock sMid = .ok slot w ∧
        ((∃ e, h.evalPost g xMid slot = .error e ∧ ¬ contract.Enabled pda ⟨pid, ms, sg⟩ c.acctOrEmpty) ∨
         (∃ a b, h.PostOk g xMid slot a b ∧
           contract.Enabled pda ⟨pid, ms, sg⟩ c.acctOrEmpty ∧
           Contract.Encodes c ⟨pid, ms, sg⟩ (contract.apply c.acctOrEmpty) (h.postState p w g a slot b)))) :
    contract.Validates pda ⟨pid, ms, sg⟩ c (h.entry clock dupErr ACC_MEM_LO st) := by
  have hNd : ∀ j : Fin n, S.slots.nonDup (prefixIndex n hLen j) = true := fun j => S.full _ j.isLt
  have hParse := parsePrefixStrict_valid_mem n dupErr S.slots hLen hNd hMem
  have hEntry : h.entry clock dupErr ACC_MEM_LO st =
      h.run clock (Query.slotCursor S.slots (prefixIndex n hLen)) st := by
    unfold VerifiedPostStageN.entry
    simp only [Bind.bind, SolanaM.bind, hParse]
  rw [hEntry]
  exact h.verify_post_stage_contract contract hSpec

end VerifiedPostStageN

/-! ### 5. Zero-Alloc `unroll_post_stage` Macro (Kernel-`Eq.refl` sBPF Lowering) -/

/-- Flatten a `VerifiedPostStageN` / `VerifiedPostStage` application into straight-line
    zero-allocation `SolanaM`, anchored to the declarative spec by kernel `Eq.refl`. -/
macro "unroll_post_stage " "[" ds:ident,* "]" t:term : term =>
  `(unroll_multi [LeanSVM.Verify.DslPostStage.VerifiedPostStageN.run,
    LeanSVM.Verify.DslPostStage.VerifiedPostStageN.toHandler,
    LeanSVM.Verify.DslPostStage.VerifiedPostStageN.postHandler,
    LeanSVM.Verify.DslPostStage.VerifiedPostStageN.mk0,
    LeanSVM.Verify.DslPostStage.VerifiedPostStageN.mk1,
    LeanSVM.Verify.DslPostStage.VerifiedPostStageN.mk2,
    LeanSVM.Verify.DslPostStage.VerifiedPostStageN.mk3,
    LeanSVM.Verify.DslPostStage.VerifiedPostStageN.mk4,
    $ds,*] $t)

end LeanSVM.Verify.DslPostStage

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslPostStage."
