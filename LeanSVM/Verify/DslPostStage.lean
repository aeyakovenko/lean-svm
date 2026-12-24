import LeanSVM.Verify.DslMultiWrite
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.Hygiene

/-!
What stores and a log line leave as they are: `StageMetaEq` (everything of the state but memory and the log), and the
accounts that were not written (`writeWords_memStackOr`, `writeWordsN_memStackOr`, `memStackOr_dirty_append`).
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

end LeanSVM.Verify.DslPostStage

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslPostStage."
