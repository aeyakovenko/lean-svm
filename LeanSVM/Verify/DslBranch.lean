import LeanSVM.Verify.DslMultiWrite

/-!
Declarative branching combinators on stored state with joined write footprints:
1. Zero-allocation `Writes` / `Scalar` / `Event` combinators (`condWrites`, `whenWrites`,
   `appendWrites`, `condEvent`, `condScalar`) with exact `words`, `emit`, `Contract.Fits`,
   and `Contract.writeWords` case-split lemmas (usable inside `Update`, `Update2`, `UpdateN`).
2. `BranchUpdateN` & `BranchHandlerN` (plus `BranchHandler1`..`BranchHandler4` builders)
   compiling `if cond a slot then ... else ...` directly to zero-alloc `SolanaM` with distinct
   branch result types `β₁`/`β₂`, joined write footprint, `verify_prefix`, and exact case-split
   `backward_ok` separating `cond = true` and `cond = false` post-state equations cleanly.
-/
namespace LeanSVM.Verify.DslBranch
open LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward
open LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.CheckedDispatch
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite

/-! ### 1. Zero-Allocation Branching `Writes`, `Scalar`, and `Event` Combinators -/

theorem wordStores_append (p : Ptr) (ws₁ ws₂ : Contract.Words) (done : SolanaM Unit) :
    wordStores p (ws₁ ++ ws₂) done = wordStores p ws₁ (wordStores p ws₂ done) := by
  induction ws₁ with
  | nil => rfl
  | cons f rest ih => simp only [List.cons_append, wordStores, ih]
theorem writeWords_append (p : Ptr) (st : SvmState) (ws₁ ws₂ : Contract.Words) :
    Contract.writeWords p st (ws₁ ++ ws₂) =
      Contract.writeWords p (Contract.writeWords p st ws₁) ws₂ := by
  induction ws₁ generalizing st with
  | nil => rfl
  | cons f rest ih => exact ih _
/-- Conditional write batch: compiles to `if c then wTrue.emit ... else wFalse.emit ...`
    with zero heap allocation and exact `words` semantics. -/
@[inline] def condWrites (c : Bool) (wTrue wFalse : LeanSVM.Writes) : LeanSVM.Writes :=
  ⟨if c then wTrue.words else wFalse.words,
   fun p done => if c then wTrue.emit p done else wFalse.emit p done,
   fun p done => by
     cases c
     · exact wFalse.valid p done
     · exact wTrue.valid p done⟩
/-- Guarded write batch: emits `w` when `c = true` and performs no stores when `c = false`. -/
@[inline] def whenWrites (c : Bool) (w : LeanSVM.Writes) : LeanSVM.Writes := condWrites c w Writes.nil
/-- Sequential composition of two write batches (e.g. common fields followed by a branch). -/
@[inline] def appendWrites (w₁ w₂ : LeanSVM.Writes) : LeanSVM.Writes :=
  ⟨w₁.words ++ w₂.words, fun p done => w₁.emit p (w₂.emit p done),
   fun p done => by rw [w₁.valid, w₂.valid, wordStores_append]⟩
/-- Conditional event log selection. -/
@[inline] def condEvent (c : Bool) (eTrue eFalse : Event) : Event := if c then eTrue else eFalse
/-- Conditional checked scalar computation compiling directly to `if c then ... else ...`. -/
@[inline] def condScalar {β : Type} (c : Bool) (sTrue sFalse : Scalar β) : Scalar β :=
  ⟨if c then sTrue.run else sFalse.run, if c then sTrue.eval else sFalse.eval,
   fun s => by
     cases c
     · exact sFalse.valid s
     · exact sTrue.valid s⟩

@[simp] theorem condWrites_words_true (wT wF : LeanSVM.Writes) :
    (condWrites true wT wF).words = wT.words := rfl
@[simp] theorem condWrites_words_false (wT wF : LeanSVM.Writes) :
    (condWrites false wT wF).words = wF.words := rfl
@[simp] theorem condWrites_emit_true (wT wF : LeanSVM.Writes) (p : Ptr) (done : SolanaM Unit) :
    (condWrites true wT wF).emit p done = wT.emit p done := rfl
@[simp] theorem condWrites_emit_false (wT wF : LeanSVM.Writes) (p : Ptr) (done : SolanaM Unit) :
    (condWrites false wT wF).emit p done = wF.emit p done := rfl
@[simp] theorem whenWrites_words_true (w : LeanSVM.Writes) :
    (whenWrites true w).words = w.words := rfl
@[simp] theorem whenWrites_words_false (w : LeanSVM.Writes) :
    (whenWrites false w).words = [] := rfl
@[simp] theorem appendWrites_words (w₁ w₂ : LeanSVM.Writes) :
    (appendWrites w₁ w₂).words = w₁.words ++ w₂.words := rfl
@[simp] theorem condScalar_eval_true {β : Type} (sT sF : Scalar β) :
    (condScalar true sT sF).eval = sT.eval := rfl
@[simp] theorem condScalar_eval_false {β : Type} (sT sF : Scalar β) :
    (condScalar false sT sF).eval = sF.eval := rfl

theorem condWrites_fits {n : Nat} {c : Bool} {wT wF : LeanSVM.Writes}
    (hT : c = true → Contract.Fits n wT.words) (hF : c = false → Contract.Fits n wF.words) :
    Contract.Fits n (condWrites c wT wF).words := by
  cases c
  · exact hF rfl
  · exact hT rfl
theorem whenWrites_fits {n : Nat} {c : Bool} {w : LeanSVM.Writes}
    (hW : c = true → Contract.Fits n w.words) : Contract.Fits n (whenWrites c w).words :=
  condWrites_fits hW (fun _ _ hm => nomatch hm)
theorem appendWrites_fits {n : Nat} {w₁ w₂ : LeanSVM.Writes}
    (h₁ : Contract.Fits n w₁.words) (h₂ : Contract.Fits n w₂.words) :
    Contract.Fits n (appendWrites w₁ w₂).words := fun f hf =>
  (List.mem_append.mp hf).elim (h₁ f) (h₂ f)
theorem writeWords_cond (p : Ptr) (st : SvmState) (c : Bool) (wT wF : LeanSVM.Writes) :
    Contract.writeWords p st (condWrites c wT wF).words =
      if c then Contract.writeWords p st wT.words else Contract.writeWords p st wF.words := by
  cases c
  · rfl
  · rfl
theorem writeWords_when (p : Ptr) (st : SvmState) (c : Bool) (w : LeanSVM.Writes) :
    Contract.writeWords p st (whenWrites c w).words =
      if c then Contract.writeWords p st w.words else st := by
  cases c
  · rfl
  · rfl
theorem writeWords_appendWrites (p : Ptr) (st : SvmState) (w₁ w₂ : LeanSVM.Writes) :
    Contract.writeWords p st (appendWrites w₁ w₂).words =
      Contract.writeWords p (Contract.writeWords p st w₁.words) w₂.words :=
  writeWords_append p st w₁.words w₂.words
theorem words_apply_cond (k : Pubkey) (c : Bool) (wT wF : LeanSVM.Writes) (db : AccountDb) :
    (Contract.words k (condWrites c wT wF).words).apply db =
      if c then (Contract.words k wT.words).apply db else (Contract.words k wF.words).apply db := by
  cases c
  · rfl
  · rfl
theorem words_apply_append (k : Pubkey) (ws₁ ws₂ : Contract.Words) (db : AccountDb) :
    (Contract.words k (ws₁ ++ ws₂)).apply db =
      (Contract.words k ws₂).apply ((Contract.words k ws₁).apply db) := by
  induction ws₁ generalizing db with
  | nil => rfl
  | cons _ _ ih => exact ih _

/-! ### 2. Branching Multi-Target Update (`BranchUpdateN`) -/

/-- Query entry snapshot, read clock, branch on stored state (`cond a slot`), run the
    branch-specific scalar computation (`β₁` vs `β₂`), and commit word batches to `k` distinct
    writable program-owned accounts with zero heap allocation. -/
structure BranchUpdateN (k : Nat) (ι : Type) (len : UInt64) (α β₁ β₂ : Type) where
  targets : Fin k → ι
  read : Query ι len.toNat α
  cond : α → UInt64 → Bool
  computeTrue : α → UInt64 → Scalar β₁
  computeFalse : α → UInt64 → Scalar β₂
  fieldsTrue : Fin k → α → UInt64 → β₁ → LeanSVM.Writes
  fieldsFalse : Fin k → α → UInt64 → β₂ → LeanSVM.Writes
  eventTrue : α → UInt64 → β₁ → Event
  eventFalse : α → UInt64 → β₂ → Event

namespace BranchUpdateN
variable {k : Nat} {ι α β₁ β₂ : Type} {len : UInt64} (u : BranchUpdateN k ι len α β₁ β₂)

@[inline] def run (clock : SolanaM UInt64) (p : Cursor ι) : SolanaM Unit := do
  SolanaM.require (p.ix.len >= len) Err.invalidInstructionData
  let a ← u.read.run p
  let slot ← clock
  if u.cond a slot then
    let b₁ ← (u.computeTrue a slot).run
    emitTargets k u.targets (fun i => u.fieldsTrue i a slot b₁) p (u.eventTrue a slot b₁).emit
  else
    let b₂ ← (u.computeFalse a slot).run
    emitTargets k u.targets (fun i => u.fieldsFalse i a slot b₂) p (u.eventFalse a slot b₂).emit

def eval (x : Inputs ι) (slot : UInt64) : Except UInt64 (Fin k → Contract.Words) := do
  if x.ix.size < len.toNat then throw Err.invalidInstructionData
  let a ← u.read.eval x
  if u.cond a slot then
    let b₁ ← (u.computeTrue a slot).eval
    return fun i => (u.fieldsTrue i a slot b₁).words
  else
    let b₂ ← (u.computeFalse a slot).eval
    return fun i => (u.fieldsFalse i a slot b₂).words

def Bounded : Prop := ∀ x : Inputs ι, len.toNat ≤ x.ix.size → u.read.bounded x

def Safe : Prop :=
  ∀ x slot fs, u.eval x slot = .ok fs →
    (∀ i j : Fin k, i ≠ j → x.key (u.targets i) ≠ x.key (u.targets j)) ∧
    ∀ i : Fin k, x.writable (u.targets i) = true ∧ (x.acct (u.targets i)).owner = x.pid ∧
      Contract.Fits (x.acct (u.targets i)).data.size (fs i)

def contract (ks : Fin k → Pubkey) : Except UInt64 (Fin k → Contract.Words) → Contract
  | .error _ => .require false
  | .ok fs => contractN k ks fs

def model (x : Inputs ι) (slot : UInt64) : Contract :=
  contract (fun i => x.key (u.targets i)) (u.eval x slot)

theorem eval_ok (x : Inputs ι) (slot : UInt64) (fs : Fin k → Contract.Words) :
    u.eval x slot = .ok fs ↔ len.toNat ≤ x.ix.size ∧
      ∃ v, u.read.eval x = .ok v ∧
        ((u.cond v slot = true ∧ ∃ b₁, (u.computeTrue v slot).eval = .ok b₁ ∧
            (fun i => (u.fieldsTrue i v slot b₁).words) = fs) ∨
         (u.cond v slot = false ∧ ∃ b₂, (u.computeFalse v slot).eval = .ok b₂ ∧
            (fun i => (u.fieldsFalse i v slot b₂).words) = fs)) := by
  unfold eval
  split
  · rename_i short
    simp only [Nat.not_le.mpr short, false_and]
    exact iff_false_intro fun h => by cases h
  rename_i fits
  simp only [Nat.le_of_not_lt fits, true_and, succeeds_bind]
  constructor
  · rintro ⟨v, hv, hBr⟩
    refine ⟨v, hv, ?_⟩
    cases hC : u.cond v slot
    · rw [hC] at hBr
      simp only [Bool.false_eq_true, ↓reduceIte, succeeds_bind, Pure.pure, Except.pure,
        Except.ok.injEq] at hBr
      exact Or.inr ⟨rfl, hBr⟩
    · rw [hC] at hBr
      simp only [↓reduceIte, succeeds_bind, Pure.pure, Except.pure, Except.ok.injEq] at hBr
      exact Or.inl ⟨rfl, hBr⟩
  · rintro ⟨v, hv, (⟨hC, b₁, hb₁, hFs⟩ | ⟨hC, b₂, hb₂, hFs⟩)⟩
    · refine ⟨v, hv, ?_⟩
      simp only [hC, ↓reduceIte, succeeds_bind, Pure.pure, Except.pure, Except.ok.injEq]
      exact ⟨b₁, hb₁, hFs⟩
    · refine ⟨v, hv, ?_⟩
      simp only [hC, Bool.false_eq_true, ↓reduceIte, succeeds_bind, Pure.pure, Except.pure,
        Except.ok.injEq]
      exact ⟨b₂, hb₂, hFs⟩

theorem foreign (x : Inputs ι) (slot : UInt64) {owner pid : Pubkey} (ne : pid ≠ owner) :
    (u.model x slot).Foreign owner pid := by
  unfold model
  cases u.eval x slot with
  | error => exact ne
  | ok fs => exact contractNGo_foreign ne k _ fs (.require true) ne

def Performs (out : SvmStep Unit) (w : SvmState) (ps : Fin k → Ptr) :
    Except UInt64 (Fin k → Contract.Words) → Prop
  | .error e => ∃ t, out = .err e t
  | .ok fs => ∃ event : Event, out = wordStoresN k ps fs event.emit w

theorem performs (bound : u.Bounded) {x : Inputs ι} {p : Cursor ι} {s w : SvmState}
    {clock : SolanaM UInt64} {slot : UInt64} (packet : p.ix.len.toNat = x.ix.size)
    (reads : len.toNat ≤ x.ix.size → Decodes len.toNat x p s) (time : clock s = .ok slot w) :
    Performs (u.run clock p s) w (fun i => AccountView.dataPtr (p.slot (u.targets i))) (u.eval x slot) := by
  have enough : decide (p.ix.len ≥ len) = true ↔ len.toNat ≤ x.ix.size := by
    rw [decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le, packet]
  unfold run eval
  by_cases h : len.toNat ≤ x.ix.size
  · simp only [SolanaM.require, enough.mpr h, Nat.not_lt.mpr h, ↓reduceIte, Bind.bind, SolanaM.bind,
      Pure.pure, SolanaM.pure, u.read.valid (reads h) (bound x h), Except.bind, result]
    cases hq : u.read.eval x with
    | error => exact ⟨s, rfl⟩
    | ok a =>
      simp only [time]
      cases hC : u.cond a slot
      · simp only [Bool.false_eq_true, ↓reduceIte]
        simp only [SolanaM.bind, Scalar.valid]
        cases hc : (u.computeFalse a slot).eval with
        | error => exact ⟨w, rfl⟩
        | ok b₂ =>
          refine ⟨u.eventFalse a slot b₂, ?_⟩
          dsimp only [result]
          rw [emitTargets_valid]
      · simp only [↓reduceIte]
        simp only [SolanaM.bind, Scalar.valid]
        cases hc : (u.computeTrue a slot).eval with
        | error => exact ⟨w, rfl⟩
        | ok b₁ =>
          refine ⟨u.eventTrue a slot b₁, ?_⟩
          dsimp only [result]
          rw [emitTargets_valid]
  · simp only [SolanaM.require, mt enough.mp h, Nat.lt_of_not_ge h, ↓reduceIte]
    exact ⟨s, rfl⟩

theorem run_error (bound : u.Bounded) {x : Inputs ι} {p : Cursor ι} {s w : SvmState}
    {clock : SolanaM UInt64} {slot e : UInt64} (packet : p.ix.len.toNat = x.ix.size)
    (reads : len.toNat ≤ x.ix.size → Decodes len.toNat x p s) (time : clock s = .ok slot w)
    (err : u.eval x slot = .error e) : ∃ t, u.run clock p s = .err e t := by
  have h := u.performs bound packet reads time
  rwa [err] at h

def Written (x : Inputs ι) (slot : UInt64) (ps : Fin k → Ptr) (st t : SvmState) : Prop :=
  ∃ fs w, u.eval x slot = .ok fs ∧ MemStackOr st w (fun _ => False) ∧ t.mem = (writeWordsN k ps fs w).mem

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

theorem enabled (safe : u.Safe) (index : ι → Fin ms.length) (slot : UInt64) :
    let x := inputs c ms sg ix pid index
    (u.model x slot).Enabled (fun _ _ => False) ⟨pid, ms, sg⟩ c.acctOrEmpty ↔ ∃ fs, u.eval x slot = .ok fs := by
  let x := inputs c ms sg ix pid index
  dsimp only [model]
  cases eq : u.eval (inputs c ms sg ix pid index) slot with
  | error => simp [contract, Contract.Enabled]
  | ok fs =>
    obtain ⟨hDist, hOk⟩ := safe x slot fs eq
    exact ⟨fun _ => ⟨fs, rfl⟩, fun _ => contractNGo_enabled k _ fs (.require true) rfl (fun _ => rfl) hDist hOk⟩

open Contract in
theorem verifySlots (safe : u.Safe) (bound : u.Bounded) (b : TxSlotBundle c ms sg ix pid ms.length)
    (index : ι → Fin ms.length) (full : ∀ j, b.nonDup (index j) = true) (sp slot : UInt64)
    {clock : SolanaM UInt64} {w : SvmState} {prog : SolanaM Unit}
    (time : TxExecState (fun _ => False) clock { b.sPre with stackSp := sp } slot w)
    (route : prog { b.sPre with stackSp := sp } =
      u.run clock (slotCursor b index) { b.sPre with stackSp := sp }) :
    let idx := fun i => index (u.targets i)
    let x := inputs c ms sg ix pid index
    Verified (u.model x slot) (fun _ _ => False) ⟨pid, ms, sg⟩ c { b.sPre with stackSp := sp }
      prog (dirtyData b (slotsListN k idx)) (u.Written x slot (fun i => b.dataPtr (idx i)) b.sPre) := by
  let idx := fun i => index (u.targets i)
  let x := inputs c ms sg ix pid index
  let st := { b.sPre with stackSp := sp }
  have result : Performs (prog st) w (fun i => b.dataPtr (idx i)) (u.eval x slot) :=
    route ▸ u.performs bound (p := slotCursor b index) (x := x) b.ixSlice_len_toNat
      (decodeSlots b index full (MemStackOr.refl _ _)) time.run
  dsimp only [model]
  cases eq : u.eval (inputs c ms sg ix pid index) slot with
  | error e =>
    rw [show u.eval x slot = _ from eq] at result
    obtain ⟨t, err⟩ := result
    have dis : ¬ (contract (fun i => b.key (idx i)) (.error e)).Enabled
        (fun _ _ => False) ⟨pid, ms, sg⟩ c.acctOrEmpty := by simp [contract, Enabled]
    exact ⟨err ▸ .err dis, fun h => False.elim (dis h)⟩
  | ok fs =>
    rw [show u.eval x slot = _ from eq] at result
    obtain ⟨event, ok⟩ := result
    obtain ⟨hDist, hOk⟩ := safe x slot fs eq
    obtain ⟨tPost, hLog, hMem⟩ := Contract.logged event.id event.a event.b event.c event.d
      (writeWordsN k (fun i => b.dataPtr (idx i)) fs w)
    let cont := wordStoresN k (fun i => b.dataPtr (idx i)) fs event.emit
    have runAll := fwd_bind (f := fun _ => cont) time
      (run_storesN k idx fs (fun i => full (u.targets i)) (fun i => (hOk i).2.2) hLog)
    have exec : TxExecState (dirtyData b (slotsListN k idx)) prog st () tPost :=
      { runAll.weaken fun _ hx => hx.elim False.elim id with
        run := ok.trans ((CheckedDispatch.bind_ok (f := fun _ => cont) time.run).symm.trans runAll.run) }
    have bytes := encode_wordsN (s := ⟨pid, ms, sg⟩) (b := b)
      (fun i => full (u.targets i)) hDist (fun i => (hOk i).2.2) time.mem hMem
    have en : (contract (fun i => b.key (idx i)) (.ok fs)).Enabled
        (fun _ _ => False) ⟨pid, ms, sg⟩ c.acctOrEmpty := by
      have h := (u.enabled safe index slot).mpr ⟨fs, eq⟩
      dsimp only [model] at h
      rwa [eq] at h
    exact ⟨exec.run ▸ .ok en bytes, fun _ => ⟨(), tPost, exec, fs, w, eq, time.mem, hMem⟩⟩

theorem verify (safe : u.Safe) (bound : u.Bounded) (S : LocalTxSetup c ms sg ix pid)
    (index : ι → Fin ms.length) (sp slot : UInt64) {clock : SolanaM UInt64} {w : SvmState}
    {prog : SolanaM Unit} (time : TxExecState (fun _ => False) clock { S.slots.sPre with stackSp := sp } slot w)
    (route : prog { S.slots.sPre with stackSp := sp } =
      u.run clock (cursor S index) { S.slots.sPre with stackSp := sp }) :
    Verified (u.model (inputs c ms sg ix pid index) slot) (fun _ _ => False) ⟨pid, ms, sg⟩ c
      { S.slots.sPre with stackSp := sp } prog (dirtyData S.slots (slotsListN k fun i => index (u.targets i)))
      (u.Written (inputs c ms sg ix pid index) slot (fun i => S.slots.dataPtr (index (u.targets i))) S.slots.sPre) :=
  verifySlots u safe bound S.slots index (fun _ => S.nonDup _) sp slot time route

theorem ledger {pda : Pubkey → Pubkey → Prop} {s : Scope} {next : Chain} {ok : Bool} (x : Inputs ι)
    (slot : UInt64) (run : (u.model x slot).Outcome pda s c ok next.accts)
    (token : s.program ≠ splTokenProgId) (initial : LedgerFunds c) : LedgerFunds next :=
  run.ledger (u.foreign x slot token) initial
end BranchUpdateN

/-! ### 3. Declarative `BranchHandlerN` & Exact Case-Split `backward_ok` -/

/-- Declarative `k`-target branching verified handler compiling directly to `BranchUpdateN`. -/
structure BranchHandlerN (k : Nat) (ι : Type) (len : UInt64) (α β₁ β₂ : Type) where
  targets : Fin k → ι
  specs : List (ι × AccountSpec ι)
  distinct : List (ι × ι) := []
  errAlias : UInt64 := Err.invalidAccountData
  read : Query ι len.toNat α
  cond : α → UInt64 → Bool
  computeTrue : α → UInt64 → Scalar β₁
  computeFalse : α → UInt64 → Scalar β₂
  fieldsTrue : Fin k → α → UInt64 → β₁ → LeanSVM.Writes
  fieldsFalse : Fin k → α → UInt64 → β₂ → LeanSVM.Writes
  eventTrue : α → UInt64 → β₁ → Event
  eventFalse : α → UInt64 → β₂ → Event

namespace BranchHandlerN
variable {k : Nat} {ι α β₁ β₂ : Type} {len : UInt64} (h : BranchHandlerN k ι len α β₁ β₂)

@[inline] def toUpdate : BranchUpdateN k ι len α β₁ β₂ :=
  ⟨h.targets, guardedRead h.specs h.errAlias h.distinct h.read, h.cond,
    h.computeTrue, h.computeFalse, h.fieldsTrue, h.fieldsFalse, h.eventTrue, h.eventFalse⟩
@[inline] def run (clock : SolanaM UInt64) (p : Cursor ι) : SolanaM Unit := h.toUpdate.run clock p
def model (x : Inputs ι) (slot : UInt64) : Contract := h.toUpdate.model x slot
@[inline] def entry {n : Nat} (h : BranchHandlerN k (Fin n) len α β₁ β₂)
    (clock : SolanaM UInt64) (dupErr : UInt64 := Err.invalidAccountData) (input : Ptr) : SolanaM Unit := do
  let cur ← parsePrefixStrict n input dupErr
  h.run clock cur

theorem bounded (hWf : ∀ p ∈ h.specs, p.2.WellFormed)
    (hRead : ∀ x, len.toNat ≤ x.ix.size → (∀ p ∈ h.specs, p.2.Sat x p.1) →
      (∀ p ∈ h.distinct, x.key p.1 ≠ x.key p.2) → h.read.bounded x) : h.toUpdate.Bounded :=
  guardedRead_bounded h.specs h.errAlias h.distinct h.read hWf hRead

theorem safe {tSpecs : Fin k → AccountSpec ι}
    (hDist : ∀ i j : Fin k, i ≠ j →
      (h.targets i, h.targets j) ∈ h.distinct ∨ (h.targets j, h.targets i) ∈ h.distinct)
    (hMem : ∀ i : Fin k, (h.targets i, tSpecs i) ∈ h.specs)
    (hWr : ∀ i : Fin k, (tSpecs i).writable = true) (hOwn : ∀ i : Fin k, (tSpecs i).owner = .program)
    (hTrue : ∀ x a slot b₁, len.toNat ≤ x.ix.size → (∀ p ∈ h.specs, p.2.Sat x p.1) →
      (∀ p ∈ h.distinct, x.key p.1 ≠ x.key p.2) → h.read.eval x = .ok a → h.cond a slot = true →
      (h.computeTrue a slot).eval = .ok b₁ →
      ∀ i : Fin k, Contract.Fits (tSpecs i).minSize.toNat (h.fieldsTrue i a slot b₁).words)
    (hFalse : ∀ x a slot b₂, len.toNat ≤ x.ix.size → (∀ p ∈ h.specs, p.2.Sat x p.1) →
      (∀ p ∈ h.distinct, x.key p.1 ≠ x.key p.2) → h.read.eval x = .ok a → h.cond a slot = false →
      (h.computeFalse a slot).eval = .ok b₂ →
      ∀ i : Fin k, Contract.Fits (tSpecs i).minSize.toNat (h.fieldsFalse i a slot b₂).words) :
    h.toUpdate.Safe := by
  intro x slot fs hOk
  rw [BranchUpdateN.eval_ok] at hOk
  obtain ⟨hIx, a, hFull, hBr⟩ := hOk
  obtain ⟨hSatAll, hDistAll, hReadOk⟩ := (guardedRead_eval_ok_iff h.specs h.errAlias h.distinct h.read x a).mp hFull
  refine ⟨fun i j hij => (hDist i j hij).elim (hDistAll _) fun hm => (hDistAll _ hm).symm, fun i => ?_⟩
  have hSat := hSatAll (h.targets i, tSpecs i) (hMem i)
  have hOwnEq : (x.acct (h.targets i)).owner = x.pid := by simpa [hOwn i] using hSat.owner
  rcases hBr with ⟨hC, b₁, hComp, rfl⟩ | ⟨hC, b₂, hComp, rfl⟩
  · exact ⟨hSat.writable (hWr i), hOwnEq,
      hSat.fitsWords (hTrue x a slot b₁ hIx hSatAll hDistAll hReadOk hC hComp i)⟩
  · exact ⟨hSat.writable (hWr i), hOwnEq,
      hSat.fitsWords (hFalse x a slot b₂ hIx hSatAll hDistAll hReadOk hC hComp i)⟩

/-- Existential-free branching post-specification separating `cond = true` and `cond = false`. -/
def PostSpec (x : Inputs ι) (slot : UInt64) (w post : SvmState) (ps : Fin k → Ptr) : Prop :=
  len.toNat ≤ x.ix.size ∧ (∀ q ∈ h.specs, q.2.Sat x q.1) ∧ (∀ q ∈ h.distinct, x.key q.1 ≠ x.key q.2) ∧
  match h.read.eval x with
  | .error _ => False
  | .ok a =>
    if h.cond a slot then
      match (h.computeTrue a slot).eval with
      | .error _ => False
      | .ok b₁ => post.mem = (writeWordsN k ps (fun i => (h.fieldsTrue i a slot b₁).words) w).mem
    else
      match (h.computeFalse a slot).eval with
      | .error _ => False
      | .ok b₂ => post.mem = (writeWordsN k ps (fun i => (h.fieldsFalse i a slot b₂).words) w).mem

theorem PostSpec.on_true {h : BranchHandlerN k ι len α β₁ β₂} {x : Inputs ι} {slot : UInt64}
    {w post : SvmState} {ps : Fin k → Ptr} {a : α}
    (hP : h.PostSpec x slot w post ps) (hR : h.read.eval x = .ok a) (hC : h.cond a slot = true) :
    match (h.computeTrue a slot).eval with
    | .error _ => False
    | .ok b₁ => post.mem = (writeWordsN k ps (fun i => (h.fieldsTrue i a slot b₁).words) w).mem := by
  have hM := hP.2.2.2
  simp only [hR, hC, ↓reduceIte] at hM
  exact hM
theorem PostSpec.on_false {h : BranchHandlerN k ι len α β₁ β₂} {x : Inputs ι} {slot : UInt64}
    {w post : SvmState} {ps : Fin k → Ptr} {a : α}
    (hP : h.PostSpec x slot w post ps) (hR : h.read.eval x = .ok a) (hC : h.cond a slot = false) :
    match (h.computeFalse a slot).eval with
    | .error _ => False
    | .ok b₂ => post.mem = (writeWordsN k ps (fun i => (h.fieldsFalse i a slot b₂).words) w).mem := by
  have hM := hP.2.2.2
  simp only [hR, hC, Bool.false_eq_true, ↓reduceIte] at hM
  exact hM
theorem backward_ok (bound : h.toUpdate.Bounded) {x : Inputs ι} {cur : Cursor ι} {s w post : SvmState}
    {clock : SolanaM UInt64} {slot : UInt64} (packet : cur.ix.len.toNat = x.ix.size)
    (reads : len.toNat ≤ x.ix.size → Decodes len.toNat x cur s) (time : clock s = .ok slot w)
    (hOk : h.run clock cur s = .ok () post) :
    h.PostSpec x slot w post (fun i => AccountView.dataPtr (cur.slot (h.targets i))) := by
  have hPerf := h.toUpdate.performs bound packet reads time
  cases hEv : h.toUpdate.eval x slot with
  | error _ =>
    rw [hEv] at hPerf
    obtain ⟨_, hErr⟩ := hPerf
    rw [show h.toUpdate.run clock cur s = .ok () post from hOk] at hErr
    cases hErr
  | ok fs =>
    rw [hEv] at hPerf
    obtain ⟨_, hRun⟩ := hPerf
    obtain ⟨hIx, a, hFull, hBr⟩ := (h.toUpdate.eval_ok x slot fs).mp hEv
    obtain ⟨hSat, hDist, hRead⟩ := (guardedRead_eval_ok_iff h.specs h.errAlias h.distinct h.read x a).mp hFull
    rw [show h.toUpdate.run clock cur s = .ok () post from hOk] at hRun
    refine ⟨hIx, hSat, hDist, ?_⟩
    simp only [hRead]
    rcases hBr with ⟨hC, b₁, hComp, hFs⟩ | ⟨hC, b₂, hComp, hFs⟩
    · dsimp only [toUpdate] at hC hComp hFs
      simp only [hC, ↓reduceIte, hComp]
      simpa [toUpdate, hFs] using event_emit_ok_mem (wordStoresN_ok_tail hRun.symm)
    · dsimp only [toUpdate] at hC hComp hFs
      simp only [hC, Bool.false_eq_true, ↓reduceIte, hComp]
      simpa [toUpdate, hFs] using event_emit_ok_mem (wordStoresN_ok_tail hRun.symm)
theorem run_error (bound : h.toUpdate.Bounded) {x : Inputs ι} {cur : Cursor ι} {s w : SvmState}
    {clock : SolanaM UInt64} {slot e : UInt64} (packet : cur.ix.len.toNat = x.ix.size)
    (reads : len.toNat ≤ x.ix.size → Decodes len.toNat x cur s) (time : clock s = .ok slot w)
    (err : h.toUpdate.eval x slot = .error e) : ∃ t, h.run clock cur s = .err e t :=
  h.toUpdate.run_error bound packet reads time err
section ChainExtractors
variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  {s : Scope} {pda : Pubkey → Pubkey → Prop} {ok : Bool} {result : Pubkey → Option ChainAcct}
theorem backward_ok_prefix {n : Nat} (h : BranchHandlerN k (Fin n) len α β₁ β₂) (bound : h.toUpdate.Bounded)
    (b : TxSlotBundle c ms sg ix pid ms.length) (hCpi : VerifyCpiHandler) (sp dupErr : UInt64)
    (hLen : n ≤ ms.length) (hNd : ∀ j : Fin n, b.nonDup (prefixIndex n hLen j) = true)
    {clock : SolanaM UInt64} {slot : UInt64} {w post : SvmState}
    (time : clock { b.sPreCpi hCpi with stackSp := sp } = .ok slot w)
    (hOk : h.entry clock dupErr ACC_MEM_LO { b.sPreCpi hCpi with stackSp := sp } = .ok () post) :
    h.PostSpec (inputs c ms sg ix pid (prefixIndex n hLen)) slot w post
      (fun i => b.dataPtr (prefixIndex n hLen (h.targets i)).val) := by
  let st := { b.sPreCpi hCpi with stackSp := sp }
  let idx := prefixIndex n hLen
  unfold entry at hOk
  rw [bind_ok (parsePrefixStrict_valid_mem (s := st) n dupErr b hLen hNd rfl)] at hOk
  have hPtr : (fun i => AccountView.dataPtr ((slotCursor b idx).slot (h.targets i))) =
      (fun i => b.dataPtr (idx (h.targets i)).val) := rfl
  exact hPtr ▸ h.backward_ok bound b.ixSlice_len_toNat
    (fun hIx => decodeSlots b idx hNd (memStackOr_sPreCpi b hCpi sp) hIx) time hOk

theorem protects {owner : Pubkey} (x : Inputs ι) (slot : UInt64)
    (step : (h.model x slot).Outcome pda s c ok result) (other : s.program ≠ owner)
    (live : ∀ q, metaIsWritable s.metas q = true → ∀ r, c.accts q = some r → r.lamports ≠ 0) :
    Contract.Protects owner c result := step.protects (h.toUpdate.foreign x slot other) live

theorem nonTarget_apply_eq (x : Inputs ι) (slot : UInt64) (db : AccountDb) {q : Pubkey}
    (ne : ∀ i : Fin k, q ≠ x.key (h.targets i)) : (h.model x slot).apply db q = db q := by
  unfold model BranchUpdateN.model
  cases h.toUpdate.eval x slot with
  | error => rfl
  | ok fs => exact contractN_other ne

theorem nonTarget_unchanged {q : Pubkey} (x : Inputs ι) (slot : UInt64)
    (step : (h.model x slot).Outcome pda s c ok result) (ne : ∀ i : Fin k, q ≠ x.key (h.targets i))
    (live : ∀ r, c.accts q = some r → r.lamports ≠ 0) : result q = c.accts q :=
  outcome_unchanged_of_apply_eq step (h.nonTarget_apply_eq x slot c.acctOrEmpty ne) live

theorem verify_prefix {n : Nat} (h : BranchHandlerN k (Fin n) len α β₁ β₂) (safe : h.toUpdate.Safe)
    (bound : h.toUpdate.Bounded) (S : StrictInput.Prefix n c ms sg ix pid) (dupErr sp slot : UInt64)
    (hLen : n ≤ ms.length) {clock : SolanaM UInt64} {w : SvmState}
    (time : TxExecState (fun _ => False) clock { S.slots.sPre with stackSp := sp } slot w) :
    let idx := prefixIndex n hLen
    let tIdx := fun i => idx (h.targets i)
    Verified (h.model (inputs c ms sg ix pid idx) slot) (fun _ _ => False) ⟨pid, ms, sg⟩ c
      { S.slots.sPre with stackSp := sp } (h.entry clock dupErr ACC_MEM_LO)
      (dirtyData S.slots (slotsListN k tIdx))
      (h.toUpdate.Written (inputs c ms sg ix pid idx) slot (fun i => S.slots.dataPtr (tIdx i)) S.slots.sPre) :=
  h.toUpdate.verifySlots safe bound S.slots (prefixIndex n hLen) (fun j => S.full _ j.isLt) sp slot time (by
    dsimp only [entry]
    rw [bind_ok (parsePrefixStrict_valid_mem (s := { S.slots.sPre with stackSp := sp })
      n dupErr S.slots hLen (fun j => S.full _ j.isLt) rfl)]
    rfl)

theorem checked_result {n : Nat} {sz hex} (h : BranchHandlerN k (Fin n) len α β₁ β₂)
    (art : LeanSVM.Compiler.CheckedArtifact sz hex)
    {lowerPriv : LeanSVM.Compiler.LowerObservation.Input → Ptr → Prop}
    {xIn : LeanSVM.Compiler.LowerObservation.Input} (safe : h.toUpdate.Safe) (bound : h.toUpdate.Bounded)
    (S : StrictInput.Prefix n c ms sg ix pid) (dupErr sp slot : UInt64) (hLen : n ≤ ms.length)
    {clock : SolanaM UInt64} {w : SvmState}
    (time : TxExecState (fun _ => False) clock { S.slots.sPre with stackSp := sp } slot w)
    (ptr : xIn.ptr = ACC_MEM_LO)
    (obs : CheckedCursorRuntimeObligations art (h.entry clock dupErr) lowerPriv xIn
        { S.slots.sPre with stackSp := sp } ∨
      CheckedProgramAuto.DirectRuntimeObligations art (h.entry clock dupErr) lowerPriv xIn
        { S.slots.sPre with stackSp := sp }) :
    Contract.CheckedResult art xIn (h.model (inputs c ms sg ix pid (prefixIndex n hLen)) slot)
      (fun _ _ => False) ⟨pid, ms, sg⟩ c :=
  (ptr.symm ▸ (h.verify_prefix safe bound S dupErr sp slot hLen time).valid).checked_result art obs S.bounds
end ChainExtractors
end BranchHandlerN

/-! ### 4. Ergonomic `BranchHandler1`..`BranchHandler4` Builders -/

@[inline] def vec1 {α : Type} (a₀ : α) : Fin 1 → α
  | ⟨0, _⟩ => a₀
@[inline] def vec2 {α : Type} (a₀ a₁ : α) : Fin 2 → α
  | ⟨0, _⟩ => a₀ | ⟨1, _⟩ => a₁

abbrev BranchHandler1 := BranchHandlerN 1
abbrev BranchHandler2 := BranchHandlerN 2
abbrev BranchHandler3 := BranchHandlerN 3
abbrev BranchHandler4 := BranchHandlerN 4

@[inline] def BranchHandlerN.mk1 {ι α β₁ β₂ : Type} {len : UInt64} (t₁ : ι)
    (specs : List (ι × AccountSpec ι)) (distinct : List (ι × ι)) (read : Query ι len.toNat α)
    (cond : α → UInt64 → Bool) (cT : α → UInt64 → Scalar β₁) (cF : α → UInt64 → Scalar β₂)
    (fT : α → UInt64 → β₁ → LeanSVM.Writes) (fF : α → UInt64 → β₂ → LeanSVM.Writes)
    (eT : α → UInt64 → β₁ → Event) (eF : α → UInt64 → β₂ → Event)
    (errAlias : UInt64 := Err.invalidAccountData) : BranchHandler1 ι len α β₁ β₂ :=
  ⟨vec1 t₁, specs, distinct, errAlias, read, cond, cT, cF, vec1 fT, vec1 fF, eT, eF⟩
@[inline] def BranchHandlerN.mk2 {ι α β₁ β₂ : Type} {len : UInt64} (t₁ t₂ : ι)
    (specs : List (ι × AccountSpec ι)) (distinct : List (ι × ι)) (read : Query ι len.toNat α)
    (cond : α → UInt64 → Bool) (cT : α → UInt64 → Scalar β₁) (cF : α → UInt64 → Scalar β₂)
    (fT₁ fT₂ : α → UInt64 → β₁ → LeanSVM.Writes) (fF₁ fF₂ : α → UInt64 → β₂ → LeanSVM.Writes)
    (eT : α → UInt64 → β₁ → Event) (eF : α → UInt64 → β₂ → Event)
    (errAlias : UInt64 := Err.invalidAccountData) : BranchHandler2 ι len α β₁ β₂ :=
  ⟨vec2 t₁ t₂, specs, distinct, errAlias, read, cond, cT, cF, vec2 fT₁ fT₂, vec2 fF₁ fF₂, eT, eF⟩
@[inline] def BranchHandlerN.mk3 {ι α β₁ β₂ : Type} {len : UInt64} (t₁ t₂ t₃ : ι)
    (specs : List (ι × AccountSpec ι)) (distinct : List (ι × ι)) (read : Query ι len.toNat α)
    (cond : α → UInt64 → Bool) (cT : α → UInt64 → Scalar β₁) (cF : α → UInt64 → Scalar β₂)
    (fT₁ fT₂ fT₃ : α → UInt64 → β₁ → LeanSVM.Writes)
    (fF₁ fF₂ fF₃ : α → UInt64 → β₂ → LeanSVM.Writes)
    (eT : α → UInt64 → β₁ → Event) (eF : α → UInt64 → β₂ → Event)
    (errAlias : UInt64 := Err.invalidAccountData) : BranchHandler3 ι len α β₁ β₂ :=
  ⟨vec3 t₁ t₂ t₃, specs, distinct, errAlias, read, cond, cT, cF,
    vec3 fT₁ fT₂ fT₃, vec3 fF₁ fF₂ fF₃, eT, eF⟩
@[inline] def BranchHandlerN.mk4 {ι α β₁ β₂ : Type} {len : UInt64} (t₁ t₂ t₃ t₄ : ι)
    (specs : List (ι × AccountSpec ι)) (distinct : List (ι × ι)) (read : Query ι len.toNat α)
    (cond : α → UInt64 → Bool) (cT : α → UInt64 → Scalar β₁) (cF : α → UInt64 → Scalar β₂)
    (fT₁ fT₂ fT₃ fT₄ : α → UInt64 → β₁ → LeanSVM.Writes)
    (fF₁ fF₂ fF₃ fF₄ : α → UInt64 → β₂ → LeanSVM.Writes)
    (eT : α → UInt64 → β₁ → Event) (eF : α → UInt64 → β₂ → Event)
    (errAlias : UInt64 := Err.invalidAccountData) : BranchHandler4 ι len α β₁ β₂ :=
  ⟨vec4 t₁ t₂ t₃ t₄, specs, distinct, errAlias, read, cond, cT, cF,
    vec4 fT₁ fT₂ fT₃ fT₄, vec4 fF₁ fF₂ fF₃ fF₄, eT, eF⟩
theorem vec1_0 {α : Type} (a₀ : α) : vec1 a₀ 0 = a₀ := rfl
theorem vec2_0 {α : Type} (a₀ a₁ : α) : vec2 a₀ a₁ 0 = a₀ := rfl
theorem vec2_1 {α : Type} (a₀ a₁ : α) : vec2 a₀ a₁ 1 = a₁ := rfl
theorem contractN1_rfl (k₁ : Pubkey) (f₁ : Contract.Words) :
    contractN 1 (vec1 k₁) (vec1 f₁) = .seq (.require true) (.words k₁ f₁) := rfl
theorem contractN2_rfl (k₁ k₂ : Pubkey) (f₁ f₂ : Contract.Words) :
    contractN 2 (vec2 k₁ k₂) (vec2 f₁ f₂) =
      .seq (.seq (.require true) (.words k₁ f₁)) (.words k₂ f₂) := rfl
theorem contractN3_rfl (k₁ k₂ k₃ : Pubkey) (f₁ f₂ f₃ : Contract.Words) :
    contractN 3 (vec3 k₁ k₂ k₃) (vec3 f₁ f₂ f₃) =
      .seq (.seq (.seq (.require true) (.words k₁ f₁)) (.words k₂ f₂)) (.words k₃ f₃) := rfl

/-! ### 5. Optional `DeclEvent` Branching Updates (`BranchUpdateNEv`, `BranchHandlerNEv`) -/

/-- Branch-selected optional `DeclEvent` (default silent = 0 CU, 0 `log64` syscalls). -/
@[inline] def condDeclEvent (c : Bool) (t f : DslEvent.DeclEvent) : DslEvent.DeclEvent :=
  if c then t else f

/-- Branching `k`-target update with optional per-branch `DeclEvent` (default silent = 0 CU). -/
structure BranchUpdateNEv (k : Nat) (ι : Type) (len : UInt64) (α β₁ β₂ : Type) where
  targets      : Fin k → ι
  read         : Query ι len.toNat α
  cond         : α → UInt64 → Bool
  computeTrue  : α → UInt64 → Scalar β₁
  computeFalse : α → UInt64 → Scalar β₂
  fieldsTrue   : Fin k → α → UInt64 → β₁ → LeanSVM.Writes
  fieldsFalse  : Fin k → α → UInt64 → β₂ → LeanSVM.Writes
  eventTrue    : α → UInt64 → β₁ → DslEvent.DeclEvent := fun _ _ _ => DslEvent.DeclEvent.silent
  eventFalse   : α → UInt64 → β₂ → DslEvent.DeclEvent := fun _ _ _ => DslEvent.DeclEvent.silent

namespace BranchUpdateNEv
open LeanSVM.Verify.DslEvent
variable {k : Nat} {ι α β₁ β₂ : Type} {len : UInt64} (u : BranchUpdateNEv k ι len α β₁ β₂)

@[inline] def run (clock : SolanaM UInt64) (p : Cursor ι) : SolanaM Unit := do
  SolanaM.require (p.ix.len >= len) Err.invalidInstructionData
  let a ← u.read.run p
  let slot ← clock
  if u.cond a slot then
    let b₁ ← (u.computeTrue a slot).run
    emitTargets k u.targets (fun i => u.fieldsTrue i a slot b₁) p (u.eventTrue a slot b₁).emit
  else
    let b₂ ← (u.computeFalse a slot).run
    emitTargets k u.targets (fun i => u.fieldsFalse i a slot b₂) p (u.eventFalse a slot b₂).emit

def eval (x : Inputs ι) (slot : UInt64) : Except UInt64 ((Fin k → Contract.Words) × DeclEvent) := do
  if x.ix.size < len.toNat then throw Err.invalidInstructionData
  let a ← u.read.eval x
  if u.cond a slot then
    let b₁ ← (u.computeTrue a slot).eval
    return (fun i => (u.fieldsTrue i a slot b₁).words, u.eventTrue a slot b₁)
  else
    let b₂ ← (u.computeFalse a slot).eval
    return (fun i => (u.fieldsFalse i a slot b₂).words, u.eventFalse a slot b₂)

def evalWords (x : Inputs ι) (slot : UInt64) : Except UInt64 (Fin k → Contract.Words) :=
  match u.eval x slot with
  | .error e => .error e
  | .ok (fs, _) => .ok fs

def Bounded : Prop := ∀ x : Inputs ι, len.toNat ≤ x.ix.size → u.read.bounded x

def Safe : Prop :=
  ∀ x slot fs ev, u.eval x slot = .ok (fs, ev) →
    (∀ i j : Fin k, i ≠ j → x.key (u.targets i) ≠ x.key (u.targets j)) ∧
    ∀ i : Fin k, x.writable (u.targets i) = true ∧ (x.acct (u.targets i)).owner = x.pid ∧
      Contract.Fits (x.acct (u.targets i)).data.size (fs i)

def model (x : Inputs ι) (slot : UInt64) : Contract :=
  UpdateN.contract (fun i => x.key (u.targets i)) (u.evalWords x slot)

def Performs (out : SvmStep Unit) (w : SvmState) (ps : Fin k → Ptr) :
    Except UInt64 ((Fin k → Contract.Words) × DeclEvent) → Prop
  | .error e => ∃ t, out = .err e t
  | .ok (fs, ev) => out = wordStoresN k ps fs ev.emit w

theorem eval_ok_iff (x : Inputs ι) (slot : UInt64) (fs : Fin k → Contract.Words) (ev : DeclEvent) :
    u.eval x slot = .ok (fs, ev) ↔
      len.toNat ≤ x.ix.size ∧
      ∃ a, u.read.eval x = .ok a ∧
        ((u.cond a slot = true ∧ ∃ b₁, (u.computeTrue a slot).eval = .ok b₁ ∧
            (fun i => (u.fieldsTrue i a slot b₁).words) = fs ∧ u.eventTrue a slot b₁ = ev) ∨
         (u.cond a slot = false ∧ ∃ b₂, (u.computeFalse a slot).eval = .ok b₂ ∧
            (fun i => (u.fieldsFalse i a slot b₂).words) = fs ∧ u.eventFalse a slot b₂ = ev)) := by
  unfold eval
  by_cases h : x.ix.size < len.toNat
  · simp [h, Nat.not_le.mpr h, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind]
  · have hGe : len.toNat ≤ x.ix.size := Nat.le_of_not_lt h
    simp only [h, ↓reduceIte, hGe, true_and, succeeds_bind]
    constructor
    · rintro ⟨a, ha, hRest⟩
      refine ⟨a, ha, ?_⟩
      cases hc : u.cond a slot with
      | true =>
        rw [hc] at hRest
        simp only [↓reduceIte, succeeds_bind, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hRest
        exact Or.inl ⟨rfl, hRest⟩
      | false =>
        rw [hc] at hRest
        simp only [Bool.false_eq_true, ↓reduceIte, succeeds_bind, Pure.pure, Except.pure,
          Except.ok.injEq, Prod.mk.injEq] at hRest
        exact Or.inr ⟨rfl, hRest⟩
    · rintro ⟨a, ha, hBr⟩
      refine ⟨a, ha, ?_⟩
      rcases hBr with ⟨hc, hT⟩ | ⟨hc, hF⟩
      · rw [hc]
        simp only [↓reduceIte, succeeds_bind, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq]
        exact hT
      · rw [hc]
        simp only [Bool.false_eq_true, ↓reduceIte, succeeds_bind, Pure.pure, Except.pure,
          Except.ok.injEq, Prod.mk.injEq]
        exact hF

theorem performs (bound : u.Bounded) {x : Inputs ι} {p : Cursor ι} {s w : SvmState}
    {clock : SolanaM UInt64} {slot : UInt64} (packet : p.ix.len.toNat = x.ix.size)
    (reads : len.toNat ≤ x.ix.size → Decodes len.toNat x p s) (time : clock s = .ok slot w) :
    Performs (u.run clock p s) w (fun i => AccountView.dataPtr (p.slot (u.targets i))) (u.eval x slot) := by
  have enough : decide (p.ix.len ≥ len) = true ↔ len.toNat ≤ x.ix.size := by
    rw [decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le, packet]
  unfold run eval
  by_cases h : len.toNat ≤ x.ix.size
  · simp only [SolanaM.require, enough.mpr h, Nat.not_lt.mpr h, ↓reduceIte, Bind.bind, SolanaM.bind,
      Pure.pure, SolanaM.pure, u.read.valid (reads h) (bound x h), Except.bind, result]
    cases hq : u.read.eval x with
    | error => exact ⟨s, rfl⟩
    | ok a =>
      simp only [time]
      cases hc : u.cond a slot with
      | true =>
        simp only [↓reduceIte, SolanaM.bind, Scalar.valid, Except.pure, result]
        cases hb : (u.computeTrue a slot).eval with
        | error => exact ⟨w, rfl⟩
        | ok b₁ => exact congrFun (emitTargets_valid k u.targets (fun i => u.fieldsTrue i a slot b₁) p
            (u.eventTrue a slot b₁).emit) w
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, SolanaM.bind, Scalar.valid, Except.pure, result]
        cases hb : (u.computeFalse a slot).eval with
        | error => exact ⟨w, rfl⟩
        | ok b₂ => exact congrFun (emitTargets_valid k u.targets (fun i => u.fieldsFalse i a slot b₂) p
            (u.eventFalse a slot b₂).emit) w
  · simp only [SolanaM.require, mt enough.mp h, Nat.lt_of_not_ge h, ↓reduceIte]
    exact ⟨s, rfl⟩

def WrittenEv (x : Inputs ι) (slot : UInt64) (ps : Fin k → Ptr) (w t : SvmState) : Prop :=
  match u.eval x slot with
  | .error _ => False
  | .ok (fs, ev) => t.mem = (writeWordsN k ps fs w).mem ∧ t.logs = ev.applyLogs w.logs

open Contract in
theorem verifySlots {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (safe : u.Safe) (bound : u.Bounded) (b : TxSlotBundle c ms sg ix pid ms.length)
    (index : ι → Fin ms.length) (full : ∀ j, b.nonDup (index j) = true) (sp slot : UInt64)
    {clock : SolanaM UInt64} {w : SvmState} {prog : SolanaM Unit}
    (time : TxExecState (fun _ => False) clock { b.sPre with stackSp := sp } slot w)
    (route : prog { b.sPre with stackSp := sp } =
      u.run clock (slotCursor b index) { b.sPre with stackSp := sp }) :
    let idx := fun i => index (u.targets i)
    let x := inputs c ms sg ix pid index
    Verified (u.model x slot) (fun _ _ => False) ⟨pid, ms, sg⟩ c { b.sPre with stackSp := sp }
      prog (dirtyData b (slotsListN k idx)) (u.WrittenEv x slot (fun i => b.dataPtr (idx i)) w) := by
  let idx := fun i => index (u.targets i)
  let x := inputs c ms sg ix pid index
  let st := { b.sPre with stackSp := sp }
  have hRes : Performs (prog st) w (fun i => b.dataPtr (idx i)) (u.eval x slot) :=
    route ▸ u.performs bound (p := slotCursor b index) (x := x) b.ixSlice_len_toNat
      (decodeSlots b index full (MemStackOr.refl _ _)) time.run
  dsimp only [model, evalWords]
  cases eq : u.eval (inputs c ms sg ix pid index) slot with
  | error e =>
    rw [show u.eval x slot = _ from eq] at hRes
    obtain ⟨t, err⟩ := hRes
    have dis : ¬ (UpdateN.contract (fun i => b.key (idx i)) (.error e)).Enabled
        (fun _ _ => False) ⟨pid, ms, sg⟩ c.acctOrEmpty := by simp [UpdateN.contract, Enabled]
    exact ⟨err ▸ .err dis, fun h => False.elim (dis h)⟩
  | ok pair =>
    rcases pair with ⟨fs, ev⟩
    rw [show u.eval x slot = _ from eq] at hRes
    obtain ⟨hDist, hOk⟩ := safe x slot fs ev eq
    let cont := wordStoresN k (fun i => b.dataPtr (idx i)) fs ev.emit
    have runAll := fwd_bind (f := fun _ => cont) time
      (run_storesN k idx fs (fun i => full (u.targets i)) (fun i => (hOk i).2.2) (ev.fwd_emit _))
    have exec : TxExecState (dirtyData b (slotsListN k idx)) prog st () _ :=
      { runAll.weaken fun _ hx => hx.elim False.elim id with
        run := hRes.trans ((CheckedDispatch.bind_ok (f := fun _ => cont) time.run).symm.trans runAll.run) }
    have bytes := encode_wordsN (s := ⟨pid, ms, sg⟩) (b := b)
      (fun i => full (u.targets i)) hDist (fun i => (hOk i).2.2) time.mem rfl
    have en : (UpdateN.contract (fun i => b.key (idx i)) (.ok fs)).Enabled
        (fun _ _ => False) ⟨pid, ms, sg⟩ c.acctOrEmpty :=
      contractNGo_enabled k _ fs (.require true) rfl (fun _ => rfl) hDist hOk
    have hLogs : (ev.nextState (writeWordsN k (fun i => b.dataPtr (idx i)) fs w)).logs = ev.applyLogs w.logs := by
      simp [DeclEvent.nextState, writeWordsN_logs_eq]
    have hWrit : u.WrittenEv x slot (fun i => b.dataPtr (idx i)) w
        (ev.nextState (writeWordsN k (fun i => b.dataPtr (idx i)) fs w)) := by
      unfold WrittenEv
      rw [show u.eval x slot = .ok (fs, ev) from eq]
      exact ⟨rfl, hLogs⟩
    exact ⟨exec.run ▸ .ok en bytes, fun _ => ⟨(), _, exec, hWrit⟩⟩

end BranchUpdateNEv

/-- Declarative branching `k`-target handler with optional per-branch `DeclEvent` (default silent = 0 CU). -/
structure BranchHandlerNEv (k : Nat) (ι : Type) (len : UInt64) (α β₁ β₂ : Type) where
  targets      : Fin k → ι
  specs        : List (ι × AccountSpec ι)
  distinct     : List (ι × ι) := []
  errAlias     : UInt64 := Err.invalidAccountData
  read         : Query ι len.toNat α
  cond         : α → UInt64 → Bool
  computeTrue  : α → UInt64 → Scalar β₁
  computeFalse : α → UInt64 → Scalar β₂
  fieldsTrue   : Fin k → α → UInt64 → β₁ → LeanSVM.Writes
  fieldsFalse  : Fin k → α → UInt64 → β₂ → LeanSVM.Writes
  eventTrue    : α → UInt64 → β₁ → DslEvent.DeclEvent := fun _ _ _ => DslEvent.DeclEvent.silent
  eventFalse   : α → UInt64 → β₂ → DslEvent.DeclEvent := fun _ _ _ => DslEvent.DeclEvent.silent

namespace BranchHandlerNEv
open LeanSVM.Verify.DslEvent
variable {k : Nat} {ι α β₁ β₂ : Type} {len : UInt64} (h : BranchHandlerNEv k ι len α β₁ β₂)

@[inline] def toUpdateEv : BranchUpdateNEv k ι len α β₁ β₂ :=
  ⟨h.targets, guardedRead h.specs h.errAlias h.distinct h.read, h.cond,
    h.computeTrue, h.computeFalse, h.fieldsTrue, h.fieldsFalse, h.eventTrue, h.eventFalse⟩
@[inline] def run (clock : SolanaM UInt64) (p : Cursor ι) : SolanaM Unit := h.toUpdateEv.run clock p
def model (x : Inputs ι) (slot : UInt64) : Contract := h.toUpdateEv.model x slot
@[inline] def entry {n : Nat} (h : BranchHandlerNEv k (Fin n) len α β₁ β₂)
    (clock : SolanaM UInt64) (dupErr : UInt64 := Err.invalidAccountData) (input : Ptr) : SolanaM Unit := do
  let cur ← parsePrefixStrict n input dupErr
  h.run clock cur

theorem bounded (hWf : ∀ p ∈ h.specs, p.2.WellFormed)
    (hRead : ∀ x, len.toNat ≤ x.ix.size → (∀ p ∈ h.specs, p.2.Sat x p.1) →
      (∀ p ∈ h.distinct, x.key p.1 ≠ x.key p.2) → h.read.bounded x) : h.toUpdateEv.Bounded :=
  guardedRead_bounded h.specs h.errAlias h.distinct h.read hWf hRead

theorem safe {tSpecs : Fin k → AccountSpec ι}
    (hDist : ∀ i j : Fin k, i ≠ j →
      (h.targets i, h.targets j) ∈ h.distinct ∨ (h.targets j, h.targets i) ∈ h.distinct)
    (hMem : ∀ i : Fin k, (h.targets i, tSpecs i) ∈ h.specs)
    (hWr : ∀ i : Fin k, (tSpecs i).writable = true) (hOwn : ∀ i : Fin k, (tSpecs i).owner = .program)
    (hFieldsT : ∀ x a slot b₁, len.toNat ≤ x.ix.size → (∀ p ∈ h.specs, p.2.Sat x p.1) →
      (∀ p ∈ h.distinct, x.key p.1 ≠ x.key p.2) → h.read.eval x = .ok a → h.cond a slot = true →
      (h.computeTrue a slot).eval = .ok b₁ →
      ∀ i : Fin k, Contract.Fits (tSpecs i).minSize.toNat (h.fieldsTrue i a slot b₁).words)
    (hFieldsF : ∀ x a slot b₂, len.toNat ≤ x.ix.size → (∀ p ∈ h.specs, p.2.Sat x p.1) →
      (∀ p ∈ h.distinct, x.key p.1 ≠ x.key p.2) → h.read.eval x = .ok a → h.cond a slot = false →
      (h.computeFalse a slot).eval = .ok b₂ →
      ∀ i : Fin k, Contract.Fits (tSpecs i).minSize.toNat (h.fieldsFalse i a slot b₂).words) :
    h.toUpdateEv.Safe := by
  intro x slot fs ev hOk
  obtain ⟨hIx, a, hFull, hBr⟩ := (h.toUpdateEv.eval_ok_iff x slot fs ev).mp hOk
  obtain ⟨hSatAll, hDistAll, hReadOk⟩ := (guardedRead_eval_ok_iff h.specs h.errAlias h.distinct h.read x a).mp hFull
  refine ⟨fun i j hij => (hDist i j hij).elim (hDistAll _) fun hm => (hDistAll _ hm).symm, fun i => ?_⟩
  have hSat := hSatAll (h.targets i, tSpecs i) (hMem i)
  have hOwnEq : (x.acct (h.targets i)).owner = x.pid := by simpa [hOwn i] using hSat.owner
  rcases hBr with ⟨hc, b₁, hComp, rfl, rfl⟩ | ⟨hc, b₂, hComp, rfl, rfl⟩
  · exact ⟨hSat.writable (hWr i), hOwnEq, hSat.fitsWords (hFieldsT x a slot b₁ hIx hSatAll hDistAll hReadOk hc hComp i)⟩
  · exact ⟨hSat.writable (hWr i), hOwnEq, hSat.fitsWords (hFieldsF x a slot b₂ hIx hSatAll hDistAll hReadOk hc hComp i)⟩

def PostSpec (x : Inputs ι) (slot : UInt64) (w post : SvmState) (ps : Fin k → Ptr) : Prop :=
  len.toNat ≤ x.ix.size ∧ (∀ q ∈ h.specs, q.2.Sat x q.1) ∧ (∀ q ∈ h.distinct, x.key q.1 ≠ x.key q.2) ∧
  match h.read.eval x with
  | .error _ => False
  | .ok a =>
    if h.cond a slot then
      match (h.computeTrue a slot).eval with
      | .error _ => False
      | .ok b₁ =>
        post.mem = (writeWordsN k ps (fun i => (h.fieldsTrue i a slot b₁).words) w).mem ∧
        post.logs = (h.eventTrue a slot b₁).applyLogs w.logs
    else
      match (h.computeFalse a slot).eval with
      | .error _ => False
      | .ok b₂ =>
        post.mem = (writeWordsN k ps (fun i => (h.fieldsFalse i a slot b₂).words) w).mem ∧
        post.logs = (h.eventFalse a slot b₂).applyLogs w.logs

theorem backward_ok (bound : h.toUpdateEv.Bounded) {x : Inputs ι} {cur : Cursor ι} {s w post : SvmState}
    {clock : SolanaM UInt64} {slot : UInt64} (packet : cur.ix.len.toNat = x.ix.size)
    (reads : len.toNat ≤ x.ix.size → Decodes len.toNat x cur s) (time : clock s = .ok slot w)
    (hOk : h.run clock cur s = .ok () post) :
    h.PostSpec x slot w post (fun i => AccountView.dataPtr (cur.slot (h.targets i))) := by
  have hPerf := h.toUpdateEv.performs bound packet reads time
  cases hEv : h.toUpdateEv.eval x slot with
  | error _ =>
    rw [hEv] at hPerf
    obtain ⟨_, hErr⟩ := hPerf
    rw [show h.toUpdateEv.run clock cur s = .ok () post from hOk] at hErr
    cases hErr
  | ok pair =>
    rcases pair with ⟨fs, ev⟩
    rw [hEv] at hPerf
    obtain ⟨hIx, a, hFull, hBr⟩ := (h.toUpdateEv.eval_ok_iff x slot fs ev).mp hEv
    obtain ⟨hSat, hDist, hRead⟩ := (guardedRead_eval_ok_iff h.specs h.errAlias h.distinct h.read x a).mp hFull
    rw [show h.toUpdateEv.run clock cur s = .ok () post from hOk] at hPerf
    have ⟨hMem, hLogs⟩ := DeclEvent.emit_ok_mem_logs (wordStoresN_ok_tail hPerf.symm)
    rw [writeWordsN_logs_eq] at hLogs
    refine ⟨hIx, hSat, hDist, ?_⟩
    simp only [hRead]
    rcases hBr with ⟨hc, b₁, hComp, hFs, hEvent⟩ | ⟨hc, b₂, hComp, hFs, hEvent⟩
    · dsimp only [toUpdateEv] at hc hComp hFs hEvent
      simp only [hc, ↓reduceIte, hComp]
      exact ⟨hFs ▸ hMem, hEvent ▸ hLogs⟩
    · dsimp only [toUpdateEv] at hc hComp hFs hEvent
      simp only [hc, Bool.false_eq_true, ↓reduceIte, hComp]
      exact ⟨hFs ▸ hMem, hEvent ▸ hLogs⟩

theorem backward_ok_prefix {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {n : Nat} (h : BranchHandlerNEv k (Fin n) len α β₁ β₂) (bound : h.toUpdateEv.Bounded)
    (b : TxSlotBundle c ms sg ix pid ms.length) (hCpi : VerifyCpiHandler) (sp dupErr : UInt64)
    (hLen : n ≤ ms.length) (hNd : ∀ j : Fin n, b.nonDup (prefixIndex n hLen j) = true)
    {clock : SolanaM UInt64} {slot : UInt64} {w post : SvmState}
    (time : clock { b.sPreCpi hCpi with stackSp := sp } = .ok slot w)
    (hOk : h.entry clock dupErr ACC_MEM_LO { b.sPreCpi hCpi with stackSp := sp } = .ok () post) :
    h.PostSpec (inputs c ms sg ix pid (prefixIndex n hLen)) slot w post
      (fun i => b.dataPtr (prefixIndex n hLen (h.targets i)).val) := by
  unfold entry at hOk
  rw [bind_ok (parsePrefixStrict_valid_mem (s := { b.sPreCpi hCpi with stackSp := sp })
    n dupErr b hLen hNd rfl)] at hOk
  change h.PostSpec (inputs c ms sg ix pid (prefixIndex n hLen)) slot w post
    (fun i => AccountView.dataPtr ((slotCursor b (prefixIndex n hLen)).slot (h.targets i)))
  exact h.backward_ok bound b.ixSlice_len_toNat
    (fun hIx => decodeSlots b (prefixIndex n hLen) hNd (memStackOr_sPreCpi b hCpi sp) hIx) time hOk

theorem verify_prefix {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {n : Nat} (h : BranchHandlerNEv k (Fin n) len α β₁ β₂) (safe : h.toUpdateEv.Safe)
    (bound : h.toUpdateEv.Bounded) (S : StrictInput.Prefix n c ms sg ix pid) (dupErr sp slot : UInt64)
    (hLen : n ≤ ms.length) {clock : SolanaM UInt64} {w : SvmState}
    (time : TxExecState (fun _ => False) clock { S.slots.sPre with stackSp := sp } slot w) :
    let idx := prefixIndex n hLen
    let tIdx := fun i => idx (h.targets i)
    Verified (h.model (inputs c ms sg ix pid idx) slot) (fun _ _ => False) ⟨pid, ms, sg⟩ c
      { S.slots.sPre with stackSp := sp } (h.entry clock dupErr ACC_MEM_LO)
      (dirtyData S.slots (slotsListN k tIdx))
      (h.toUpdateEv.WrittenEv (inputs c ms sg ix pid idx) slot (fun i => S.slots.dataPtr (tIdx i)) w) :=
  h.toUpdateEv.verifySlots safe bound S.slots (prefixIndex n hLen) (fun j => S.full _ j.isLt) sp slot time (by
    dsimp only [entry, run]
    rw [bind_ok (parsePrefixStrict_valid_mem (s := { S.slots.sPre with stackSp := sp })
      n dupErr S.slots hLen (fun j => S.full _ j.isLt) rfl)])

@[inline] def mk2 {ι α β₁ β₂ : Type} {len : UInt64} (t₁ t₂ : ι)
    (specs : List (ι × AccountSpec ι)) (distinct : List (ι × ι)) (read : Query ι len.toNat α)
    (cond : α → UInt64 → Bool) (cT : α → UInt64 → Scalar β₁) (cF : α → UInt64 → Scalar β₂)
    (fT₁ fT₂ : α → UInt64 → β₁ → LeanSVM.Writes) (fF₁ fF₂ : α → UInt64 → β₂ → LeanSVM.Writes)
    (eT : α → UInt64 → β₁ → DeclEvent := fun _ _ _ => DeclEvent.silent)
    (eF : α → UInt64 → β₂ → DeclEvent := fun _ _ _ => DeclEvent.silent)
    (errAlias : UInt64 := Err.invalidAccountData) : BranchHandlerNEv 2 ι len α β₁ β₂ :=
  ⟨vec2 t₁ t₂, specs, distinct, errAlias, read, cond, cT, cF, vec2 fT₁ fT₂, vec2 fF₁ fF₂, eT, eF⟩

end BranchHandlerNEv

/-- Flatten a `BranchHandlerN` / `BranchHandlerNEv` / `BranchUpdateN` / `condWrites` application into
    straight-line zero-allocation `SolanaM`, anchored to the spec by kernel `Eq.refl`. -/
macro "unroll_branch " "[" ds:ident,* "]" t:term : term =>
  `(unroll_handler [LeanSVM.Verify.DslBranch.BranchHandlerN.run,
    LeanSVM.Verify.DslBranch.BranchHandlerN.toUpdate,
    LeanSVM.Verify.DslBranch.BranchUpdateN.run,
    LeanSVM.Verify.DslBranch.BranchHandlerNEv.run,
    LeanSVM.Verify.DslBranch.BranchHandlerNEv.toUpdateEv,
    LeanSVM.Verify.DslBranch.BranchUpdateNEv.run,
    LeanSVM.Verify.DslBranch.BranchHandlerNEv.mk2,
    LeanSVM.Verify.DslBranch.condWrites, LeanSVM.Verify.DslBranch.whenWrites,
    LeanSVM.Verify.DslBranch.appendWrites, LeanSVM.Verify.DslBranch.condEvent,
    LeanSVM.Verify.DslBranch.condDeclEvent, LeanSVM.Verify.DslBranch.condScalar,
    LeanSVM.Verify.DslBranch.vec1, LeanSVM.Verify.DslBranch.vec2,
    LeanSVM.Verify.DslBranch.BranchHandlerN.mk1, LeanSVM.Verify.DslBranch.BranchHandlerN.mk2,
    LeanSVM.Verify.DslBranch.BranchHandlerN.mk3, LeanSVM.Verify.DslBranch.BranchHandlerN.mk4,
    LeanSVM.Verify.DslMultiWrite.emitTargets,
    LeanSVM.Verify.DslMultiWrite.vec3, LeanSVM.Verify.DslMultiWrite.vec4,
    Fin.succ, $ds,*] $t)

end LeanSVM.Verify.DslBranch
