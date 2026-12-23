import LeanSVM.Verify.DslUnrollAttr
import Lean
import LeanSVM.Verify.VerifiedHandler
import LeanSVM.Verify.DslArith

/-!
Declarative optional events (`DeclEvent`, `UpdateEv`, `VerifiedHandlerEv`) and reusable
kernel-`rfl` handler unrolling helpers (`verifiedBody`, `slot2`..`slot5`, `unroll_handler`):
- `DeclEvent` (`Option Query.Event`): `none` compiles to `Pure.pure ()` (0 CU overhead for
  silent handlers), and `some e` compiles to `log64`.
- `UpdateEv` / `VerifiedHandlerEv` pin BOTH account memory writes AND exact `post.logs` output
  in `Performs`, `WrittenEv`, `PostSpec`, `backward_ok`, and `verify_prefix`.
- `verifiedBody`, `slot2`..`slot5`, and `unroll_handler` flatten declarative handlers to
  zero-allocation straight-line `SolanaM` anchored to the spec by kernel `Eq.refl`.
-/
namespace LeanSVM.Verify.DslEvent

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward
open LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.CheckedDispatch
open LeanSVM.Verify.VerifiedHandler

/-! ### 1. Optional Declarative Events (`DeclEvent`) -/

/-- Optional declared event output: `none` emits nothing (`Pure.pure ()`, 0 CU), and `some e` emits `log64`. -/
abbrev DeclEvent := Option Query.Event

namespace DeclEvent

/-- Silent event output (no `log64` syscall). -/
@[inline] def silent : DeclEvent := none

/-- Construct a 5-word `log64` event output. -/
@[inline] def of (id a b c d : UInt64) : DeclEvent := some ⟨id, a, b, c, d⟩

/-- Formatted log entry produced by `Event.emit`. -/
def logEntry (e : Query.Event) : String :=
  s!"{e.id} {e.a} {e.b} {e.c} {e.d}"

/-- Pure log-list transition for a declared optional event. -/
def applyLogs (ev : DeclEvent) (logs : List String) : List String :=
  match ev with
  | none => logs
  | some e => logs ++ [logEntry e]

/-- Post-state produced by emitting `ev` from `s`. -/
def nextState (ev : DeclEvent) (s : SvmState) : SvmState :=
  { s with logs := ev.applyLogs s.logs }

/-- Zero-overhead emission: `none` compiles to `Pure.pure ()`, `some e` compiles to `e.emit`. -/
@[inline] def emit : DeclEvent → SolanaM Unit
  | none => Pure.pure ()
  | some e => e.emit

theorem emit_eq (ev : DeclEvent) (s : SvmState) :
    ev.emit s = .ok () (ev.nextState s) := by
  cases ev with
  | none => rfl
  | some e => rfl

theorem emit_ok_iff (ev : DeclEvent) (s post : SvmState) :
    ev.emit s = .ok () post ↔ post = ev.nextState s := by
  rw [emit_eq]
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    rfl

theorem emit_ok_mem_logs {ev : DeclEvent} {s post : SvmState}
    (h : ev.emit s = .ok () post) :
    post.mem = s.mem ∧ post.logs = ev.applyLogs s.logs := by
  have hEq := (emit_ok_iff ev s post).mp h
  subst hEq
  exact ⟨rfl, rfl⟩

theorem fwd_emit (ev : DeclEvent) (s : SvmState) :
    TxExecState (fun _ => False) ev.emit s () (ev.nextState s) :=
  ⟨emit_eq ev s, MemStackOr.refl s _, Nat.le_refl _, rfl, rfl, rfl⟩

theorem silent_applyLogs (logs : List String) :
    DeclEvent.applyLogs none logs = logs := rfl

theorem some_applyLogs (e : Query.Event) (logs : List String) :
    DeclEvent.applyLogs (some e) logs = logs ++ [logEntry e] := rfl

end DeclEvent

/-! ### 2. Single-Target Event-Declaring Update (`UpdateEv`) -/

/-- Query entry state, read clock, compute outputs, write target fields, and emit optional `DeclEvent`. -/
structure UpdateEv (ι : Type) (len : UInt64) (α β : Type) where
  target  : ι
  read    : Query ι len.toNat α
  compute : α → UInt64 → Scalar β
  fields  : α → UInt64 → β → LeanSVM.Writes
  event   : α → UInt64 → β → DeclEvent := fun _ _ _ => none

namespace UpdateEv
variable {ι α β : Type} {len : UInt64} (u : UpdateEv ι len α β)

@[inline] def run (clock : SolanaM UInt64) (p : Cursor ι) : SolanaM Unit := do
  SolanaM.require (p.ix.len >= len) Err.invalidInstructionData
  let a ← u.read.run p
  let slot ← clock
  let b ← (u.compute a slot).run
  (u.fields a slot b).emit (AccountView.dataPtr (p.slot u.target)) (u.event a slot b).emit

/-- Pure evaluator returning BOTH declared word writes AND the declared `DeclEvent`. -/
def eval (x : Inputs ι) (slot : UInt64) : Except UInt64 (Contract.Words × DeclEvent) := do
  if x.ix.size < len.toNat then throw Err.invalidInstructionData
  let a ← u.read.eval x
  let b ← (u.compute a slot).eval
  return ((u.fields a slot b).words, u.event a slot b)

/-- Projection of `eval` onto the account writes component for `Contract` modeling. -/
def evalWords (x : Inputs ι) (slot : UInt64) : Except UInt64 Contract.Words :=
  match u.eval x slot with
  | .error e => .error e
  | .ok (fs, _) => .ok fs

def Bounded : Prop := ∀ x : Inputs ι, len.toNat ≤ x.ix.size → u.read.bounded x

def Safe : Prop :=
  ∀ x slot fields ev, u.eval x slot = .ok (fields, ev) →
    x.writable u.target = true ∧ (x.acct u.target).owner = x.pid ∧
    Contract.Fits (x.acct u.target).data.size fields

def model (x : Inputs ι) (slot : UInt64) : Contract :=
  Query.Update.contract (x.key u.target) (u.evalWords x slot)

/-- Exact runtime effect: preserves failure error code, and on success executes the exact
    declared `wordStores` followed by the exact declared `DeclEvent.emit` (no existential event!). -/
def Performs (out : SvmStep Unit) (w : SvmState) (p : Ptr) :
    Except UInt64 (Contract.Words × DeclEvent) → Prop
  | .error e => ∃ t, out = .err e t
  | .ok (fields, ev) => out = wordStores p fields ev.emit w

theorem eval_ok_iff (x : Inputs ι) (slot : UInt64) (fs : Contract.Words) (ev : DeclEvent) :
    u.eval x slot = .ok (fs, ev) ↔
      len.toNat ≤ x.ix.size ∧
      ∃ a, u.read.eval x = .ok a ∧
      ∃ b, (u.compute a slot).eval = .ok b ∧
      (u.fields a slot b).words = fs ∧ u.event a slot b = ev := by
  unfold eval
  by_cases h : x.ix.size < len.toNat
  · simp [h, Nat.not_le.mpr h, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind]
  · have hGe : len.toNat ≤ x.ix.size := Nat.le_of_not_lt h
    simp only [h, ↓reduceIte, hGe, true_and, succeeds_bind, Pure.pure, Except.pure,
      Except.ok.injEq, Prod.mk.injEq]

theorem performs (bound : u.Bounded) {x : Inputs ι} {p : Cursor ι} {s w : SvmState}
    {clock : SolanaM UInt64} {slot : UInt64}
    (packet : p.ix.len.toNat = x.ix.size) (reads : len.toNat ≤ x.ix.size → Decodes len.toNat x p s)
    (time : clock s = .ok slot w) :
    Performs (u.run clock p s) w (AccountView.dataPtr (p.slot u.target)) (u.eval x slot) := by
  have enough : decide (p.ix.len ≥ len) = true ↔ len.toNat ≤ x.ix.size := by
    rw [decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le, packet]
  unfold run eval
  by_cases h : len.toNat ≤ x.ix.size
  · simp only [SolanaM.require, enough.mpr h, Nat.not_lt.mpr h, ↓reduceIte, Bind.bind, SolanaM.bind,
      Pure.pure, SolanaM.pure, u.read.valid (reads h) (bound x h), Except.bind, result]
    cases hq : u.read.eval x with
    | error e => exact ⟨s, rfl⟩
    | ok a =>
      simp only [result, time, Scalar.valid]
      cases hc : (u.compute a slot).eval with
      | error e => exact ⟨w, rfl⟩
      | ok b => exact congrFun ((u.fields a slot b).valid _ _) w
  · simp only [SolanaM.require, mt enough.mp h, Nat.lt_of_not_ge h, ↓reduceIte]
    exact ⟨s, rfl⟩

/-- Readback invariant pinning BOTH committed memory writes AND exact emitted `DeclEvent` logs
    relative to the exact clock post-state `w` (zero unconstrained existentials). -/
def WrittenEv (x : Inputs ι) (slot : UInt64) (p : Ptr) (w t : SvmState) : Prop :=
  match u.eval x slot with
  | .error _ => False
  | .ok (fields, ev) =>
    t.mem = (Contract.writeWords p w fields).mem ∧ t.logs = ev.applyLogs w.logs

theorem foreign (x : Inputs ι) (slot : UInt64) {owner pid : Pubkey} (ne : pid ≠ owner) :
    (u.model x slot).Foreign owner pid := by
  unfold model evalWords
  cases u.eval x slot with
  | error => exact ne
  | ok res =>
    rcases res with ⟨fs, _⟩
    induction fs with
    | nil => exact ne
    | cons _ _ ih => exact ⟨ne, ih⟩

theorem writeWords_logs_eq (p : Ptr) (fs : Contract.Words) (w : SvmState) :
    (Contract.writeWords p w fs).logs = w.logs := by
  induction fs generalizing w with
  | nil => rfl
  | cons f rest ih => exact ih _

open Contract in
/-- `verifySlots` from any state with the serialized memory, whatever it assumes about called programs. -/
theorem verifyAt {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (safe : u.Safe) (bound : u.Bounded) (b : TxSlotBundle c ms sg ix pid ms.length)
    (index : ι → Fin ms.length) (full : ∀ j, b.nonDup (index j) = true)
    (st : SvmState) (same : st.mem = b.sPre.mem) (slot : UInt64)
    {clock : SolanaM UInt64} {w : SvmState} {prog : SolanaM Unit}
    (time : TxExecState (fun _ => False) clock st slot w)
    (route : prog st = u.run clock (slotCursor b index) st) :
    let i := index u.target
    let x := inputs c ms sg ix pid index
    Verified (u.model x slot) (fun _ _ => False) ⟨pid, ms, sg⟩ c st
      prog (dirtyData b [i]) (u.WrittenEv x slot (b.dataPtr i) w) := by
  let i := index u.target
  let x := inputs c ms sg ix pid index
  have hRes : Performs (prog st) w (b.dataPtr i) (u.eval x slot) := by
    rw [route]
    exact u.performs bound (p := slotCursor b index) (x := x) b.ixSlice_len_toNat
      (decodeSlots b index full (Query.Update.memStackOr_of_mem_eq same)) time.run
  have before : MemStackOr b.sPre w (fun _ => False) := fun x h => (time.mem x h).trans (congrFun same x)
  dsimp only [model, evalWords]
  cases eq : u.eval (inputs c ms sg ix pid index) slot with
  | error e =>
    rw [show u.eval x slot = _ from eq] at hRes
    obtain ⟨t, err⟩ := hRes
    have disabled : ¬ (Query.Update.contract (b.key i) (.error e)).Enabled (fun _ _ => False)
        ⟨pid, ms, sg⟩ c.acctOrEmpty := by simp [Query.Update.contract, Enabled]
    refine ⟨?_, fun h => False.elim (disabled h)⟩
    rw [show prog _ = _ from err]
    exact .err disabled
  | ok pair =>
    rcases pair with ⟨fs, ev⟩
    rw [show u.eval x slot = _ from eq] at hRes
    obtain ⟨wr, own, fit⟩ := safe x slot fs ev eq
    have run := run_words (b := b) (i := i) (fields := fun _ => fs) (finish := fun _ => ev.emit)
      (full _) fit time (ev.fwd_emit _)
    have done := CheckedDispatch.bind_ok (f := fun _ => wordStores (b.dataPtr i) fs ev.emit) time.run
    have exec : TxExecState (dirtyData b [i]) prog st () _ :=
      { run with run := hRes.trans (done.symm.trans run.run) }
    have bytes := encode_words (s := ⟨pid, ms, sg⟩) (b := b) (i := i) (fields := fs)
      (full _) fit before (fun x h => (exec.mem x h).trans (congrFun same x)) rfl
    have hLogs : (ev.nextState (Contract.writeWords (b.dataPtr i) w fs)).logs = ev.applyLogs w.logs := by
      simp [DeclEvent.nextState, writeWords_logs_eq]
    have hWrit : u.WrittenEv x slot (b.dataPtr i) w
        (ev.nextState (Contract.writeWords (b.dataPtr i) w fs)) := by
      unfold WrittenEv
      rw [show u.eval x slot = .ok (fs, ev) from eq]
      exact ⟨rfl, hLogs⟩
    refine ⟨?_, fun _ => ⟨(), _, exec, hWrit⟩⟩
    rw [show prog _ = _ from exec.run]
    exact .ok (words_enabled wr own fit) bytes

open Contract in
/-- `verifyAt` on the serialized state of `serializeTx`. -/
theorem verifySlots {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (safe : u.Safe) (bound : u.Bounded) (b : TxSlotBundle c ms sg ix pid ms.length)
    (index : ι → Fin ms.length) (full : ∀ j, b.nonDup (index j) = true)
    (sp slot : UInt64) {clock : SolanaM UInt64} {w : SvmState} {prog : SolanaM Unit}
    (time : TxExecState (fun _ => False) clock { b.sPre with stackSp := sp } slot w)
    (route : let st := { b.sPre with stackSp := sp }
      prog st = u.run clock (slotCursor b index) st) :
    let i := index u.target
    let x := inputs c ms sg ix pid index
    Verified (u.model x slot) (fun _ _ => False) ⟨pid, ms, sg⟩ c { b.sPre with stackSp := sp }
      prog (dirtyData b [i]) (u.WrittenEv x slot (b.dataPtr i) w) :=
  verifyAt u safe bound b index full { b.sPre with stackSp := sp } rfl slot time route

end UpdateEv

/-! ### 3. Event-Declaring `VerifiedHandlerEv` Wrapper -/

/-- Declarative 1-target verified handler with optional `DeclEvent` output (default silent). -/
structure VerifiedHandlerEv (ι : Type) (len : UInt64) (α β : Type) where
  target   : ι
  specs    : List (ι × AccountSpec ι)
  distinct : List (ι × ι) := []
  errAlias : UInt64 := Err.invalidAccountData
  read     : Query ι len.toNat α
  compute  : α → UInt64 → Scalar β
  fields   : α → UInt64 → β → LeanSVM.Writes
  event    : α → UInt64 → β → DeclEvent := fun _ _ _ => none

namespace VerifiedHandlerEv
variable {ι α β : Type} {len : UInt64} (h : VerifiedHandlerEv ι len α β)

@[inline] def toUpdateEv : UpdateEv ι len α β where
  target  := h.target
  read    := guardedRead h.specs h.errAlias h.distinct h.read
  compute := h.compute
  fields  := h.fields
  event   := h.event

@[inline] def run (clock : SolanaM UInt64) (p : Query.Cursor ι) : SolanaM Unit :=
  h.toUpdateEv.run clock p

def model (x : Query.Inputs ι) (slot : UInt64) : Contract :=
  h.toUpdateEv.model x slot

@[inline] def entry {n : Nat} (h : VerifiedHandlerEv (Fin n) len α β)
    (clock : SolanaM UInt64) (dupErr : UInt64 := Err.invalidAccountData) (input : Ptr) : SolanaM Unit := do
  let cur ← parsePrefixStrict n input dupErr
  h.run clock cur

theorem bounded (hWf : ∀ p ∈ h.specs, p.2.WellFormed)
    (hRead : ∀ x, len.toNat ≤ x.ix.size → (∀ p ∈ h.specs, p.2.Sat x p.1) →
      (∀ p ∈ h.distinct, x.key p.1 ≠ x.key p.2) → h.read.bounded x) : h.toUpdateEv.Bounded :=
  guardedRead_bounded h.specs h.errAlias h.distinct h.read hWf hRead

theorem safe {specT : AccountSpec ι} (hMem : (h.target, specT) ∈ h.specs)
    (hWr : specT.writable = true) (hOwn : specT.owner = .program)
    (hFields : ∀ x a slot b, len.toNat ≤ x.ix.size → (∀ p ∈ h.specs, p.2.Sat x p.1) →
      (∀ p ∈ h.distinct, x.key p.1 ≠ x.key p.2) → h.read.eval x = .ok a → (h.compute a slot).eval = .ok b →
      Contract.Fits specT.minSize.toNat (h.fields a slot b).words) : h.toUpdateEv.Safe := by
  intro x slot fs ev hOk
  obtain ⟨hIx, a, hFull, b, hComp, rfl, rfl⟩ := (h.toUpdateEv.eval_ok_iff x slot fs ev).mp hOk
  obtain ⟨hSatAll, hDistAll, hReadOk⟩ := (guardedRead_eval_ok_iff h.specs h.errAlias h.distinct h.read x a).mp hFull
  have hSatT := hSatAll (h.target, specT) hMem
  have hOwnEq : (x.acct h.target).owner = x.pid := by simpa [hOwn] using hSatT.owner
  exact ⟨hSatT.writable hWr, hOwnEq, hSatT.fitsWords (hFields x a slot b hIx hSatAll hDistAll hReadOk hComp)⟩

/-- Existential-free backward post-specification pinning EVERY guard, exact `a` & `b`,
    exact post-state account memory writes, AND exact emitted `DeclEvent` log transition. -/
def PostSpec (x : Query.Inputs ι) (slot : UInt64) (w post : SvmState) (p : Ptr) : Prop :=
  len.toNat ≤ x.ix.size ∧ (∀ q ∈ h.specs, q.2.Sat x q.1) ∧ (∀ q ∈ h.distinct, x.key q.1 ≠ x.key q.2) ∧
  match h.read.eval x with
  | .error _ => False
  | .ok a =>
    match (h.compute a slot).eval with
    | .error _ => False
    | .ok b =>
      post.mem = (Contract.writeWords p w (h.fields a slot b).words).mem ∧
      post.logs = (h.event a slot b).applyLogs w.logs

theorem backward_ok (bound : h.toUpdateEv.Bounded) {x : Query.Inputs ι} {cur : Query.Cursor ι}
    {s w post : SvmState} {clock : SolanaM UInt64} {slot : UInt64}
    (packet : cur.ix.len.toNat = x.ix.size) (reads : len.toNat ≤ x.ix.size → Query.Decodes len.toNat x cur s)
    (time : clock s = .ok slot w) (hOk : h.run clock cur s = .ok () post) :
    h.PostSpec x slot w post (AccountView.dataPtr (cur.slot h.target)) := by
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
    obtain ⟨hIx, a, hFull, b, hComp, hFs, hEvent⟩ := (h.toUpdateEv.eval_ok_iff x slot fs ev).mp hEv
    obtain ⟨hSat, hDist, hRead⟩ := (guardedRead_eval_ok_iff h.specs h.errAlias h.distinct h.read x a).mp hFull
    rw [show h.toUpdateEv.run clock cur s = .ok () post from hOk] at hPerf
    refine ⟨hIx, hSat, hDist, ?_⟩
    dsimp only [toUpdateEv] at hComp hFs hEvent
    simp only [hRead, hComp]
    have ⟨hMem, hLogs⟩ := DeclEvent.emit_ok_mem_logs (wordStores_ok_tail hPerf.symm)
    rw [UpdateEv.writeWords_logs_eq] at hLogs
    exact ⟨hFs ▸ hMem, hEvent ▸ hLogs⟩

theorem backward_ok_prefix {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {n : Nat} (h : VerifiedHandlerEv (Fin n) len α β) (bound : h.toUpdateEv.Bounded)
    (b : TxSlotBundle c ms sg ix pid ms.length) (hCpi : VerifyCpiHandler) (sp dupErr : UInt64)
    (hLen : n ≤ ms.length) (hNd : ∀ j : Fin n, b.nonDup (prefixIndex n hLen j) = true)
    {clock : SolanaM UInt64} {slot : UInt64} {w post : SvmState}
    (time : clock { b.sPreCpi hCpi with stackSp := sp } = .ok slot w)
    (hOk : h.entry clock dupErr ACC_MEM_LO { b.sPreCpi hCpi with stackSp := sp } = .ok () post) :
    let idx := prefixIndex n hLen
    h.PostSpec (Query.inputs c ms sg ix pid idx) slot w post (b.dataPtr (idx h.target).val) := by
  let st := { b.sPreCpi hCpi with stackSp := sp }
  let idx := prefixIndex n hLen
  unfold entry at hOk
  rw [bind_ok (parsePrefixStrict_valid_mem (s := st) n dupErr b hLen hNd rfl)] at hOk
  exact h.backward_ok bound b.ixSlice_len_toNat
    (fun hIx => Query.decodeSlots b idx hNd (memStackOr_sPreCpi b hCpi sp) hIx) time hOk

theorem verify_prefix {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {n : Nat} (h : VerifiedHandlerEv (Fin n) len α β)
    (safe : h.toUpdateEv.Safe) (bound : h.toUpdateEv.Bounded)
    (S : StrictInput.Prefix n c ms sg ix pid) (dupErr sp slot : UInt64)
    (hLen : n ≤ ms.length) {clock : SolanaM UInt64} {w : SvmState}
    (time : TxExecState (fun _ => False) clock { S.slots.sPre with stackSp := sp } slot w) :
    let idx := prefixIndex n hLen
    let i := idx h.target
    let x := Query.inputs c ms sg ix pid idx
    Verified (h.model x slot) (fun _ _ => False) ⟨pid, ms, sg⟩ c { S.slots.sPre with stackSp := sp }
      (h.entry clock dupErr ACC_MEM_LO) (dirtyData S.slots [i])
      (h.toUpdateEv.WrittenEv x slot (S.slots.dataPtr i) w) :=
  h.toUpdateEv.verifySlots safe bound S.slots (prefixIndex n hLen) (fun j => S.full _ j.isLt) sp slot time (by
    dsimp only [entry]
    rw [bind_ok (parsePrefixStrict_valid_mem (s := { S.slots.sPre with stackSp := sp })
      n dupErr S.slots hLen (fun j => S.full _ j.isLt) rfl)]
    rfl)

end VerifiedHandlerEv

/-! ### 4. Zero-Alloc `verifiedBody`, `slot2`..`slot5`, and Kernel-`rfl` `unroll_handler` -/

/-- Kernel-checked identity anchoring an unrolled handler body to its declarative spec by `rfl`. -/
@[inline] def verifiedBody {α : Type} (compiled : α) {spec : α} (_ : compiled = spec) : α :=
  compiled

theorem verifiedBody_eq {α : Type} (compiled : α) {spec : α} (h : compiled = spec) :
    verifiedBody compiled h = spec := h

@[inline] def slot2 (a0 a1 : AccountView) (i : Fin 2) : AccountView :=
  match i.val with
  | 0 => a0
  | _ => a1

@[inline] def slot3 (a0 a1 a2 : AccountView) (i : Fin 3) : AccountView :=
  match i.val with
  | 0 => a0
  | 1 => a1
  | _ => a2

@[inline] def slot4 (a0 a1 a2 a3 : AccountView) (i : Fin 4) : AccountView :=
  match i.val with
  | 0 => a0
  | 1 => a1
  | 2 => a2
  | _ => a3

@[inline] def slot5 (a0 a1 a2 a3 a4 : AccountView) (i : Fin 5) : AccountView :=
  match i.val with
  | 0 => a0
  | 1 => a1
  | 2 => a2
  | 3 => a3
  | _ => a4

theorem slot2_0 (a0 a1 : AccountView) : slot2 a0 a1 0 = a0 := rfl
theorem slot2_1 (a0 a1 : AccountView) : slot2 a0 a1 1 = a1 := rfl
theorem slot3_0 (a0 a1 a2 : AccountView) : slot3 a0 a1 a2 0 = a0 := rfl
theorem slot3_1 (a0 a1 a2 : AccountView) : slot3 a0 a1 a2 1 = a1 := rfl
theorem slot3_2 (a0 a1 a2 : AccountView) : slot3 a0 a1 a2 2 = a2 := rfl
theorem slot4_0 (a0 a1 a2 a3 : AccountView) : slot4 a0 a1 a2 a3 0 = a0 := rfl
theorem slot4_1 (a0 a1 a2 a3 : AccountView) : slot4 a0 a1 a2 a3 1 = a1 := rfl
theorem slot4_2 (a0 a1 a2 a3 : AccountView) : slot4 a0 a1 a2 a3 2 = a2 := rfl
theorem slot4_3 (a0 a1 a2 a3 : AccountView) : slot4 a0 a1 a2 a3 3 = a3 := rfl
theorem slot5_0 (a0 a1 a2 a3 a4 : AccountView) : slot5 a0 a1 a2 a3 a4 0 = a0 := rfl
theorem slot5_1 (a0 a1 a2 a3 a4 : AccountView) : slot5 a0 a1 a2 a3 a4 1 = a1 := rfl
theorem slot5_2 (a0 a1 a2 a3 a4 : AccountView) : slot5 a0 a1 a2 a3 a4 2 = a2 := rfl
theorem slot5_3 (a0 a1 a2 a3 a4 : AccountView) : slot5 a0 a1 a2 a3 a4 3 = a3 := rfl
theorem slot5_4 (a0 a1 a2 a3 a4 : AccountView) : slot5 a0 a1 a2 a3 a4 4 = a4 := rfl

theorem query_run_seqRight {ι α β : Type} {l : Nat} (q : Query ι l α) (r : Query ι l β)
    (p : Query.Cursor ι) :
    (q *> r).run p = (q.run p >>= fun _ => r.run p) := rfl

theorem scalar_run_seqRight {α β : Type} (v : Scalar α) (w : Scalar β) :
    (v *> w).run = (v.run >>= fun _ => w.run) := rfl

theorem dsl_ite_true {α : Type} (a b : α) : (if True then a else b) = a := rfl
theorem dsl_ite_false {α : Type} (a b : α) : (if False then a else b) = b := rfl
theorem dsl_bool_ite_true {α : Type} (a b : α) : (if (true = true) then a else b) = a := rfl
theorem dsl_bool_ite_false {α : Type} (a b : α) : (if (false = true) then a else b) = b := rfl

theorem scalar_run_ite {α : Type} (c : Prop) [Decidable c] (a b : Scalar α) :
    (if c then a else b).run = fun s => if c then a.run s else b.run s := by
  split
  all_goals rfl

theorem scalar_run_dite {α : Type} (c : Prop) [Decidable c]
    (a : c → Scalar α) (b : ¬ c → Scalar α) :
    (if h : c then a h else b h).run =
      fun s => if h : c then (a h).run s else (b h).run s := by
  split
  all_goals rfl

theorem scalar_run_cond {α : Type} (c : Bool) (a b : Scalar α) :
    (cond c a b).run = fun s => if c then a.run s else b.run s := by
  cases c
  all_goals rfl

theorem scalar_run_option {α β : Type} (o : Option β) (n : Scalar α) (f : β → Scalar α) :
    (match o with | none => n | some v => f v).run =
      fun s => match o with | none => n.run s | some v => (f v).run s := by
  cases o
  all_goals rfl

theorem query_run_ite {ι α : Type} {l : Nat} (c : Prop) [Decidable c]
    (a b : Query ι l α) (p : Query.Cursor ι) :
    (if c then a else b).run p = fun s => if c then a.run p s else b.run p s := by
  split
  all_goals rfl

theorem query_run_dite {ι α : Type} {l : Nat} (c : Prop) [Decidable c]
    (a : c → Query ι l α) (b : ¬ c → Query ι l α) (p : Query.Cursor ι) :
    (if h : c then a h else b h).run p =
      fun s => if h : c then (a h).run p s else (b h).run p s := by
  split
  all_goals rfl

theorem query_run_cond {ι α : Type} {l : Nat} (c : Bool)
    (a b : Query ι l α) (p : Query.Cursor ι) :
    (cond c a b).run p = fun s => if c then a.run p s else b.run p s := by
  cases c
  all_goals rfl

theorem query_run_option {ι α β : Type} {l : Nat} (o : Option β)
    (n : Query ι l α) (f : β → Query ι l α) (p : Query.Cursor ι) :
    (match o with | none => n | some v => f v).run p =
      fun s => match o with | none => n.run p s | some v => (f v).run p s := by
  cases o
  all_goals rfl

theorem writes_emit_ite (c : Prop) [Decidable c] (a b : LeanSVM.Writes)
    (p : Ptr) (done : SolanaM Unit) :
    (if c then a else b).emit p done =
      fun s => if c then a.emit p done s else b.emit p done s := by
  split
  all_goals rfl

theorem writes_emit_dite (c : Prop) [Decidable c]
    (a : c → LeanSVM.Writes) (b : ¬ c → LeanSVM.Writes) (p : Ptr) (done : SolanaM Unit) :
    (if h : c then a h else b h).emit p done =
      fun s => if h : c then (a h).emit p done s else (b h).emit p done s := by
  split
  all_goals rfl

theorem solanaM_ite_eta {α : Type} (c : Prop) [Decidable c] (a b : SolanaM α) :
    (if c then a else b) = fun s => if c then a s else b s := by
  split
  all_goals rfl

theorem solanaM_dite_eta {α : Type} (c : Prop) [Decidable c]
    (a : c → SolanaM α) (b : ¬ c → SolanaM α) :
    (if h : c then a h else b h) = fun s => if h : c then a h s else b h s := by
  split
  all_goals rfl

section UnrollElab
open Lean Meta Elab Term

/-- Shared base unfold table for declarative handler unrolling (`unroll_handler`, `dsl_entry`, etc.). -/
def unrollBaseDecls : Array Name := #[
  ``VerifiedHandler.run, ``VerifiedHandler.toUpdate,
  ``VerifiedHandlerEv.run, ``VerifiedHandlerEv.toUpdateEv,
  ``Query.Update.run, ``UpdateEv.run,
  ``VerifiedHandler.guardedRead, ``VerifiedHandler.checkSpecs,
  ``VerifiedHandler.checkDistinct, ``VerifiedHandler.AccountSpec.check,
  ``VerifiedHandler.noClock,
  ``Query.pure, ``Query.bind, ``Query.check, ``Query.branch, ``Query.same, ``Query.Key.ptr,
  ``Query.size, ``Query.lamports, ``Query.requireLamports,
  ``Query.writable, ``Query.signer, ``Query.tag, ``Query.word, ``Query.byte, ``Query.u16,
  ``Query.arg, ``Query.ixLen, ``Query.argAt, ``Query.add, ``Query.satAdd, ``Query.sub,
  ``Query.min, ``Query.mulDiv,
  ``Query.Scalar.query, ``Query.Scalar.pure, ``Query.Scalar.bind, ``Query.Scalar.require,
  ``Query.Scalar.ite, ``Query.Scalar.when, ``Query.Scalar.add, ``Query.Scalar.satAdd,
  ``Query.Scalar.sub, ``Query.Scalar.min, ``Query.Scalar.mulDiv,
  ``DslArith.checkedAdd, ``DslArith.checkedSub, ``DslArith.checkedMul, ``DslArith.checkedDiv,
  ``DslArith.mulDivFloor, ``DslArith.mulDivCeil, ``DslArith.bpsFloor, ``DslArith.bpsCeil,
  ``DslArith.satSub, ``DslArith.requireLe, ``DslArith.requireLt, ``DslArith.requireEq,
  ``DslArith.requireNe, ``DslArith.requirePos,
  ``DslArith.pubkeyEq4, ``DslArith.requirePubkeyEq4,
  ``DeclEvent.emit, ``DeclEvent.silent, ``DeclEvent.of, ``Query.Event.emit,
  ``LeanSVM.Writes.emit, ``LeanSVM.Writes.put, ``LeanSVM.Writes.nil
]

/-- Shared kernel-`rfl` rewrite table (bind/pure/seqRight + `if` reductions) for handler unrolling. -/
def unrollCoreRflLemmas : Array Name := #[
  ``Query.run_bind, ``Query.run_pure, ``query_run_seqRight,
  ``Query.Scalar.run_bind, ``Query.Scalar.run_pure, ``scalar_run_seqRight,
  ``dsl_ite_true, ``dsl_ite_false, ``dsl_bool_ite_true, ``dsl_bool_ite_false
]

/-- Shared `slot2`..`slot5` projection `rfl` lemmas used by `unroll_handler`. -/
def unrollSlotRflLemmas : Array Name := #[
  ``slot2_0, ``slot2_1,
  ``slot3_0, ``slot3_1, ``slot3_2,
  ``slot4_0, ``slot4_1, ``slot4_2, ``slot4_3,
  ``slot5_0, ``slot5_1, ``slot5_2, ``slot5_3, ``slot5_4
]

/-- Full `rfl` rewrite table for `unroll_handler`. -/
def unrollRflLemmas : Array Name :=
  unrollCoreRflLemmas ++ unrollSlotRflLemmas

/-- Reduce `(Prod.mk a b).1` and `(Prod.mk a b).2` definitionally (`rfl`). -/
private partial def reduceProdProj (e : Expr) : MetaM Expr :=
  Meta.transform e (post := fun sub => do
    if sub.isAppOfArity ``Prod.fst 3 then
      let arg := sub.getArg! 2
      if arg.isAppOfArity ``Prod.mk 4 then
        return .done (arg.getArg! 2)
    else if sub.isAppOfArity ``Prod.snd 3 then
      let arg := sub.getArg! 2
      if arg.isAppOfArity ``Prod.mk 4 then
        return .done (arg.getArg! 3)
    else if sub.isProj then
      match sub with
      | .proj ``Prod idx s =>
        if s.isAppOfArity ``Prod.mk 4 then
          return .done (if idx == 0 then s.getArg! 2 else s.getArg! 3)
      | _ => pure ()
    return .done sub)

/-- Given `k : ty → retTy` where `ty` is a (possibly nested) `Prod`, construct `(k', h : k = k')`
    where `k'` destructures every `Prod` layer via `Prod.casesOn` so LCNF mono unboxes all tuple
    elements at join points (no `lcAny` join-point parameters). -/
private partial def destructureProdFun (k : Expr) : MetaM (Option (Expr × Expr)) := do
  let kTy ← whnfR (← inferType k)
  let .forallE _ dom retTy _ := kTy | return none
  if retTy.hasLooseBVars then return none
  let domWhnf ← whnfR dom
  if !domWhnf.isAppOfArity ``Prod 2 then return none
  -- Skip if `k` already immediately pattern-matches its `Prod` parameter.
  if let .lam _ _ body _ := k then
    if body.isAppOf ``Prod.casesOn then return none
  let uRet ← getLevel retTy
  let rec go (vars : List (Expr × Expr)) (mkVal : List Expr → Expr) : MetaM (Expr × Expr) := do
    match vars with
    | [] =>
      let arg := mkVal []
      let orig := k.beta #[arg]
      let reduced ← reduceProdProj orig
      let reflPrf := mkApp2 (mkConst ``Eq.refl [uRet]) retTy reduced
      return (reduced, reflPrf)
    | (v, vTy) :: rest =>
      let vTyW ← whnfR vTy
      if vTyW.isAppOfArity ``Prod 2 then
        let uA := vTyW.getAppFn.constLevels![0]!
        let uB := vTyW.getAppFn.constLevels![1]!
        let tyA := vTyW.getArg! 0
        let tyB := vTyW.getArg! 1
        withLocalDeclD `x tyA fun x =>
        withLocalDeclD `y tyB fun y => do
          let pair := mkApp4 (mkConst ``Prod.mk [uA, uB]) tyA tyB x y
          let (innerBody, innerPrf) ← go ((x, tyA) :: (y, tyB) :: rest)
            (fun vals => match vals with
              | x' :: y' :: tail =>
                let p' := mkApp4 (mkConst ``Prod.mk [uA, uB]) tyA tyB x' y'
                mkVal (p' :: tail)
              | _ => mkVal (pair :: vals))
          let motiveBody ← mkLambdaFVars #[v] retTy
          let altBody ← mkLambdaFVars #[x, y] innerBody
          let body := mkApp5 (mkConst ``Prod.casesOn [uRet, uA, uB]) tyA tyB motiveBody v altBody
          let origAtV := k.beta #[mkVal (v :: (rest.map Prod.fst))]
          let motiveEq ← mkLambdaFVars #[v] (mkApp3 (mkConst ``Eq [uRet]) retTy origAtV body)
          let altPrf ← mkLambdaFVars #[x, y] innerPrf
          let prf := mkApp5 (mkConst ``Prod.casesOn [Level.zero, uA, uB]) tyA tyB motiveEq v altPrf
          return (body, prf)
      else
        go rest (fun tail => mkVal (v :: tail))
  withLocalDeclD `p domWhnf fun p => do
    let (body, prfAtP) ← go [(p, domWhnf)] (fun vs => vs.headD p)
    let k' ← mkLambdaFVars #[p] body
    let eqPrf ← mkAppOptM ``funext #[domWhnf, none, k, k', ← mkLambdaFVars #[p] prfAtP]
    return some (k', eqPrf)

/-- Simproc rewriting `m >>= k` (for `SolanaM (α × β)`) to destructure `k`'s `Prod` argument so
    join points pass unboxed scalar registers instead of `lcAny` boxed `Prod` projections. -/
private def destructureSolanaMProdBind : Simp.Simproc := fun e => do
  if !e.isAppOfArity ``Bind.bind 6 then return .continue
  let args := e.getAppArgs
  let mTy := args[0]!
  if !mTy.isConstOf ``LeanSVM.SolanaM then return .continue
  let k := args[5]!
  let some (k', hK) ← destructureProdFun k | return .continue
  let e' := mkAppN e.getAppFn (args.set! 5 k')
  let prf ← mkCongrArg (mkAppN e.getAppFn (args.extract 0 5)) hK
  return .continue (some { expr := e', proof? := some prf })

/-- Push stuck `.run` / `.emit` projections inside `if`/`dite`/`cond`/`Option` branches and
    destructure `Prod`-typed `SolanaM.bind` continuations so nested `Scalar.bind` / `Query.branch`
    / `Writes` do-blocks lower directly to scalar sBPF join points (zero closure join points,
    zero `lcAny` join params, zero heap). Returns `(e, none)` when no stuck projection occurs,
    preserving kernel `rfl` on straight-line handlers. -/
def lowerDslControl (unfoldDecls rflLemmas : Array Name) (e : Expr) :
    MetaM (Expr × Option Expr) := do
  let used := e.getUsedConstants
  if !used.contains ``Query.Scalar.run && !used.contains ``Query.run &&
      !used.contains ``LeanSVM.Writes.emit then
    return (e, none)
  let mut thms : SimpTheorems := {}
  for n in unfoldDecls do
    thms ← thms.addDeclToUnfold n
  for n in rflLemmas do
    thms ← thms.addConst n
  for n in #[``scalar_run_ite, ``scalar_run_dite, ``scalar_run_cond, ``scalar_run_option,
             ``query_run_ite, ``query_run_dite, ``query_run_cond, ``query_run_option,
             ``writes_emit_ite, ``writes_emit_dite] do
    thms ← thms.addConst n
  let simprocs ← Simp.getSimprocs
  let ctx ← Simp.mkContext
    (config := { zeta := true, beta := true, iota := true, proj := true, decide := true })
    (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  let (res1, _) ← Simp.main e ctx (methods := Simp.mkDefaultMethodsCore #[simprocs])
  if res1.proof?.isNone then
    return (e, none)
  let mut thmsEta : SimpTheorems := {}
  for n in #[``solanaM_ite_eta, ``solanaM_dite_eta] do
    thmsEta ← thmsEta.addConst n
  let ctxEta ← Simp.mkContext
    (config := { zeta := true, beta := true, iota := true, proj := true, decide := true })
    (simpTheorems := #[thmsEta]) (congrTheorems := ← getSimpCongrTheorems)
  let (resEta, _) ← Simp.main res1.expr ctxEta
  let mut prodProcs : Simp.Simprocs := {}
  prodProcs := prodProcs.addCore
    #[.const ``Bind.bind 6, .star, .star, .star, .star, .star, .star]
    ``destructureSolanaMProdBind false (.inl destructureSolanaMProdBind)
  let ctx2 ← Simp.mkContext
    (config := { zeta := false, beta := false, iota := false, proj := false, decide := false })
    (simpTheorems := #[]) (congrTheorems := ← getSimpCongrTheorems)
  let (res2, _) ← Simp.main resEta.expr ctx2 (methods := Simp.mkDefaultMethodsCore #[prodProcs])
  let prf12? ← match res1.proof?, resEta.proof? with
    | none, none => pure none
    | some p1, none => pure (some p1)
    | none, some pe => pure (some pe)
    | some p1, some pe => pure (some (← mkEqTrans p1 pe))
  let prf? ← match prf12?, res2.proof? with
    | none, none => pure none
    | some p12, none => pure (some p12)
    | none, some p2 => pure (some p2)
    | some p12, some p2 => pure (some (← mkEqTrans p12 p2))
  return (res2.expr, prf?)

/-- Lower any `Pubkey` `BEq`/`bne` (`instBEqPubkey`) comparisons to inline 4-word `UInt64` compares.
    Returns `(e, none)` without running `simp` when `instBEqPubkey` does not occur, preserving `rfl`. -/
def lowerPubkeyEq4 (e : Expr) : MetaM (Expr × Option Expr) := do
  if !e.getUsedConstants.contains ``LeanSVM.Verify.instBEqPubkey then
    return (e, none)
  let mut thms : SimpTheorems := {}
  thms ← thms.addConst ``DslArith.pubkey_beq_eq_pubkeyEq4
  thms ← thms.addConst ``DslArith.pubkey_bne_eq_not_pubkeyEq4
  thms ← thms.addDeclToUnfold ``DslArith.pubkeyEq4
  let ctx ← Simp.mkContext
    (config := { zeta := true, beta := true, iota := true, proj := true })
    (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  let (res, _) ← Simp.main e ctx
  return (res.expr, res.proof?)

/-- Unrolling recurses once per bound value, past Lean's default limit of 512, so the unrolling
elaborators set their own. The limit is the elaborator's only: the kernel checks the result as always. -/
def withUnrollDepth {α : Type} (x : TermElabM α) : TermElabM α :=
  withTheReader Core.Context (fun c => { c with maxRecDepth := max c.maxRecDepth 4096 }) x

private def unrollHandlerCore (extra : Array Name) (e : Expr) : TermElabM Expr := withUnrollDepth do
  let base := unrollBaseDecls ++ (← LeanSVM.Verify.DslUnroll.dslUnrollDecls)
  let mut thms : SimpTheorems := {}
  for n in base ++ extra do
    thms ← thms.addDeclToUnfold n
  for n in unrollRflLemmas do
    thms ← thms.addConst n
  let ctx ← Simp.mkContext
    (config := { zeta := true, beta := true, iota := true, proj := true, decide := true })
    (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  let (e1, _) ← dsimp e ctx
  let (e2, hCtrl?) ← lowerDslControl (base ++ extra) unrollRflLemmas e1
  let (e3, hPk?) ← lowerPubkeyEq4 e2
  let ty ← inferType e
  let proof ← match hCtrl?, hPk? with
    | none, none => mkAppOptM ``Eq.refl #[ty, e]
    | some hC, none => mkEqSymm hC
    | none, some hP => mkEqSymm hP
    | some hC, some hP => mkEqSymm (← mkEqTrans hC hP)
  mkAppOptM ``verifiedBody #[ty, e3, e, proof]

/-- Flatten a declarative handler application into straight-line, zero-allocation `SolanaM`,
    anchored to the original spec by kernel `Eq.refl` via `verifiedBody`. -/
elab "unroll_handler " "[" ds:ident,* "]" t:term : term => do
  let mut extra : Array Name := #[]
  for id in ds.getElems do
    extra := extra.push (← realizeGlobalConstNoOverloadWithInfo id)
  let e ← elabTerm t none
  unrollHandlerCore extra e

elab "unroll_handler " t:term : term => do
  let e ← elabTerm t none
  unrollHandlerCore #[] e

end UnrollElab

end LeanSVM.Verify.DslEvent
