import LeanSVM.Verify.QueryUpdate
import LeanSVM.Verify.HandlerLedger

/-! Validated account closure: query guards, optional clock and scalar compute, clearing
    word stores to `target`, full lamport transfer from `target` to `dest`, and event log. -/
namespace LeanSVM.Verify.Query
open ConstructiveChainAuto HandlerContract TxForward TxCommitFrame

structure Close (ι : Type) (len : UInt64) (α β : Type) where
  target : ι
  dest : ι
  read : Query ι len.toNat α
  compute : α → UInt64 → Scalar β
  fields : α → UInt64 → β → LeanSVM.Writes
  /-- Event emitted on closure, receiving `(decoded, slot, computed, drainedTargetLamports)`. -/
  event : α → UInt64 → β → UInt64 → Event

namespace Close
variable {ι α β : Type} {len : UInt64} (u : Close ι len α β)

@[inline] def tail (target dest : AccountView) (total : UInt64) (e : Event) : SolanaM Unit := do
  AccountView.setLamports dest total
  AccountView.setLamports target 0
  e.emit

@[inline] def run (clock : SolanaM UInt64) (p : Cursor ι) : SolanaM Unit := do
  SolanaM.require (p.ix.len >= len) Err.invalidInstructionData
  let a ← u.read.run p
  let slot ← clock
  let b ← (u.compute a slot).run
  let lam ← AccountView.lamports (p.slot u.target)
  let dstLam ← AccountView.lamports (p.slot u.dest)
  let total ← checkedAdd64 dstLam lam
  (u.fields a slot b).emit (AccountView.dataPtr (p.slot u.target))
    (tail (p.slot u.target) (p.slot u.dest) total (u.event a slot b lam))

/-- Run a close handler that does not need a clock syscall (`slot := 0`). -/
@[inline] def runNoClock (p : Cursor ι) : SolanaM Unit :=
  u.run (Pure.pure (f := SolanaM) 0) p

def eval (x : Inputs ι) (slot : UInt64) : Except UInt64 Contract.Words := do
  if x.ix.size < len.toNat then throw Err.invalidInstructionData
  let a ← u.read.eval x
  let b ← (u.compute a slot).eval
  if (x.acct u.dest).lamports.toNat + (x.acct u.target).lamports.toNat < 2 ^ 64 then
    return (u.fields a slot b).words
  else throw Err.arithmeticOverflow

def Bounded : Prop := ∀ x : Inputs ι, len.toNat ≤ x.ix.size → u.read.bounded x
def Safe : Prop := ∀ x slot fields, u.eval x slot = .ok fields →
  x.key u.target ≠ x.key u.dest ∧ x.writable u.target = true ∧ x.writable u.dest = true ∧
  (x.acct u.target).owner = x.pid ∧ Contract.Fits (x.acct u.target).data.size fields
def contract (target dest : Pubkey) (lam : UInt64) : Except UInt64 Contract.Words → Contract
  | .error _ => .require false
  | .ok fields => .seq (.words target fields) (.transfer target dest lam)
def model (x : Inputs ι) (slot : UInt64) : Contract :=
  contract (x.key u.target) (x.key u.dest) (x.acct u.target).lamports (u.eval x slot)

theorem eval_ok (x : Inputs ι) (slot : UInt64) (fs : Contract.Words) :
    u.eval x slot = .ok fs ↔ len.toNat ≤ x.ix.size ∧
      (x.acct u.dest).lamports.toNat + (x.acct u.target).lamports.toNat < 2 ^ 64 ∧
      ∃ v, u.read.eval x = .ok v ∧ ∃ b, (u.compute v slot).eval = .ok b ∧
        (u.fields v slot b).words = fs := by
  unfold eval
  by_cases h : len.toNat ≤ x.ix.size
  · simp only [h, Nat.not_lt.mpr h, ↓reduceIte, true_and, succeeds_bind]
    by_cases nw : (x.acct u.dest).lamports.toNat + (x.acct u.target).lamports.toNat < 2 ^ 64
    · simp only [nw, ↓reduceIte, true_and, Pure.pure, Except.pure, Except.ok.injEq]
    · simp only [nw, ↓reduceIte, false_and, iff_false]
      rintro ⟨_, _, _, _, eq⟩
      cases eq
  · simp only [h, Nat.lt_of_not_ge h, ↓reduceIte, false_and]
    exact iff_false_intro fun e => by cases e

theorem foreign (x : Inputs ι) (slot : UInt64) {owner pid : Pubkey} (ne : pid ≠ owner) :
    (u.model x slot).Foreign owner pid := by
  unfold model
  cases u.eval x slot with
  | error => exact ne
  | ok fs =>
    refine ⟨?_, ne⟩
    induction fs with
    | nil => exact ne
    | cons _ _ ih => exact ⟨ne, ih⟩

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

theorem enabled (safe : u.Safe) (index : ι → Fin ms.length) (slot : UInt64) :
    let x := inputs c ms sg ix pid index
    (u.model x slot).Enabled (fun _ _ => False) ⟨pid, ms, sg⟩ c.acctOrEmpty ↔
      ∃ fields, u.eval x slot = .ok fields := by
  let x := inputs c ms sg ix pid index
  dsimp only [model]
  cases eq : u.eval (inputs c ms sg ix pid index) slot with
  | error => simp [contract, Contract.Enabled]
  | ok fields =>
    obtain ⟨ne, wrT, wrD, own, fit⟩ := safe x slot fields eq
    have nw := ((u.eval_ok x slot fields).mp eq).2.1
    refine ⟨fun _ => ⟨fields, rfl⟩, fun _ => ⟨Contract.words_enabled wrT own fit, ?_⟩⟩
    exact ⟨ne, wrT, wrD, ((Contract.words (x.key u.target) fields).metadata c.acctOrEmpty _).2.1.trans own,
      by rw [Contract.words_lamports]
         exact UInt64.le_refl _, by rwa [Contract.words_lamports]⟩

/-- Closing an enabled target drains its lamports so outer commit reaps it to `none`. -/
theorem reaped (safe : u.Safe) (index : ι → Fin ms.length) (slot : UInt64)
    (ok : ∃ fields, u.eval (inputs c ms sg ix pid index) slot = .ok fields) :
    let x := inputs c ms sg ix pid index
    (u.model x slot).commit ⟨pid, ms, sg⟩ c (x.key u.target) = none := by
  obtain ⟨fields, eq⟩ := ok
  obtain ⟨_, wrT, _, _, _⟩ := safe (inputs c ms sg ix pid index) slot fields eq
  dsimp only [model]
  rw [eq]
  dsimp only [inputs] at wrT ⊢
  simp only [contract, Contract.commit, Contract.apply, wrT, ↓reduceIte,
    Contract.words_lamports, UInt64.sub_self, BEq.rfl]

/-- Footprint of a validated close: target data plus the two 8-byte lamports headers. -/
def dirty {n : Nat} (b : TxSlotBundle c ms sg ix pid n) (i j : Fin n) (x : Ptr) : Prop :=
  dirtyData b [i] x ∨ inSpan (b.slotPtr i + ABI.accLamportsOffset) 8 x ∨
  inSpan (b.slotPtr j + ABI.accLamportsOffset) 8 x

def Performs (out : SvmStep Unit) (w : SvmState) (target dest : AccountView) (lam dstLam : UInt64) :
    Except UInt64 Contract.Words → Prop
  | .error e => ∃ t, out = .err e t
  | .ok fields => ∃ event : Event, out =
      wordStores (AccountView.dataPtr target) fields (tail target dest (dstLam + lam) event) w

theorem performs (bound : u.Bounded) {x : Inputs ι} {p : Cursor ι} {s w : SvmState}
    {clock : SolanaM UInt64} {slot : UInt64} (packet : p.ix.len.toNat = x.ix.size)
    (reads : len.toNat ≤ x.ix.size → Decodes len.toNat x p s) (time : clock s = .ok slot w)
    (lamT : AccountView.lamports (p.slot u.target) w = .ok (x.acct u.target).lamports w)
    (lamD : AccountView.lamports (p.slot u.dest) w = .ok (x.acct u.dest).lamports w) :
    Performs (u.run clock p s) w (p.slot u.target) (p.slot u.dest)
      (x.acct u.target).lamports (x.acct u.dest).lamports (u.eval x slot) := by
  have enough : decide (p.ix.len ≥ len) = true ↔ len.toNat ≤ x.ix.size := by
    rw [decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le, packet]
  unfold run eval
  by_cases h : len.toNat ≤ x.ix.size
  · simp only [SolanaM.require, enough.mpr h, Nat.not_lt.mpr h, ↓reduceIte, Bind.bind, SolanaM.bind,
      Pure.pure, SolanaM.pure, u.read.valid (reads h) (bound x h), Except.bind, result]
    cases hq : u.read.eval x with
    | error => exact ⟨s, rfl⟩
    | ok a =>
      simp only [result, time, Scalar.valid]
      cases hc : (u.compute a slot).eval with
      | error => exact ⟨w, rfl⟩
      | ok b =>
        by_cases nw : (x.acct u.dest).lamports.toNat + (x.acct u.target).lamports.toNat < 2 ^ 64
        · simp only [lamT, lamD, checkedAdd64, SolanaM.require, decide_eq_true_eq,
            u64_add_ge_self_iff, nw, ↓reduceIte, Pure.pure, Except.pure]
          exact ⟨u.event a slot b (x.acct u.target).lamports, congrFun ((u.fields a slot b).valid _ _) w⟩
        · simp only [lamT, lamD, checkedAdd64, SolanaM.require, decide_eq_true_eq,
            u64_add_ge_self_iff, nw, ↓reduceIte, throw, throwThe, MonadExceptOf.throw]
          exact ⟨w, rfl⟩
  · simp only [SolanaM.require, mt enough.mp h, Nat.lt_of_not_ge h, ↓reduceIte]
    exact ⟨s, rfl⟩

def Written (x : Inputs ι) (slot : UInt64) (target dest : AccountView) (st t : SvmState) : Prop :=
  ∃ fields w, u.eval x slot = .ok fields ∧ MemStackOr st w (fun _ => False) ∧
    t.mem = (((Contract.writeWords (AccountView.dataPtr target) w fields).writeU64
      (dest + ABI.accLamportsOffset) ((x.acct u.dest).lamports + (x.acct u.target).lamports)).writeU64
      (target + ABI.accLamportsOffset) 0).mem

open Contract in
/-- Validate any checked account close after routing, from any state with the serialized memory, whatever it
assumes about called programs. -/
theorem verifyAt (safe : u.Safe) (bound : u.Bounded) (b : TxSlotBundle c ms sg ix pid ms.length)
    (index : ι → Fin ms.length) (full : ∀ j, b.nonDup (index j) = true)
    (st : SvmState) (same : st.mem = b.sPre.mem) (slot : UInt64)
    {clock : SolanaM UInt64} {w : SvmState} {prog : SolanaM Unit}
    (time : TxExecState (fun _ => False) clock st slot w)
    (route : prog st = u.run clock (slotCursor b index) st) :
    let i := index u.target
    let j := index u.dest
    let x := inputs c ms sg ix pid index
    Verified (u.model x slot) (fun _ _ => False) ⟨pid, ms, sg⟩ c st
      prog (dirty b i j) (u.Written x slot (b.slotPtr i) (b.slotPtr j) b.sPre) := by
  let i := index u.target
  let j := index u.dest
  let x := inputs c ms sg ix pid index
  have before : MemStackOr b.sPre w (fun _ => False) := fun x h => (time.mem x h).trans (congrFun same x)
  have readLam (k : ι) : AccountView.lamports (b.slotPtr (index k)) w = .ok (x.acct k).lamports w := by
    have info := b.slot_info (full k)
    have hdr : SpanValid (b.slotPtr (index k)) 88 := ⟨Nat.le_trans (by decide) info.1, by
      change _ + 88 < _
      omega⟩
    have eq := before.readU64_outside hdr (off := ABI.accLamportsOffset) (by decide) (fun _ _ => id)
    exact (fwd_lamports ..).run.trans (congrArg (fun v => SvmStep.ok v w) (eq.trans info.2.2.2.2.2.1))
  have result : Performs (prog st) w (b.slotPtr i) (b.slotPtr j)
      (x.acct u.target).lamports (x.acct u.dest).lamports (u.eval x slot) := by
    rw [route]
    exact u.performs bound (p := slotCursor b index) (x := x) b.ixSlice_len_toNat
      (decodeSlots b index full (Update.memStackOr_of_mem_eq same)) time.run (readLam u.target) (readLam u.dest)
  dsimp only [model]
  cases eq : u.eval (inputs c ms sg ix pid index) slot with
  | error e =>
    rw [show u.eval x slot = _ from eq] at result
    obtain ⟨t, err⟩ := result
    have dis : ¬ (contract (b.key i) (b.key j) (b.acct i).lamports (.error e)).Enabled
        (fun _ _ => False) ⟨pid, ms, sg⟩ c.acctOrEmpty := by simp [contract, Enabled]
    exact ⟨by rw [show prog _ = _ from err]
              exact .err dis, fun h => False.elim (dis h)⟩
  | ok fs =>
    rw [show u.eval x slot = _ from eq] at result
    obtain ⟨event, ok⟩ := result
    obtain ⟨ne, _, _, _, fit⟩ := safe x slot fs eq
    let t1 := writeWords (b.dataPtr i) w fs
    let t2 := t1.writeU64 (b.slotPtr j + ABI.accLamportsOffset) ((b.acct j).lamports + (b.acct i).lamports)
    obtain ⟨tPost, hLog, hMem⟩ := Contract.logged event.id event.a event.b event.c event.d
      (t2.writeU64 (b.slotPtr i + ABI.accLamportsOffset) 0)
    have tailCert := fwd_bind (f := fun _ => AccountView.setLamports (b.slotPtr i) 0 >>= fun _ => event.emit)
      (fwd_rawStoreU64 _ _ t1 (lamports_bound (s := ⟨pid, ms, sg⟩) (b := b) (full u.dest)).2)
      (fwd_bind (f := fun _ => event.emit)
        (fwd_rawStoreU64 _ 0 t2 (lamports_bound (s := ⟨pid, ms, sg⟩) (b := b) (full u.target)).2) hLog)
    have run1 := run_stores (b := b) (i := i) (fields := fs) (st := w) (full u.target) fit (fwd_pure t1 ())
    have enc1 := encode_words (s := ⟨pid, ms, sg⟩) (b := b) (i := i) (fields := fs)
      (full u.target) fit before (MemStackOr.stack_then before run1.mem) rfl
    let cont := wordStores (b.dataPtr i) fs
      (tail (b.slotPtr i) (b.slotPtr j) ((b.acct j).lamports + (b.acct i).lamports) event)
    have runAll := fwd_bind (f := fun _ => cont) time (run_stores_then (full u.target) fit tailCert)
    have exec : TxExecState (dirty b i j) prog st () tPost :=
      { runAll.weaken fun _ hx => by
          rcases hx with hF | hD | hJ | hI | hF2
          · exact False.elim hF
          · exact Or.inl hD
          · exact Or.inr (Or.inr hJ)
          · exact Or.inr (Or.inl hI)
          · exact False.elim hF2 with
        run := ok.trans ((CheckedDispatch.bind_ok (f := fun _ => cont) time.run).symm.trans runAll.run) }
    have bytes := encode_close (s := ⟨pid, ms, sg⟩) (b := b) (full u.target) (full u.dest) ne enc1
      (MemStackOr.stack_then before run1.mem) hMem
    have en : (contract (b.key i) (b.key j) (b.acct i).lamports (.ok fs)).Enabled
        (fun _ _ => False) ⟨pid, ms, sg⟩ c.acctOrEmpty := by
      have h := (u.enabled safe index slot).mpr ⟨fs, eq⟩
      dsimp only [model] at h
      rwa [eq] at h
    exact ⟨by rw [show prog _ = _ from exec.run]
              exact .ok en bytes, fun _ => ⟨(), tPost, exec, fs, w, eq, before, hMem⟩⟩

open Contract in
/-- `verifyAt` on the serialized state of `serializeTx`. -/
theorem verifySlots (safe : u.Safe) (bound : u.Bounded) (b : TxSlotBundle c ms sg ix pid ms.length)
    (index : ι → Fin ms.length) (full : ∀ j, b.nonDup (index j) = true)
    (sp slot : UInt64) {clock : SolanaM UInt64} {w : SvmState} {prog : SolanaM Unit}
    (time : TxExecState (fun _ => False) clock { b.sPre with stackSp := sp } slot w)
    (route : let st := { b.sPre with stackSp := sp }
      prog st = u.run clock (slotCursor b index) st) :
    let i := index u.target
    let j := index u.dest
    let x := inputs c ms sg ix pid index
    Verified (u.model x slot) (fun _ _ => False) ⟨pid, ms, sg⟩ c { b.sPre with stackSp := sp }
      prog (dirty b i j) (u.Written x slot (b.slotPtr i) (b.slotPtr j) b.sPre) :=
  verifyAt u safe bound b index full { b.sPre with stackSp := sp } rfl slot time route

theorem verify (safe : u.Safe) (bound : u.Bounded) (S : LocalTxSetup c ms sg ix pid) (index : ι → Fin ms.length)
    (sp slot : UInt64) {clock : SolanaM UInt64} {w : SvmState} {prog : SolanaM Unit}
    (time : TxExecState (fun _ => False) clock { S.slots.sPre with stackSp := sp } slot w)
    (route : let st := { S.slots.sPre with stackSp := sp }
      prog st = u.run clock (cursor S index) st) :
    let i := index u.target
    let j := index u.dest
    let x := inputs c ms sg ix pid index
    Verified (u.model x slot) (fun _ _ => False) ⟨pid, ms, sg⟩ c { S.slots.sPre with stackSp := sp }
      prog (dirty S.slots i j) (u.Written x slot (S.slots.slotPtr i) (S.slots.slotPtr j) S.slots.sPre) :=
  verifySlots u safe bound S.slots index (fun _ => S.nonDup _) sp slot time route

/-- Validate a clock-free account close (`runNoClock`, with `slot := 0`). -/
theorem verifyNoClock (safe : u.Safe) (bound : u.Bounded) (S : LocalTxSetup c ms sg ix pid)
    (index : ι → Fin ms.length) (sp : UInt64) {prog : SolanaM Unit}
    (route : let st := { S.slots.sPre with stackSp := sp }
      prog st = u.runNoClock (cursor S index) st) :
    let i := index u.target
    let j := index u.dest
    let x := inputs c ms sg ix pid index
    Verified (u.model x 0) (fun _ _ => False) ⟨pid, ms, sg⟩ c { S.slots.sPre with stackSp := sp }
      prog (dirty S.slots i j) (u.Written x 0 (S.slots.slotPtr i) (S.slots.slotPtr j) S.slots.sPre) :=
  verify u safe bound S index sp 0 (fwd_pure _ 0) route

/-- When `eval` rejects, the close contract is disabled on any account database. -/
theorem disabled_of_eval_err {pda : Pubkey → Pubkey → Prop} {s : Scope} {db : AccountDb}
    (x : Inputs ι) (slot : UInt64) (rej : ∀ fields, u.eval x slot ≠ .ok fields) :
    ¬ (u.model x slot).Enabled pda s db :=
  Update.disabled_of_except_err
    (f := contract (x.key u.target) (x.key u.dest) (x.acct u.target).lamports)
    rej fun _ => by simp [contract, Contract.Enabled]

/-- Aliasing `target` and `dest` unconditionally disables the close contract. -/
theorem disabled_of_alias {pda : Pubkey → Pubkey → Prop} {s : Scope} {db : AccountDb}
    (x : Inputs ι) (slot : UInt64) (alias : x.key u.target = x.key u.dest) :
    ¬ (u.model x slot).Enabled pda s db := by
  dsimp only [model]
  cases u.eval x slot with
  | error => simp [contract, Contract.Enabled]
  | ok _ =>
    intro h
    exact h.2.1 alias

/-- Aliasing `target` and `dest` rolls back any close `Outcome`, leaving `c.accts` unchanged. -/
theorem reject_alias {pda : Pubkey → Pubkey → Prop} {s : Scope} {ok : Bool} {next : Pubkey → Option ChainAcct}
    (x : Inputs ι) (slot : UInt64) (alias : x.key u.target = x.key u.dest)
    (run : (u.model x slot).Outcome pda s c ok next) :
    ok = false ∧ next = c.accts :=
  Update.outcome_rollback_of_disabled
    (u.disabled_of_alias (pda := pda) (s := s) (db := c.acctOrEmpty) x slot alias) run

/-- Any close query guard enforcing `x.key i ≠ x.key j` causes aliased keys to roll back with `c.accts` unchanged. -/
theorem reject_alias_keys {pda : Pubkey → Pubkey → Prop} {s : Scope} {ok : Bool}
    {next : Pubkey → Option ChainAcct} (x : Inputs ι) (slot : UInt64) {i j : ι}
    (disj : ∀ fields, u.eval x slot = .ok fields → x.key i ≠ x.key j) (alias : x.key i = x.key j)
    (run : (u.model x slot).Outcome pda s c ok next) :
    ok = false ∧ next = c.accts :=
  Update.outcome_rollback_of_disabled
    (u.disabled_of_eval_err (pda := pda) (s := s) (db := c.acctOrEmpty) x slot fun fs eq => disj fs eq alias) run

/-- Aliasing `target` and `dest` rolls back `executeChainTxn`, leaving `c.accts` unchanged. -/
theorem reject_alias_txn {pda : Pubkey → Pubkey → Prop} {prog : Ptr → SolanaM Unit}
    (x : Inputs ι) (slot : UInt64) (alias : x.key u.target = x.key u.dest)
    (v : (u.model x slot).Validates pda ⟨pid, ms, sg⟩ c
      (prog ACC_MEM_LO (serializeTx c ms sg ix pid))) :
    (executeChainTxn c pid prog ms sg ix).accts = c.accts :=
  (u.reject_alias x slot alias (Contract.refines v)).2

/-- Closing an account owned by a non-SPL program preserves `LedgerFunds` across reaping. -/
theorem ledger {pda : Pubkey → Pubkey → Prop} {s : Scope} {next : Chain} {ok : Bool}
    (x : Inputs ι) (slot : UInt64) (run : (u.model x slot).Outcome pda s c ok next.accts)
    (token : s.program ≠ splTokenProgId) (initial : LedgerFunds c) : LedgerFunds next :=
  run.ledger (u.foreign x slot token) initial

end Close
end LeanSVM.Verify.Query
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.Query.Close."
