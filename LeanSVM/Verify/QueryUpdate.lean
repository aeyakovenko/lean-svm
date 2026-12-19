import LeanSVM.Verify.QueryDecode

namespace LeanSVM.Verify.Query
open ConstructiveChainAuto HandlerContract TxForward TxCommitFrame

structure Event where
  id : UInt64
  a : UInt64
  b : UInt64
  c : UInt64
  d : UInt64

@[inline] def Event.emit (e : Event) := log64 e.id e.a e.b e.c e.d

/-- Query the entry snapshot, read the clock, calculate the final values and
commit a batch of writes to a single account. -/
structure Update (ι : Type) (len : UInt64) (α β : Type) where
  target : ι
  read : Query ι len.toNat α
  compute : α → UInt64 → Scalar β
  fields : α → UInt64 → β → LeanSVM.Writes
  event : α → UInt64 → β → Event

namespace Update
variable {ι α β : Type} {len : UInt64} (u : Update ι len α β)

@[inline] def run (clock : SolanaM UInt64) (p : Cursor ι) : SolanaM Unit := do
  SolanaM.require (p.ix.len >= len) Err.invalidInstructionData
  let a ← u.read.run p
  let slot ← clock
  let b ← (u.compute a slot).run
  (u.fields a slot b).emit (AccountView.dataPtr (p.slot u.target)) (u.event a slot b).emit

def eval (x : Inputs ι) (slot : UInt64) : Except UInt64 Contract.Words := do
  if x.ix.size < len.toNat then throw Err.invalidInstructionData
  let a ← u.read.eval x
  let b ← (u.compute a slot).eval
  return (u.fields a slot b).words

/-- Includes reads on the path to rejection. The instruction length check precedes the query. -/
def Bounded : Prop := ∀ x : Inputs ι, len.toNat ≤ x.ix.size → u.read.bounded x

/-- Write permissions and bounds for successful computations. -/
def Safe : Prop :=
  ∀ x slot fields, u.eval x slot = .ok fields →
    x.writable u.target = true ∧ (x.acct u.target).owner = x.pid ∧
    Contract.Fits (x.acct u.target).data.size fields

/-- Generated writes need no growth and consume none of the transaction resize budget. -/
theorem Safe.stores {x : Inputs ι} {slot fields} (safe : u.Safe) (ok : u.eval x slot = .ok fields)
    (delta : Int) (f : UInt64 × UInt64) (mem : f ∈ fields) :
    (region x u.target delta).store f.1.toNat 8 = some (region x u.target delta) := by
  obtain ⟨wr, own, fits⟩ := safe x slot fields ok
  exact Query.store wr own (fits f mem) delta

def contract (key : Pubkey) : Except UInt64 Contract.Words → Contract
  | .error _ => .require false
  | .ok fields => .words key fields

def model (x : Inputs ι) (slot : UInt64) := contract (x.key u.target) (u.eval x slot)

/-- On failure preserve the exact error code. On success the only memory operations
after the clock are the declared stores followed by a log. -/
def Performs (out : SvmStep Unit) (w : SvmState) (p : Ptr) : Except UInt64 Contract.Words → Prop
  | .error e => ∃ t, out = .err e t
  | .ok fields => ∃ event : Event, out = wordStores p fields event.emit w

theorem performs (bound : u.Bounded) {x : Inputs ι} {p : Cursor ι} {s w : SvmState}
    {clock : SolanaM UInt64} {slot : UInt64}
    (packet : p.ix.len.toNat = x.ix.size) (reads : len.toNat ≤ x.ix.size → Decodes len.toNat x p s)
    (time : clock s = .ok slot w) :
    Performs (u.run clock p s) w (AccountView.dataPtr (p.slot u.target)) (u.eval x slot) := by
  have enough : decide (p.ix.len ≥ len) = true ↔ len.toNat ≤ x.ix.size := by
    rw [decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le, packet]
  unfold run eval
  by_cases h : len.toNat ≤ x.ix.size
  · simp only [SolanaM.require, (enough.mpr h), Nat.not_lt.mpr h, ↓reduceIte, Bind.bind, SolanaM.bind,
      Pure.pure, SolanaM.pure, u.read.valid (reads h) (bound x h), Except.bind, result]
    cases hq : u.read.eval x with
    | error e => exact ⟨s, rfl⟩
    | ok a =>
      simp only [result, time, Scalar.valid]
      cases hc : (u.compute a slot).eval with
      | error e => exact ⟨w, rfl⟩
      | ok b =>
        refine ⟨u.event a slot b, ?_⟩
        exact congrFun ((u.fields a slot b).valid _ _) w
  · simp only [SolanaM.require, mt enough.mp h, Nat.lt_of_not_ge h, ↓reduceIte]
    exact ⟨s, rfl⟩

/-- Raw readback for clients that need a typed view of the updated record. -/
def Written (x : Inputs ι) (slot : UInt64) (p : Ptr) (st t : SvmState) : Prop :=
  ∃ fields w, u.eval x slot = .ok fields ∧ MemStackOr st w (fun _ => False) ∧
    t.mem = (Contract.writeWords p w fields).mem

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
theorem foreign (x : Inputs ι) (slot : UInt64) {owner pid : Pubkey} (ne : pid ≠ owner) :
    (u.model x slot).Foreign owner pid := by
  unfold model
  cases u.eval x slot with
  | error => exact ne
  | ok fs =>
    induction fs with
    | nil => exact ne
    | cons _ _ ih => exact ⟨ne, ih⟩

theorem enabled (safe : u.Safe) (index : ι → Fin ms.length) :
    let x := inputs c ms sg ix pid index
    (u.model x c.slot).Enabled (fun _ _ => False) ⟨pid, ms, sg⟩ c.acctOrEmpty ↔
      ∃ fields, u.eval x c.slot = .ok fields := by
  let x := inputs c ms sg ix pid index
  dsimp only [model]
  cases eq : u.eval (inputs c ms sg ix pid index) c.slot with
  | error => simp [contract, Contract.Enabled]
  | ok fields =>
    obtain ⟨wr, own, fit⟩ := safe x c.slot fields eq
    exact ⟨fun _ => ⟨fields, rfl⟩, fun _ => Contract.words_enabled wr own fit⟩

open Contract in
/-- Validate any checked update after routing. The action's pure layout proof covers
authorization and bounds. No premise mentions the outcome of the transaction. -/
theorem verifySlots (safe : u.Safe) (bound : u.Bounded) (b : TxSlotBundle c ms sg ix pid ms.length)
    (index : ι → Fin ms.length) (full : ∀ j, b.nonDup (index j) = true)
    (sp : UInt64) {clock : SolanaM UInt64} {w : SvmState} {prog : SolanaM Unit}
    (time : TxExecState (fun _ => False) clock { b.sPre with stackSp := sp } c.slot w)
    (route : let st := { b.sPre with stackSp := sp }
      prog st = u.run clock (slotCursor b index) st) :
    let i := index u.target
    let x := inputs c ms sg ix pid index
    Verified (u.model x c.slot) (fun _ _ => False) ⟨pid, ms, sg⟩ c { b.sPre with stackSp := sp }
      prog (dirtyData b [i]) (u.Written x c.slot (b.dataPtr i) b.sPre) := by
  let i := index u.target
  let x := inputs c ms sg ix pid index
  let st := { b.sPre with stackSp := sp }
  have result : Performs (prog st) w (b.dataPtr i) (u.eval x c.slot) := by
    rw [show prog st = _ from route]
    exact u.performs bound (p := slotCursor b index) (x := x) b.ixSlice_len_toNat
      (decodeSlots b index full (MemStackOr.refl _ _)) time.run
  dsimp only [model]
  cases eq : u.eval (inputs c ms sg ix pid index) c.slot with
  | error e =>
    rw [show u.eval x c.slot = _ from eq] at result
    obtain ⟨t, err⟩ := result
    have disabled : ¬ (contract (b.key i) (.error e)).Enabled (fun _ _ => False)
        ⟨pid, ms, sg⟩ c.acctOrEmpty := by simp [contract, Enabled]
    refine ⟨?_, fun h => False.elim (disabled h)⟩
    rw [show prog _ = _ from err]
    exact .err disabled
  | ok fs =>
    rw [show u.eval x c.slot = _ from eq] at result
    obtain ⟨event, ok⟩ := result
    obtain ⟨wr, own, fit⟩ := safe x c.slot fs eq
    have run := run_words (b := b) (i := i) (fields := fun _ => fs) (finish := fun _ => event.emit)
      (full _) fit time (fwd_log64 ..)
    have done := (CheckedDispatch.bind_ok (f := fun _ => wordStores (b.dataPtr i) fs event.emit) time.run)
    have exec : TxExecState (dirtyData b [i]) prog st () _ :=
      { run with run := ok.trans (done.symm.trans run.run) }
    have bytes := encode_words (s := ⟨pid, ms, sg⟩) (b := b) (i := i) (fields := fs)
      (full _) fit time.mem exec.mem rfl
    refine ⟨?_, fun _ => ⟨(), _, exec, fs, w, eq, time.mem, rfl⟩⟩
    rw [show prog _ = _ from exec.run]
    exact .ok (words_enabled wr own fit) bytes

theorem verify (safe : u.Safe) (bound : u.Bounded) (S : LocalTxSetup c ms sg ix pid) (index : ι → Fin ms.length)
    (sp : UInt64) {clock : SolanaM UInt64} {w : SvmState} {prog : SolanaM Unit}
    (time : TxExecState (fun _ => False) clock { S.slots.sPre with stackSp := sp } c.slot w)
    (route : let st := { S.slots.sPre with stackSp := sp }
      prog st = u.run clock (cursor S index) st) :
    let i := index u.target
    let x := inputs c ms sg ix pid index
    Verified (u.model x c.slot) (fun _ _ => False) ⟨pid, ms, sg⟩ c { S.slots.sPre with stackSp := sp }
      prog (dirtyData S.slots [i]) (u.Written x c.slot (S.slots.dataPtr i) S.slots.sPre) :=
  verifySlots u safe bound S.slots index (fun _ => S.nonDup _) sp time route

/-- Any disabled contract rolls back a chain `Outcome`, leaving `c.accts` unchanged. -/
theorem outcome_rollback_of_disabled {C : Contract} {pda : Pubkey → Pubkey → Prop} {s : Scope}
    {c : Chain} {ok : Bool} {next : Pubkey → Option ChainAcct}
    (dis : ¬ C.Enabled pda s c.acctOrEmpty) (run : C.Outcome pda s c ok next) :
    ok = false ∧ next = c.accts := by
  have hFalse : ok = false := Bool.eq_false_iff.mpr fun h => dis (run.1.mp h)
  exact ⟨hFalse, by simpa [hFalse] using run.2⟩

/-- When an `Except` evaluator rejects, any contract dispatching `.error` to a disabled contract is disabled. -/
theorem disabled_of_except_err {ε α : Type} {e : Except ε α} {f : Except ε α → Contract}
    {pda : Pubkey → Pubkey → Prop} {s : Scope} {db : AccountDb}
    (rej : ∀ a, e ≠ .ok a) (herr : ∀ err, ¬ (f (.error err)).Enabled pda s db) :
    ¬ (f e).Enabled pda s db := by
  cases eq : e with
  | error err => exact herr err
  | ok a => exact False.elim (rej a eq)

/-- When `eval` rejects, the update contract is disabled on any account database. -/
theorem disabled_of_eval_err {pda : Pubkey → Pubkey → Prop} {s : Scope} {db : AccountDb}
    (x : Inputs ι) (slot : UInt64) (rej : ∀ fields, u.eval x slot ≠ .ok fields) :
    ¬ (u.model x slot).Enabled pda s db :=
  disabled_of_except_err (f := contract (x.key u.target)) rej fun _ => by simp [contract, Contract.Enabled]

/-- Any query guard enforcing `x.key i ≠ x.key j` causes aliased keys to roll back with `c.accts` unchanged. -/
theorem reject_alias {pda : Pubkey → Pubkey → Prop} {s : Scope} {ok : Bool} {next : Pubkey → Option ChainAcct}
    (x : Inputs ι) (slot : UInt64) {i j : ι}
    (disj : ∀ fields, u.eval x slot = .ok fields → x.key i ≠ x.key j) (alias : x.key i = x.key j)
    (run : (u.model x slot).Outcome pda s c ok next) :
    ok = false ∧ next = c.accts :=
  outcome_rollback_of_disabled
    (u.disabled_of_eval_err (pda := pda) (s := s) (db := c.acctOrEmpty) x slot fun fs eq => disj fs eq alias) run

/-- Aliased keys that fail an update guard roll back `executeChainTxn` leaving `c.accts` unchanged. -/
theorem reject_alias_txn {pda : Pubkey → Pubkey → Prop} {prog : Ptr → SolanaM Unit}
    (x : Inputs ι) (slot : UInt64) {i j : ι}
    (disj : ∀ fields, u.eval x slot = .ok fields → x.key i ≠ x.key j) (alias : x.key i = x.key j)
    (v : (u.model x slot).Validates pda ⟨pid, ms, sg⟩ c
      (prog ACC_MEM_LO (serializeTx c ms sg ix pid))) :
    (executeChainTxn c pid prog ms sg ix).accts = c.accts :=
  (u.reject_alias x slot disj alias (Contract.refines v)).2

end Update

theorem run_bind {ι α β : Type} {l : Nat} {q : Query ι l α} {f : α → Query ι l β} {p : Query.Cursor ι} :
    (q >>= f).run p = (q.run p >>= fun a => (f a).run p) := rfl

theorem run_pure {ι α : Type} {l : Nat} {a : α} {p : Query.Cursor ι} :
    (Pure.pure a : Query ι l α).run p = Pure.pure a := rfl

theorem choose_bind {α β : Type} {p : Prop} [Decidable p] {m n : SolanaM α} {f : α → SolanaM β} :
    ((if p then m else n) >>= f) = if p then m >>= f else n >>= f := by
  split
  all_goals rfl

/-- Expose the primitive instructions to proofs about raw, possibly unserialized memory. -/
scoped macro "svm_query_run " "[" ds:ident,* "]" " at " h:ident : tactic =>
  `(tactic| simp only [$[$ds:ident],*, Update.run, run_bind, run_pure, specialize, check, same, Key.ptr,
    size, writable, signer, tag, word, byte, arg, ixLen, argAt, branch, add, sub, min, mulDiv,
    Scalar.query, Scalar.mulDiv, Scalar.add, Scalar.sub, Scalar.min,
    Event.emit, Writes.put, Writes.nil, bind_assoc, pure_bind, choose_bind] at $h:ident)

theorem succeeds_bind {α β : Type} {x : Except UInt64 α} {f : α → Except UInt64 β} {y : β} :
    (x >>= f) = .ok y ↔ ∃ v, x = .ok v ∧ f v = .ok y := by
  cases x
  all_goals simp [Bind.bind, Except.bind]

theorem succeeds_test {α : Type} {p : Prop} [Decidable p] {a : α} {e : UInt64} {b : α} :
    (if p then Except.ok a else .error e) = .ok b ↔ p ∧ a = b := by
  split
  all_goals simp_all

theorem query_bind {ι α β : Type} {l : Nat} {q : Query ι l α} {f : α → Query ι l β} {x : Query.Inputs ι} {b : β} :
    (q >>= f).eval x = .ok b ↔ ∃ a, q.eval x = .ok a ∧ (f a).eval x = .ok b := succeeds_bind

theorem query_pure {ι α : Type} {l : Nat} {a b : α} {x : Inputs ι} :
    (Pure.pure a : Query ι l α).eval x = .ok b ↔ a = b := by simp [Pure.pure, Query.pure]

theorem Update.eval_ok {ι α β : Type} {l : UInt64} (a : Update ι l α β) (x : Inputs ι) (slot : UInt64)
    (fs : Contract.Words) : a.eval x slot = .ok fs ↔ l.toNat ≤ x.ix.size ∧
    ∃ v, a.read.eval x = .ok v ∧ ∃ b, (a.compute v slot).eval = .ok b ∧ (a.fields v slot b).words = fs := by
  unfold eval
  split
  · rename_i short
    simp only [Nat.not_le.mpr short, false_and]
    exact iff_false_intro fun h => by cases h
  rename_i fits
  simp only [Nat.le_of_not_lt fits, true_and, succeeds_bind, Pure.pure, Except.pure, Except.ok.injEq]

theorem exists_unit (p : Unit → Prop) : (∃ a, p a) ↔ p () :=
  ⟨fun ⟨⟨⟩, h⟩ => h, fun h => ⟨(), h⟩⟩

/-- Expose the guard conditions without copying the handler's list of checks. -/
scoped macro "svm_query_ok " "[" ds:ident,* "]" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [$[$ds:ident],*, query_bind, query_pure, specialize, check, same, Key.get, size,
    writable, signer, tag, byte, word, arg, ixLen, argAt, sub, min, Scalar.query, Scalar.sub, Scalar.min,
    succeeds_test, Except.ok.injEq, exists_eq_left',
    and_true, decide_eq_true_eq, beq_iff_eq, exists_unit] $[$loc]?)

theorem bounded_bind {ι α β : Type} {l : Nat} {q : Query ι l α} {f : α → Query ι l β} {x : Inputs ι} :
    (q >>= f).bounded x ↔ q.bounded x ∧ ∀ a, q.eval x = .ok a → (f a).bounded x := Iff.rfl

theorem bounds_if {p : Prop} [Decidable p] {a b : Prop} :
    (if p then a else b) ↔ (p → a) ∧ (¬p → b) := by
  split
  all_goals simp [*]

theorem u64_le_ofNat_le {a : UInt64} {n : Nat} (h : a ≤ UInt64.ofNat n) : a.toNat ≤ n := by
  have h1 := UInt64.le_iff_toNat_le.mp h
  rw [UInt64.toNat_ofNat'] at h1
  exact Nat.le_trans h1 (Nat.mod_le _ _)

/-- Compute the bounds required by the actual path, stopping at each failed check. -/
scoped macro "svm_query_bounds " "[" ds:ident,* "]" : tactic =>
  `(tactic| (
    simp only [$[$ds:ident],*, bounded_bind, Pure.pure, Query.pure, specialize, check, same, Key.fits, size,
    writable, signer, tag, byte, word, arg, ixLen, argAt, branch, sub, min, Scalar.query, Scalar.sub, Scalar.min,
    succeeds_test, Except.ok.injEq,
    true_and, and_true, forall_const, implies_true, forall_eq', decide_eq_true_eq, beq_iff_eq,
    forall_and, Bool.and_eq_true, and_imp, Query.Fits, AccountRegion.fits]
    simp only [query_bind, Except.ok.injEq, exists_eq_left', exists_unit, succeeds_test, and_true,
      and_imp, decide_eq_true_eq, bounds_if, implies_true]
    repeat' first
      | apply And.intro
      | intro _
      | exact True.intro
      | refine Nat.le_trans ?_ (UInt64.le_iff_toNat_le.mp (by assumption))
        decide
      | refine Nat.le_trans ?_ (UInt64.le_iff_toNat_le.mp (UInt64.le_of_eq (Eq.symm (by assumption))))
        decide
      | refine Nat.le_trans ?_ (u64_le_ofNat_le (by assumption))
        decide
      | refine Nat.le_trans ?_ (u64_le_ofNat_le (UInt64.le_of_eq (Eq.symm (by assumption))))
        decide
      | refine Nat.le_trans ?_ (by assumption)
        decide))

end LeanSVM.Verify.Query
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.Query."
