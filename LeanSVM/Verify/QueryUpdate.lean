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

theorem enabled (safe : u.Safe) (index : ι → Fin ms.length) (slot : UInt64) :
    let x := inputs c ms sg ix pid index
    (u.model x slot).Enabled (fun _ _ => False) ⟨pid, ms, sg⟩ c.acctOrEmpty ↔
      ∃ fields, u.eval x slot = .ok fields := by
  let x := inputs c ms sg ix pid index
  dsimp only [model]
  cases eq : u.eval (inputs c ms sg ix pid index) slot with
  | error => simp [contract, Contract.Enabled]
  | ok fields =>
    obtain ⟨wr, own, fit⟩ := safe x slot fields eq
    exact ⟨fun _ => ⟨fields, rfl⟩, fun _ => Contract.words_enabled wr own fit⟩

/-- Any two states with identical memory satisfy `MemStackOr` with empty write region. -/
theorem memStackOr_of_mem_eq {s1 s2 : SvmState} (hMem : s2.mem = s1.mem) :
    MemStackOr s1 s2 (fun _ => False) := fun x _ => congrFun hMem x

open Contract in
/-- `verifyAt` for a cursor that also carries trailing accounts: `es` is what the query sees in them. -/
theorem verifyDecoded (u : Query.Update ι len α β) (safe : u.Safe) (bound : u.Bounded)
    (b : TxSlotBundle c ms sg ix pid ms.length) (index : ι → Fin ms.length)
    (full : ∀ j, b.nonDup (index j) = true) (es : List TrailEntry) (rest : Trailing) (st : SvmState)
    (same : st.mem = b.sPre.mem)
    (reads : len.toNat ≤ ix.size → Decodes len.toNat { inputs c ms sg ix pid index with rest := es }
      { slotCursor b index with rest := rest } st)
    (slot : UInt64)
    {clock : SolanaM UInt64} {w : SvmState} {prog : SolanaM Unit}
    (time : TxExecState (fun _ => False) clock st slot w)
    (route : prog st = u.run clock { slotCursor b index with rest := rest } st) :
    let i := index u.target
    let x : Inputs ι := { inputs c ms sg ix pid index with rest := es }
    Verified (u.model x slot) (fun _ _ => False) ⟨pid, ms, sg⟩ c st
      prog (dirtyData b [i]) (u.Written x slot (b.dataPtr i) b.sPre) := by
  let i := index u.target
  let x : Inputs ι := { inputs c ms sg ix pid index with rest := es }
  have result : Performs (prog st) w (b.dataPtr i) (u.eval x slot) := by
    rw [route]
    exact u.performs bound (p := { slotCursor b index with rest := rest }) (x := x) b.ixSlice_len_toNat
      reads time.run
  have before : MemStackOr b.sPre w (fun _ => False) := fun x h => (time.mem x h).trans (congrFun same x)
  dsimp only [model]
  cases eq : u.eval { inputs c ms sg ix pid index with rest := es } slot with
  | error e =>
    rw [show u.eval x slot = _ from eq] at result
    obtain ⟨t, err⟩ := result
    have disabled : ¬ (contract (b.key i) (.error e)).Enabled (fun _ _ => False)
        ⟨pid, ms, sg⟩ c.acctOrEmpty := by simp [contract, Enabled]
    refine ⟨?_, fun h => False.elim (disabled h)⟩
    rw [err]
    exact .err disabled
  | ok fs =>
    rw [show u.eval x slot = _ from eq] at result
    obtain ⟨event, ok⟩ := result
    obtain ⟨wr, own, fit⟩ := safe x slot fs eq
    have run := run_words (b := b) (i := i) (fields := fun _ => fs) (finish := fun _ => event.emit)
      (full _) fit time (fwd_log64 ..)
    have done := (CheckedDispatch.bind_ok (f := fun _ => wordStores (b.dataPtr i) fs event.emit) time.run)
    have exec : TxExecState (dirtyData b [i]) prog st () _ :=
      { run with run := ok.trans (done.symm.trans run.run) }
    have bytes := encode_words (s := ⟨pid, ms, sg⟩) (b := b) (i := i) (fields := fs)
      (full _) fit before (fun x h => (exec.mem x h).trans (congrFun same x)) rfl
    refine ⟨?_, fun _ => ⟨(), _, exec, fs, w, eq, before, rfl⟩⟩
    rw [exec.run]
    exact .ok (words_enabled wr own fit) bytes

/-- Validate any checked update after routing, from any state with the serialized memory, whatever it assumes
about called programs. The action's pure layout proof covers authorization and bounds. No premise mentions the
outcome of the transaction. -/
theorem verifyAt (u : Query.Update ι len α β) (safe : u.Safe) (bound : u.Bounded)
    (b : TxSlotBundle c ms sg ix pid ms.length) (index : ι → Fin ms.length)
    (full : ∀ j, b.nonDup (index j) = true) (st : SvmState) (same : st.mem = b.sPre.mem) (slot : UInt64)
    {clock : SolanaM UInt64} {w : SvmState} {prog : SolanaM Unit}
    (time : TxExecState (fun _ => False) clock st slot w)
    (route : prog st = u.run clock (slotCursor b index) st) :
    let i := index u.target
    let x := inputs c ms sg ix pid index
    Verified (u.model x slot) (fun _ _ => False) ⟨pid, ms, sg⟩ c st
      prog (dirtyData b [i]) (u.Written x slot (b.dataPtr i) b.sPre) :=
  verifyDecoded u safe bound b index full [] ⟨0, 0⟩ st same
    (decodeSlots b index full (memStackOr_of_mem_eq same)) slot time route

open Contract in
/-- `verifyAt` on the serialized state of `serializeTx`. -/
theorem verifySlots (safe : u.Safe) (bound : u.Bounded) (b : TxSlotBundle c ms sg ix pid ms.length)
    (index : ι → Fin ms.length) (full : ∀ j, b.nonDup (index j) = true)
    (sp slot : UInt64) {clock : SolanaM UInt64} {w : SvmState} {prog : SolanaM Unit}
    (time : TxExecState (fun _ => False) clock { b.sPre with stackSp := sp } slot w)
    (route : let st := { b.sPre with stackSp := sp }
      prog st = u.run clock (slotCursor b index) st) :
    let i := index u.target
    let x := inputs c ms sg ix pid index
    Verified (u.model x slot) (fun _ _ => False) ⟨pid, ms, sg⟩ c { b.sPre with stackSp := sp }
      prog (dirtyData b [i]) (u.Written x slot (b.dataPtr i) b.sPre) :=
  verifyAt u safe bound b index full { b.sPre with stackSp := sp } rfl slot time route

theorem verify (safe : u.Safe) (bound : u.Bounded) (S : LocalTxSetup c ms sg ix pid) (index : ι → Fin ms.length)
    (sp slot : UInt64) {clock : SolanaM UInt64} {w : SvmState} {prog : SolanaM Unit}
    (time : TxExecState (fun _ => False) clock { S.slots.sPre with stackSp := sp } slot w)
    (route : let st := { S.slots.sPre with stackSp := sp }
      prog st = u.run clock (cursor S index) st) :
    let i := index u.target
    let x := inputs c ms sg ix pid index
    Verified (u.model x slot) (fun _ _ => False) ⟨pid, ms, sg⟩ c { S.slots.sPre with stackSp := sp }
      prog (dirtyData S.slots [i]) (u.Written x slot (S.slots.dataPtr i) S.slots.sPre) :=
  verifySlots u safe bound S.slots index (fun _ => S.nonDup _) sp slot time route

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
    size, writable, signer, tag, word, byte, arg, ixLen, argAt, branch, add, satAdd, sub, min, mulDiv,
    Scalar.query, Scalar.pure, Scalar.bind, Scalar.specialize, Scalar.require, Scalar.ite, Scalar.when,
    Scalar.mulDiv, Scalar.add, Scalar.satAdd, Scalar.sub, Scalar.min, Scalar.run_bind, Scalar.run_pure,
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
    writable, signer, tag, byte, word, arg, ixLen, argAt, satAdd, sub, min, Scalar.query,
    Scalar.eval_ok_bind, Scalar.eval_ok_pure, Scalar.eval_ok_require, Scalar.eval_ok_when,
    Scalar.eval_ite, Scalar.eval_satAdd, Scalar.sub, Scalar.min,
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
    writable, signer, tag, byte, word, arg, ixLen, argAt, branch, satAdd, sub, min, Scalar.query,
    Scalar.satAdd, Scalar.sub, Scalar.min,
    succeeds_test, Except.ok.injEq,
    true_and, and_true, forall_const, implies_true, forall_eq', decide_eq_true_eq, beq_iff_eq,
    forall_and, Bool.and_eq_true, and_imp, Query.Fits, AccountRegion.fits]
    try simp only [query_bind, Except.ok.injEq, exists_eq_left', exists_unit, succeeds_test, and_true,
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

section ScalarCombinatorRegression

private def scalarUpdateDemo : Update Unit 16 (UInt64 × UInt64) UInt64 where
  target := ()
  read := do
    check (← writable ()) Err.invalidAccountData
    check (← same (.owner ()) .program) Err.illegalOwner
    check ((← size ()) >= 16) Err.invalidAccountData
    let depSlot ← word () 0
    let cd ← word () 8
    return (depSlot, cd)
  compute v slot := do
    let (depSlot, cd) := v
    let unlock ← Scalar.ite (cd > 0) (do
      let u ← Scalar.satAdd depSlot cd
      Scalar.require (slot >= u) 7001
      return u) (return depSlot)
    let bonus ← Scalar.satAdd unlock (← Scalar.ite (slot > unlock) (return 10) (return 0))
    return bonus
  fields _ _ res := Writes.put 0 res Writes.nil
  event _ _ res := ⟨1, res, 0, 0, 0⟩

private theorem scalarUpdateDemo_bounded : scalarUpdateDemo.Bounded := by
  intro x _
  svm_query_bounds [scalarUpdateDemo]

private theorem scalarUpdateDemo_eval_ok_cooldown_guard (x : Inputs Unit) (slot : UInt64)
    (fs : Contract.Words) (hOk : scalarUpdateDemo.eval x slot = .ok fs)
    (hCd : 0 < (byteArrayReadU64 (x.acct ()).data 8).toNat) :
    Min.min ((byteArrayReadU64 (x.acct ()).data 0).toNat + (byteArrayReadU64 (x.acct ()).data 8).toNat)
      (2 ^ 64 - 1) ≤ slot.toNat := by
  rw [Update.eval_ok] at hOk
  obtain ⟨_, v, hv, res, hComp, _⟩ := hOk
  svm_query_ok [scalarUpdateDemo] at hv
  obtain ⟨_, _, _, rfl⟩ := hv
  dsimp only [scalarUpdateDemo] at hComp
  have hGt : decide (byteArrayReadU64 (x.acct ()).data (UInt64.toNat 8) > 0) = true :=
    decide_eq_true (UInt64.lt_iff_toNat_lt.mpr hCd)
  rw [Scalar.eval_ok_bind] at hComp
  obtain ⟨unlock, hU, _⟩ := hComp
  simp only [Scalar.eval_ite, hGt, ↓reduceIte, Scalar.eval_ok_bind, Scalar.eval_ok_require,
    Scalar.eval_ok_pure] at hU
  obtain ⟨u, hSat, _, hGuard, _⟩ := hU
  rw [decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le] at hGuard
  exact (Scalar.eval_satAdd_toNat _ _ hSat).symm ▸ hGuard

private theorem scalarUpdateDemo_satAdd_clamps_run_err (x : Inputs Unit) (p : Cursor Unit)
    (s w : SvmState) (clock : SolanaM UInt64) (hPkt : p.ix.len.toNat = x.ix.size)
    (hDec : 16 ≤ x.ix.size → Decodes 16 x p s)
    (hClk : clock s = .ok 100 w)
    (hLen : 16 ≤ x.ix.size) (hWr : x.writable () = true) (hOwn : (x.acct ()).owner = x.pid)
    (hSz : (UInt64.ofNat (x.acct ()).data.size) ≥ 16)
    (hDep : byteArrayReadU64 (x.acct ()).data 0 = 0xFFFFFFFFFFFFFFF0)
    (hCd : byteArrayReadU64 (x.acct ()).data 8 = 32) :
    ∃ t, scalarUpdateDemo.run clock p s = .err 7001 t := by
  have hErr : scalarUpdateDemo.eval x 100 = .error 7001 := by
    have hNotLt : ¬ x.ix.size < (16 : UInt64).toNat := Nat.not_lt.mpr hLen
    have hSame : decide (Key.get x (.owner ()) = Key.get x .program) = true :=
      decide_eq_true hOwn
    have hSzB : decide (UInt64.ofNat (x.acct ()).data.size ≥ 16) = true := decide_eq_true hSz
    unfold Update.eval scalarUpdateDemo
    simp only [hNotLt, ↓reduceIte, Bind.bind, Except.bind, Pure.pure, Except.pure,
      Query.bind, Query.check, Query.writable, Query.same, Query.size, Query.word, Query.pure,
      hWr, hSame, hSzB, Scalar.bind, Scalar.ite, Scalar.satAdd, Scalar.require]
    rw [show byteArrayReadU64 (x.acct ()).data (0 : UInt64).toNat = 0xFFFFFFFFFFFFFFF0 from hDep,
      show byteArrayReadU64 (x.acct ()).data (8 : UInt64).toNat = 32 from hCd]
    rfl
  have hPerf := scalarUpdateDemo.performs scalarUpdateDemo_bounded hPkt hDec hClk
  rw [hErr] at hPerf
  exact hPerf

end ScalarCombinatorRegression

end LeanSVM.Verify.Query
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.Query."
