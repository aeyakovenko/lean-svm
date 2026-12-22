import LeanSVM.Verify.DslGenericEntry

/-!
# `Query.withTrailing`: an account looked up by key among the trailing accounts (lean-svm#188)

The lookup walks the trailing accounts in passed order until the key matches. Every entry it walks past,
the found one included, must be a first occurrence: a duplicate marker is refused. The query `q` then reads
the found account as role `none`, next to the declared roles `some i`.

`findTrailing` applies the standard account check to the account found, so with an `owner` it must also hold
lamports (lean-svm#173).
-/

namespace LeanSVM.Verify.Query

variable {ι α : Type} {l : Nat}

/-- Walk `rem` entries from `cur` for the account with the key at `key`. -/
@[specialize] def findRun (key : Ptr) (missing dupErr : UInt64) (cur : AccountView) (rem : UInt64) :
    SolanaM AccountView :=
  if h : rem = 0 then SolanaM.fail missing
  else
    AccountView.requireNonDup cur dupErr >>= fun _ =>
    pubkeyEq (AccountView.keyPtr cur) key >>= fun hit =>
    if hit then Pure.pure cur
    else AccountView.nextCursor cur >>= fun next => findRun key missing dupErr next (rem - 1)
termination_by rem.toNat
decreasing_by
  have hpos : 0 < rem.toNat := Nat.pos_of_ne_zero fun z => h (UInt64.toNat_inj.mp z)
  have h1 : (1 : UInt64).toNat = 1 := rfl
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1]
  omega

/-- The lookup by key in the list of trailing accounts. Declared accounts are not in the list: a transaction
that repeats a declared account after them has a `dup` entry, so the account is never found here, and a handler
that wants it must compare with its declared accounts first. -/
def findEval (key : Pubkey) (missing dupErr : UInt64) : List TrailEntry → Except UInt64 TrailEntry
  | [] => .error missing
  | e :: es =>
    if e.dup then .error dupErr else if e.key = key then .ok e else findEval key missing dupErr es

/-- What a successful lookup says about the list. -/
theorem findEval_ok {key : Pubkey} {missing dupErr : UInt64} {es : List TrailEntry} {e : TrailEntry}
    (h : findEval key missing dupErr es = .ok e) : e ∈ es ∧ e.key = key ∧ e.dup = false := by
  induction es with
  | nil => cases h
  | cons a es ih =>
    rw [findEval] at h
    split at h
    · cases h
    · rename_i first
      split at h
      · rename_i hit
        cases h
        exact ⟨.head _, hit, Bool.eq_false_iff.mpr first⟩
      · exact ⟨.tail _ (ih h).1, (ih h).2⟩

theorem findRun_spec {key : Ptr} {k : Pubkey} {missing dupErr : UInt64} {s : SvmState}
    (hk : readPubkey s key = k) (es : List TrailEntry) :
    ∀ (cur : AccountView) (rem : UInt64), rem.toNat = es.length → Walks s cur es →
      match findEval k missing dupErr es with
      | .ok e => e.dup = false ∧ ∃ acc, findRun key missing dupErr cur rem s = .ok acc s ∧ ReadsAs s acc e
      | .error err => findRun key missing dupErr cur rem s = .err err s := by
  induction es with
  | nil =>
    intro cur rem hr _
    have h0 : rem = 0 := UInt64.toNat_inj.mp hr
    simp only [findEval]
    rw [findRun, dite_eq_left h0]
    rfl
  | cons e es ih =>
    intro cur rem hr walk
    obtain ⟨marker, reads, next, step, rest⟩ := walk
    have hr' : rem.toNat = es.length + 1 := by simpa using hr
    have h0 : rem ≠ 0 := fun h => by simp [h] at hr'
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have sub : (rem - 1).toNat = es.length := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1]
      omega
    have unfoldRun : findRun key missing dupErr cur rem =
        (AccountView.requireNonDup cur dupErr >>= fun _ =>
          pubkeyEq (AccountView.keyPtr cur) key >>= fun hit =>
          if hit then Pure.pure cur
          else AccountView.nextCursor cur >>= fun n => findRun key missing dupErr n (rem - 1)) := by
      rw [findRun, dite_eq_right h0]
    cases hd : e.dup with
    | true =>
      simp only [findEval, hd, ite_true]
      rw [unfoldRun]
      simp only [Bind.bind, SolanaM.bind, marker, hd, ite_true]
    | false =>
      have view := reads hd
      have eq : pubkeyEq (AccountView.keyPtr cur) key s = .ok (decide (e.key = k)) s :=
        (pubkeyEq_ok_iff ..).mpr ⟨by rw [view.key, hk], rfl⟩
      have run : findRun key missing dupErr cur rem s =
          if e.key = k then .ok cur s else findRun key missing dupErr next (rem - 1) s := by
        rw [unfoldRun]
        simp only [Bind.bind, SolanaM.bind, marker, hd, Bool.false_eq_true, ite_false, eq, decide_eq_true_eq]
        split
        · rfl
        · simp only [SolanaM.bind, step]
      simp only [findEval, hd, Bool.false_eq_true, ite_false]
      by_cases hit : e.key = k
      · simp only [hit, ite_true]
        exact ⟨hd, cur, by rw [run, ite_eq_left hit], view⟩
      · simp only [hit, ite_false]
        have tail := ih next (rem - 1) sub rest
        rw [run, ite_eq_right hit]
        exact tail

/-- The declared roles plus the looked-up account as `none`. -/
@[inline] def Cursor.extend (p : Cursor ι) (acc : AccountView) : Cursor (Option ι) :=
  ⟨fun | none => acc | some i => p.slot i, p.ix, p.pid, p.rest⟩

def Inputs.extend (x : Inputs ι) (e : TrailEntry) : Inputs (Option ι) where
  key | none => e.key | some i => x.key i
  acct | none => e.acct | some i => x.acct i
  writable | none => e.writable | some i => x.writable i
  signer | none => e.signer | some i => x.signer i
  ix := x.ix
  pid := x.pid
  rest := x.rest

theorem Decodes.extend {x : Inputs ι} {p : Cursor ι} {s : SvmState} (h : Decodes l x p s) {acc : AccountView}
    {e : TrailEntry} (view : ReadsAs s acc e) : Decodes l (x.extend e) (p.extend acc) s where
  key k fit := by
    cases k with
    | program => exact h.key .program trivial
    | account i =>
      cases i with
      | none => exact view.key
      | some i => exact h.key (.account i) trivial
    | owner i =>
      cases i with
      | none => exact view.owner
      | some i => exact h.key (.owner i) trivial
    | field i o =>
      cases i with
      | none => exact view.field o fit
      | some i => exact h.key (.field i o) fit
  writable i := by cases i with
    | none => exact view.writable
    | some i => exact h.writable i
  signer i := by cases i with
    | none => exact view.signer
    | some i => exact h.signer i
  size i := by cases i with
    | none => exact view.size
    | some i => exact h.size i
  byte i o fit := by cases i with
    | none => exact view.byte o fit
    | some i => exact h.byte i o fit
  tag i o fit := by cases i with
    | none => exact view.tag o fit
    | some i => exact h.tag i o fit
  word i o fit := by cases i with
    | none => exact view.word o fit
    | some i => exact h.word i o fit
  arg := h.arg
  ixLen := h.ixLen
  argByteAt := h.argByteAt
  argAt := h.argAt
  lamports i := by cases i with
    | none => exact view.lamports
    | some i => exact h.lamports i
  restCount := h.restCount
  restWalk := h.restWalk

/-- Run `q` with the trailing account whose key is `key` as role `none`. Fails with `missing` if no
trailing account has it, and with `dupErr` on reaching a duplicate marker. -/
@[inline] def withTrailing (key : Key ι) (missing dupErr : UInt64) (q : Query (Option ι) l α) : Query ι l α :=
  ⟨fun p => findRun (key.ptr p) missing dupErr p.rest.start p.rest.count >>= fun acc => q.run (p.extend acc),
    fun x => findEval (key.get x) missing dupErr x.rest >>= fun e => q.eval (x.extend e),
    fun x => key.fits x ∧
      ∀ e, findEval (key.get x) missing dupErr x.rest = .ok e → q.bounded (x.extend e), by
    intro x p s h bound
    have spec := findRun_spec (missing := missing) (dupErr := dupErr) (h.key key bound.1) x.rest
      p.rest.start p.rest.count h.restCount h.restWalk
    cases found : findEval (key.get x) missing dupErr x.rest with
    | error err =>
      rw [found] at spec
      simp only [Bind.bind, SolanaM.bind, spec]
      rfl
    | ok e =>
      rw [found] at spec
      obtain ⟨_, acc, run, view⟩ := spec
      simp only [Bind.bind, SolanaM.bind, run]
      exact q.valid (h.extend view) (bound.2 e found)⟩

/-- `withTrailing`, then the standard account check on the account found. `spec` refers to it as `none`. -/
@[inline] def findTrailing (key : Key ι) (missing dupErr : UInt64)
    (spec : VerifiedHandler.AccountSpec (Option ι)) (q : Query (Option ι) l α) : Query ι l α :=
  withTrailing key missing dupErr (spec.check none >>= fun _ => q)

/-- `n` declared accounts, then any number of trailing accounts for `withTrailing`. Unroll with
`unroll_entry_flat`. -/
@[inline] def withPrefixTrailing {β : Type} (n : Nat) (input : Ptr) (dupErr : UInt64)
    (kont : Cursor (Fin n) → SolanaM β) : SolanaM β := do
  let num ← Input.numAccounts input
  SolanaM.require (num >= UInt64.ofNat n) Err.notEnoughAccountKeys
  DslGenericEntry.parseSlotsFlat n (Input.firstAccount input) dupErr fun slots cur => do
    let after ← Input.skipAccounts cur (num - UInt64.ofNat n)
    let ixLen ← rawLoadU64 after
    let ixPtr := after + 8
    kont ⟨slots, { ptr := ixPtr, len := ixLen }, ixPtr + ixLen, ⟨cur, num - UInt64.ofNat n⟩⟩

end LeanSVM.Verify.Query
