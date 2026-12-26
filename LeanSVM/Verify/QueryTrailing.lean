import LeanSVM.Verify.DslUnrollAttr
import LeanSVM.Verify.DslGenericEntry

/-!
# `Query.withTrailing`: an account looked up by key among the trailing accounts (lean-svm#188)

The lookup walks the trailing accounts in passed order until the key matches. Every entry it walks past,
the found one included, must be a first occurrence: a duplicate marker is refused. The query `q` then reads
the found account as role `none`, next to the declared roles `some i`.

`findTrailing` applies the standard account check to the account found, so with an `owner` it must also hold
lamports (lean-svm#173).

`findPassed` looks for an account by address (`findTrailing`) or by its owner and one field of its data.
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

/-- A found account reads the same after any writes outside its own record, which is the `88 + size` bytes
from `acc`: writes to other accounts keep it readable. -/
theorem ReadsAs.frame {s t : SvmState} {acc : AccountView} {e : TrailEntry} (view : ReadsAs s acc e)
    (noWrap : acc.toNat + 88 + e.acct.data.size < 2 ^ 64)
    (kept : ∀ x : UInt64, acc.toNat ≤ x.toNat → x.toNat < acc.toNat + 88 + e.acct.data.size →
      t.mem x = s.mem x) : ReadsAs t acc e := by
  have sizeNat : (UInt64.ofNat e.acct.data.size).toNat = e.acct.data.size :=
    UInt64.toNat_ofNat_of_lt' (by change _ < 2 ^ 64; omega)
  have same (d w : UInt64) (fit : d.toNat + w.toNat ≤ 88 + e.acct.data.size) :
      memEqRange s.mem t.mem (acc + d) w := by
    intro x hx
    have at_ : (acc + d).toNat = acc.toNat + d.toNat := by
      rw [UInt64.toNat_add]
      refine Nat.mod_eq_of_lt ?_
      change _ < 2 ^ 64
      omega
    have lo := hx.1
    have hi := hx.2
    exact (kept x (by omega) (by omega)).symm
  have data (o w : UInt64) (fit : o.toNat + w.toNat ≤ e.acct.data.size) :
      memEqRange s.mem t.mem (AccountView.dataPtr acc + o) w := by
    have h88 : (88 : UInt64).toNat = 88 := rfl
    have eq : AccountView.dataPtr acc + o = acc + (88 + o) := UInt64.add_assoc ..
    have sum : (88 + o : UInt64).toNat = 88 + o.toNat := by
      rw [UInt64.toNat_add, h88]
      refine Nat.mod_eq_of_lt ?_
      change _ < 2 ^ 64
      omega
    rw [eq]
    exact same _ _ (by omega)
  have at_ (d : UInt64) (fit : d.toNat ≤ 88 + e.acct.data.size) : (acc + d).toNat = acc.toNat + d.toNat := by
    rw [UInt64.toNat_add]
    refine Nat.mod_eq_of_lt ?_
    change _ < 2 ^ 64
    omega
  have byteAt (p : Ptr) (h : memEqRange s.mem t.mem p 1) : t.readU8 p = s.readU8 p :=
    (readU8_eq_of_memEqRange h).symm
  have dataAt (o : UInt64) (fit : o.toNat ≤ e.acct.data.size) :
      (AccountView.dataPtr acc + o).toNat = acc.toNat + 88 + o.toNat := by
    have h88 : (88 : UInt64).toNat = 88 := rfl
    have eq : AccountView.dataPtr acc + o = acc + (88 + o) := UInt64.add_assoc ..
    have sum : (88 + o : UInt64).toNat = 88 + o.toNat := by
      rw [UInt64.toNat_add, h88]
      refine Nat.mod_eq_of_lt ?_
      change _ < 2 ^ 64
      omega
    rw [eq, at_ _ (by omega), sum]
    omega
  refine
    { key := (readPubkey_eq_of_memEqRange ?_ (same ABI.accKeyOffset 32 ?_)).symm.trans view.key
      owner := (readPubkey_eq_of_memEqRange ?_ (same ABI.accOwnerOffset 32 ?_)).symm.trans view.owner
      field := fun o fit => ?_
      lamports := ?_
      writable := ?_
      signer := ?_
      size := ?_
      byte := fun o fit => ?_
      tag := fun o fit => ?_
      word := fun o fit => ?_ }
  · change (acc + 8).toNat + 32 ≤ 2 ^ 64
    have h8 : (8 : UInt64).toNat = 8 := rfl
    rw [at_ 8 (by omega), h8]
    omega
  · change 8 + 32 ≤ 88 + e.acct.data.size
    omega
  · change (acc + 40).toNat + 32 ≤ 2 ^ 64
    have h40 : (40 : UInt64).toNat = 40 := rfl
    rw [at_ 40 (by omega), h40]
    omega
  · change 40 + 32 ≤ 88 + e.acct.data.size
    omega
  · have fit' := fit
    unfold AccountRegion.fits at fit'
    rw [sizeNat] at fit'
    have where_ := dataAt o (by omega)
    exact (readPubkey_eq_of_memEqRange (by omega) (data o 32 fit')).symm.trans (view.field o fit)
  · have old := view.lamports
    change SvmStep.ok (s.readU64 (acc + 72)) s = .ok _ s at old
    change SvmStep.ok (t.readU64 (acc + 72)) t = .ok _ t
    have h72 : (72 : UInt64).toNat = 72 := rfl
    have eq := readU64_eq_of_memEqRange (s1 := s) (s2 := t) (a := acc + 72) (by rw [at_ 72 (by omega), h72]; omega)
      (same 72 8 (by change 72 + 8 ≤ 88 + e.acct.data.size; omega))
    injection old with value
    rw [← eq, value]
  · have old := view.writable
    change SvmStep.ok (s.readU8 (acc + 2) != 0) s = .ok e.writable s at old
    change SvmStep.ok (t.readU8 (acc + 2) != 0) t = .ok e.writable t
    rw [byteAt _ (same 2 1 (by change 2 + 1 ≤ 88 + e.acct.data.size; omega))]
    injection old with value
    rw [value]
  · have old := view.signer
    change SvmStep.ok (s.readU8 (acc + 1) != 0) s = .ok e.signer s at old
    change SvmStep.ok (t.readU8 (acc + 1) != 0) t = .ok e.signer t
    rw [byteAt _ (same 1 1 (by change 1 + 1 ≤ 88 + e.acct.data.size; omega))]
    injection old with value
    rw [value]
  · have old := view.size
    change SvmStep.ok (s.readU64 (acc + 80)) s = .ok _ s at old
    change SvmStep.ok (t.readU64 (acc + 80)) t = .ok _ t
    have h80 : (80 : UInt64).toNat = 80 := rfl
    have eq := readU64_eq_of_memEqRange (s1 := s) (s2 := t) (a := acc + 80) (by rw [at_ 80 (by omega), h80]; omega)
      (same 80 8 (by change 80 + 8 ≤ 88 + e.acct.data.size; omega))
    injection old with value
    rw [← eq, value]
  · have fit' := fit
    unfold AccountRegion.fits at fit'
    rw [sizeNat] at fit'
    have old := view.byte o fit
    change SvmStep.ok (s.readU8 (AccountView.dataPtr acc + o)) s = .ok _ s at old
    change SvmStep.ok (t.readU8 (AccountView.dataPtr acc + o)) t = .ok _ t
    rw [byteAt _ (data o 1 fit')]
    injection old with value
    rw [value]
  · have fit' := fit
    unfold AccountRegion.fits at fit'
    rw [sizeNat] at fit'
    have where_ := dataAt o (by omega)
    have old := view.tag o fit
    change SvmStep.ok (s.readU32 (AccountView.dataPtr acc + o)) s = .ok _ s at old
    change SvmStep.ok (t.readU32 (AccountView.dataPtr acc + o)) t = .ok _ t
    rw [← readU32_eq_of_memEqRange (s1 := s) (s2 := t) (by omega) (data o 4 fit')]
    injection old with value
    rw [value]
  · have fit' := fit
    unfold AccountRegion.fits at fit'
    rw [sizeNat] at fit'
    have where_ := dataAt o (by omega)
    have old := view.word o fit
    change SvmStep.ok (s.readU64 (AccountView.dataPtr acc + o)) s = .ok _ s at old
    change SvmStep.ok (t.readU64 (AccountView.dataPtr acc + o)) t = .ok _ t
    rw [← readU64_eq_of_memEqRange (s1 := s) (s2 := t) (by omega) (data o 8 fit')]
    injection old with value
    rw [value]

/-- The declared roles plus the looked-up account as `none`. -/
@[inline, dsl_unroll] def Cursor.extend (p : Cursor ι) (acc : AccountView) : Cursor (Option ι) :=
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
trailing account has it, and with `dupErr` on reaching a duplicate marker. It checks nothing about the
account except the key: use `findTrailing`. A declared account is never found here (passed again it is a
`dup` entry), so a handler that also accepts a declared account must compare with its declared accounts
first. -/
@[inline, dsl_unroll] def withTrailing (key : Key ι) (missing dupErr : UInt64) (q : Query (Option ι) l α) : Query ι l α :=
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

/-- `withTrailing`, then the standard account check on the account found. `spec` refers to it as `none`.
As with `withTrailing`, a declared account is never found here: compare with the declared accounts first. -/
@[inline, dsl_unroll] def findTrailing (key : Key ι) (missing dupErr : UInt64)
    (spec : VerifiedHandler.AccountSpec (Option ι)) (q : Query (Option ι) l α) : Query ι l α :=
  withTrailing key missing dupErr (spec.check none >>= fun _ => q)

/-! ### By owner and one field -/

/-- Whether the account at `acc` belongs to `owner`, has at least `minSize` bytes, and holds the 32 bytes at `value`
at `off` of its data. A shorter account is not read. -/
@[inline, dsl_unroll] def ownedField (owner value : Ptr) (off minSize : UInt64) (acc : AccountView) : SolanaM Bool :=
  pubkeyEq (AccountView.ownerPtr acc) owner >>= fun mine =>
  if mine then
    AccountView.dataLen acc >>= fun size =>
    if size < minSize then Pure.pure false else pubkeyEq (AccountView.dataPtr acc + off) value
  else Pure.pure false

/-- Walk `rem` entries from `cur` for the first account that passes `ownedField`. -/
@[specialize off minSize missing dupErr] def findOwnedRun (owner value : Ptr)
    (off minSize missing dupErr : UInt64) (cur : AccountView) (rem : UInt64) : SolanaM AccountView :=
  if h : rem = 0 then SolanaM.fail missing
  else
    AccountView.requireNonDup cur dupErr >>= fun _ =>
    ownedField owner value off minSize cur >>= fun hit =>
    if hit then Pure.pure cur
    else AccountView.nextCursor cur >>= fun next =>
      findOwnedRun owner value off minSize missing dupErr next (rem - 1)
termination_by rem.toNat
decreasing_by
  have hpos : 0 < rem.toNat := Nat.pos_of_ne_zero fun z => h (UInt64.toNat_inj.mp z)
  have h1 : (1 : UInt64).toNat = 1 := rfl
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1]
  omega

/-- What `ownedField` decides. -/
def ownedHit (owner value : Pubkey) (off minSize : UInt64) (e : TrailEntry) : Bool :=
  decide (e.acct.owner = owner) && (!decide (UInt64.ofNat e.acct.data.size < minSize) &&
    decide (byteArrayReadPubkey e.acct.data off.toNat = value))

/-- The lookup by owner and field in the list of trailing accounts. -/
def findOwnedEval (owner value : Pubkey) (off minSize missing dupErr : UInt64) :
    List TrailEntry → Except UInt64 TrailEntry
  | [] => .error missing
  | e :: es =>
    if e.dup then .error dupErr else if ownedHit owner value off minSize e then .ok e
    else findOwnedEval owner value off minSize missing dupErr es

theorem ownedField_spec {owner value : Ptr} {o v : Pubkey} {off minSize : UInt64} {s : SvmState}
    (inside : off.toNat + 32 ≤ minSize.toNat) (ho : readPubkey s owner = o) (hv : readPubkey s value = v)
    {acc : AccountView} {e : TrailEntry} (view : ReadsAs s acc e) :
    ownedField owner value off minSize acc s = .ok (ownedHit o v off minSize e) s := by
  have mine : pubkeyEq (AccountView.ownerPtr acc) owner s = .ok (decide (e.acct.owner = o)) s :=
    (pubkeyEq_ok_iff ..).mpr ⟨by rw [view.owner, ho], rfl⟩
  unfold ownedField ownedHit
  simp only [Bind.bind, SolanaM.bind, mine]
  cases decide (e.acct.owner = o) with
  | false => rfl
  | true =>
    simp only [ite_true, Bool.true_and, SolanaM.bind, view.size]
    by_cases short : UInt64.ofNat e.acct.data.size < minSize
    · simp only [short, ite_true, decide_true, Bool.not_true, Bool.false_and]
      rfl
    · have long : minSize.toNat ≤ (UInt64.ofNat e.acct.data.size).toNat :=
        UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp short)
      simp only [short, ite_false, decide_false, Bool.not_false, Bool.true_and]
      exact (pubkeyEq_ok_iff ..).mpr ⟨by rw [view.field off (Nat.le_trans inside long), hv], rfl⟩

theorem findOwnedRun_spec {owner value : Ptr} {o v : Pubkey} {off minSize missing dupErr : UInt64} {s : SvmState}
    (inside : off.toNat + 32 ≤ minSize.toNat) (ho : readPubkey s owner = o) (hv : readPubkey s value = v)
    (es : List TrailEntry) : ∀ (cur : AccountView) (rem : UInt64), rem.toNat = es.length → Walks s cur es →
      match findOwnedEval o v off minSize missing dupErr es with
      | .ok e => ∃ acc, findOwnedRun owner value off minSize missing dupErr cur rem s = .ok acc s ∧ ReadsAs s acc e
      | .error err => findOwnedRun owner value off minSize missing dupErr cur rem s = .err err s := by
  induction es with
  | nil =>
    intro cur rem hr _
    have h0 : rem = 0 := UInt64.toNat_inj.mp hr
    simp only [findOwnedEval]
    rw [findOwnedRun, dite_eq_left h0]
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
    rw [findOwnedRun, dite_eq_right h0]
    cases hd : e.dup with
    | true =>
      simp only [findOwnedEval, hd, ite_true, Bind.bind, SolanaM.bind, marker]
    | false =>
      have view := reads hd
      simp only [findOwnedEval, hd, Bool.false_eq_true, ite_false, Bind.bind, SolanaM.bind, marker,
        ownedField_spec inside ho hv view]
      cases ownedHit o v off minSize e with
      | true => exact ⟨cur, rfl, view⟩
      | false =>
        simp only [Bool.false_eq_true, ite_false, SolanaM.bind, step]
        exact ih next (rem - 1) sub rest

/-- What the account must be that `findPassed` looks for. -/
inductive Wanted (ι : Type) where
  /-- The account at this address. -/
  | key (key : Key ι)
  /-- An account of the program `owner` with at least `minSize` bytes and the 32 bytes `value` at `off` of its data.
  WARNING: the caller orders the accounts. If two accounts match, the caller chooses which one the handler sees. Use
  this only if there can be one such account at most, or if the query then checks what tells them apart.

  A `spec` without an owner does not ask for lamports: use `Query.requireLamports none` in the query. -/
  | field (owner : Key ι) (off : UInt64) (value : Key ι) (minSize : UInt64)
      (inside : off.toNat + 32 ≤ minSize.toNat := by decide)

/-- `withTrailing` with the lookup by owner and field. It checks nothing else: use `findPassed`. -/
@[inline, dsl_unroll] def withOwned (owner : Key ι) (off : UInt64) (value : Key ι) (minSize : UInt64)
    (inside : off.toNat + 32 ≤ minSize.toNat) (missing dupErr : UInt64) (q : Query (Option ι) l α) : Query ι l α :=
  ⟨fun p => findOwnedRun (owner.ptr p) (value.ptr p) off minSize missing dupErr p.rest.start p.rest.count >>= fun acc =>
      q.run (p.extend acc),
    fun x => findOwnedEval (owner.get x) (value.get x) off minSize missing dupErr x.rest >>= fun e => q.eval (x.extend e),
    fun x => (owner.fits x ∧ value.fits x) ∧
      ∀ e, findOwnedEval (owner.get x) (value.get x) off minSize missing dupErr x.rest = .ok e → q.bounded (x.extend e), by
    intro x p s h bound
    have spec := findOwnedRun_spec (missing := missing) (dupErr := dupErr) inside (h.key owner bound.1.1)
      (h.key value bound.1.2) x.rest p.rest.start p.rest.count h.restCount h.restWalk
    cases found : findOwnedEval (owner.get x) (value.get x) off minSize missing dupErr x.rest with
    | error err =>
      rw [found] at spec
      simp only [Bind.bind, SolanaM.bind, spec]
      rfl
    | ok e =>
      rw [found] at spec
      obtain ⟨acc, run, view⟩ := spec
      simp only [Bind.bind, SolanaM.bind, run]
      exact q.valid (h.extend view) (bound.2 e found)⟩

/-- Run `q` with the first passed account that is `wanted` as role `none`, after the standard account check `spec` on
it. Other accounts are skipped. Fails with `missing` if there is none, and with `dupErr` on reaching an account that
was passed before. A lookup may stand in the `q` of another: there the outer account is `some none`.

As with `findTrailing`, which is the case `.key`, a declared account is never found. -/
@[inline, dsl_unroll] def findPassed (wanted : Wanted ι) (missing dupErr : UInt64)
    (spec : VerifiedHandler.AccountSpec (Option ι)) (q : Query (Option ι) l α) : Query ι l α :=
  match wanted with
  | .key key => findTrailing key missing dupErr spec q
  | .field owner off value minSize inside =>
    withOwned owner off value minSize inside missing dupErr (spec.check none >>= fun _ => q)

theorem findPassed_key (key : Key ι) (missing dupErr : UInt64) (spec : VerifiedHandler.AccountSpec (Option ι))
    (q : Query (Option ι) l α) : findPassed (.key key) missing dupErr spec q = findTrailing key missing dupErr spec q :=
  rfl

/-- `n` declared accounts, then any number of trailing accounts for `withTrailing`. Unroll with
`unroll_entry_flat`. -/
@[inline, dsl_unroll] def withPrefixTrailing {β : Type} (n : Nat) (input : Ptr) (dupErr : UInt64)
    (kont : Cursor (Fin n) → SolanaM β) : SolanaM β := do
  let num ← Input.numAccounts input
  SolanaM.require (num >= UInt64.ofNat n) Err.notEnoughAccountKeys
  DslGenericEntry.parseSlotsFlat n (Input.firstAccount input) dupErr fun slots cur => do
    let after ← Input.skipAccounts cur (num - UInt64.ofNat n)
    let ixLen ← rawLoadU64 after
    let ixPtr := after + 8
    kont ⟨slots, { ptr := ixPtr, len := ixLen }, ixPtr + ixLen, ⟨cur, num - UInt64.ofNat n⟩⟩

end LeanSVM.Verify.Query
