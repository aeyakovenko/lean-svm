import LeanSVM.Math
import LeanSVM.RecordAction
import LeanSVM.Verify.AccountRegion

/-! A read-only computation with a pure interpretation and an inlined implementation.
For bounded reads they return identical values or identical program errors. -/
namespace LeanSVM.Verify
namespace Query

/-- One trailing account as it was before the call. `dup` marks an account the transaction passed before. -/
structure TrailEntry where
  key : Pubkey
  acct : ChainAcct
  writable : Bool
  signer : Bool
  dup : Bool

/-- The accounts after the declared ones: the first entry and how many there are. The entries are walked
before the first call only, because a callee can change an account's length. -/
structure Trailing where
  start : AccountView
  count : UInt64

/-- Transaction accounts indexed by role, the instruction and the executing program. -/
structure Inputs (ι : Type) where
  key : ι → Pubkey
  acct : ι → ChainAcct
  writable : ι → Bool
  signer : ι → Bool
  ix : ByteArray
  pid : Pubkey
  /-- The trailing accounts, in the order passed. -/
  rest : List TrailEntry := []

structure Cursor (ι : Type) where
  slot : ι → AccountView
  ix : ByteSlice
  pid : Ptr
  rest : Trailing := ⟨0, 0⟩

/-- The cursor over a fixed set of accounts. Construct cursors with this name, so that a later field of
`Cursor` does not change call sites. -/
abbrev Cursor.fixed {ι : Type} (slot : ι → AccountView) (ix : ByteSlice) (pid : Ptr) : Cursor ι :=
  ⟨slot, ix, pid, ⟨0, 0⟩⟩

/-- Reads are limited by the serialized data length. Reserved growth capacity is not readable. -/
def Fits {ι : Type} (x : Inputs ι) (i : ι) (off : UInt64) (width : Nat) : Prop :=
  AccountRegion.fits (UInt64.ofNat (x.acct i).data.size).toNat off.toNat width

def region {ι : Type} (x : Inputs ι) (i : ι) (delta : Int) : AccountRegion :=
  AccountRegion.initial (x.acct i) x.pid (x.writable i) delta

theorem Fits.load {ι : Type} {x : Inputs ι} {i : ι} {off : UInt64} {n : Nat} (ok : Fits x i off n)
    (delta : Int) : (region x i delta).load off.toNat n = true := by
  apply (AccountRegion.load_iff ..).mpr
  unfold Fits AccountRegion.fits at ok
  rw [UInt64.toNat_ofNat'] at ok
  exact Nat.le_trans ok (Nat.mod_le _ _)

theorem store {ι : Type} {x : Inputs ι} {i : ι} {off n : Nat} (wr : x.writable i = true)
    (own : (x.acct i).owner = x.pid) (ok : off + n ≤ (x.acct i).data.size) (delta : Int) :
    (region x i delta).store off n = some (region x i delta) :=
  AccountRegion.store_in_bounds (by simp [region, AccountRegion.initial, wr, own]) ok

inductive Key (ι : Type) where
  | program
  | account (i : ι)
  | owner (i : ι)
  | field (i : ι) (off : UInt64)

variable {ι : Type}
@[inline] def Key.ptr (p : Cursor ι) : Key ι → Ptr
  | .program => p.pid
  | .account i => AccountView.keyPtr (p.slot i)
  | .owner i => AccountView.ownerPtr (p.slot i)
  | .field i off => AccountView.dataPtr (p.slot i) + off

def Key.get (x : Inputs ι) : Key ι → Pubkey
  | .program => x.pid
  | .account i => x.key i
  | .owner i => (x.acct i).owner
  | .field i off => byteArrayReadPubkey (x.acct i).data off.toNat

def Key.fits (x : Inputs ι) : Key ι → Prop
  | .field i o => Fits x i o 32
  | _ => True

open AccountView (dataPtr)

/-- What the reads of a full account record at `acc` return. -/
structure ReadsAs (s : SvmState) (acc : AccountView) (e : TrailEntry) : Prop where
  key : readPubkey s (AccountView.keyPtr acc) = e.key
  owner : readPubkey s (AccountView.ownerPtr acc) = e.acct.owner
  field : ∀ o : UInt64, AccountRegion.fits (UInt64.ofNat e.acct.data.size).toNat o.toNat 32 →
    readPubkey s (dataPtr acc + o) = byteArrayReadPubkey e.acct.data o.toNat
  lamports : AccountView.lamports acc s = .ok e.acct.lamports s
  writable : AccountView.isWritable acc s = .ok e.writable s
  signer : AccountView.isSigner acc s = .ok e.signer s
  size : AccountView.dataLen acc s = .ok (UInt64.ofNat e.acct.data.size) s
  byte : ∀ o : UInt64, AccountRegion.fits (UInt64.ofNat e.acct.data.size).toNat o.toNat 1 →
    loadU8 (dataPtr acc) o s = .ok (byteArrayRead e.acct.data o.toNat) s
  tag : ∀ o : UInt64, AccountRegion.fits (UInt64.ofNat e.acct.data.size).toNat o.toNat 4 →
    loadU32 (dataPtr acc) o s = .ok (byteArrayReadU32 e.acct.data o.toNat) s
  word : ∀ o : UInt64, AccountRegion.fits (UInt64.ofNat e.acct.data.size).toNat o.toNat 8 →
    loadU64 (dataPtr acc) o s = .ok (byteArrayReadU64 e.acct.data o.toNat) s

/-- The entries from `cur` on are `es`. -/
def Walks (s : SvmState) : AccountView → List TrailEntry → Prop
  | _, [] => True
  | cur, e :: es =>
    (∀ err, AccountView.requireNonDup cur err s = if e.dup then .err err s else .ok () s) ∧
    (e.dup = false → ReadsAs s cur e) ∧
    ∃ next : Ptr, AccountView.nextCursor cur s = .ok next s ∧ Walks s next es

structure Decodes (len : Nat) (x : Inputs ι) (p : Cursor ι) (s : SvmState) : Prop where
  key : ∀ k, Key.fits x k → readPubkey s (Key.ptr p k) = Key.get x k
  writable : ∀ i, AccountView.isWritable (p.slot i) s = .ok (x.writable i) s
  signer : ∀ i, AccountView.isSigner (p.slot i) s = .ok (x.signer i) s
  size : ∀ i, AccountView.dataLen (p.slot i) s = .ok (UInt64.ofNat (x.acct i).data.size) s
  byte : ∀ i o, Fits x i o 1 → loadU8 (dataPtr (p.slot i)) o s = .ok (byteArrayRead (x.acct i).data o.toNat) s
  tag : ∀ i o, Fits x i o 4 → loadU32 (dataPtr (p.slot i)) o s = .ok (byteArrayReadU32 (x.acct i).data o.toNat) s
  word : ∀ i o, Fits x i o 8 → loadU64 (dataPtr (p.slot i)) o s = .ok (byteArrayReadU64 (x.acct i).data o.toNat) s
  arg : ∀ o : UInt64, o.toNat + 8 ≤ len → loadU64 p.ix.ptr o s = .ok (byteArrayReadU64 x.ix o.toNat) s
  ixLen : p.ix.len = UInt64.ofNat x.ix.size
  argByteAt : ∀ o : UInt64, o.toNat + 1 ≤ x.ix.size → loadU8 p.ix.ptr o s = .ok (byteArrayRead x.ix o.toNat) s
  argAt : ∀ o : UInt64, o.toNat + 8 ≤ x.ix.size → loadU64 p.ix.ptr o s = .ok (byteArrayReadU64 x.ix o.toNat) s
  lamports : ∀ i, AccountView.lamports (p.slot i) s = .ok (x.acct i).lamports s
  restCount : p.rest.count.toNat = x.rest.length
  restWalk : Walks s p.rest.start x.rest

def result (s : SvmState) {α : Type} : Except UInt64 α → SvmStep α
  | .ok a => .ok a s
  | .error err => .err err s

/-- Reading changes nothing: the run answers or fails, leaves the state as it was, and does not look at the handler of
calls. -/
def Reads {α : Type} (act : SolanaM α) : Prop :=
  ∀ s : SvmState, ∃ r : Except UInt64 α, ∀ g, act { s with cpiHandler := g } = result { s with cpiHandler := g } r

namespace Reads

variable {α β : Type}

theorem pure (x : α) : Reads (Pure.pure x : SolanaM α) := fun _ => ⟨.ok x, fun _ => rfl⟩

/-- What a step answers, without its state. -/
def outcome : SvmStep α → Except UInt64 α
  | .ok a _ => .ok a
  | .err e _ => .error e

/-- A step that computes, `rfl` for a load or a check: under any handler it answers as it does under its own. -/
theorem of_run {act : SolanaM α}
    (run : ∀ s g, act { s with cpiHandler := g } = result { s with cpiHandler := g } (outcome (act s))) : Reads act :=
  fun s => ⟨outcome (act s), run s⟩

theorem fail (e : UInt64) : Reads (SolanaM.fail e : SolanaM α) := fun _ => ⟨.error e, fun _ => rfl⟩

theorem require (b : Bool) (e : UInt64) : Reads (SolanaM.require b e) := fun _ =>
  ⟨if b then .ok () else .error e, fun _ => by cases b <;> rfl⟩

theorem bind {act : SolanaM α} {next : α → SolanaM β} (first : Reads act) (rest : ∀ a, Reads (next a)) :
    Reads (act >>= next) := fun s => by
  obtain ⟨r, run⟩ := first s
  cases r with
  | error e =>
    exact ⟨.error e, fun g => by
      change SolanaM.bind act next _ = _
      unfold SolanaM.bind
      rw [run g]
      rfl⟩
  | ok a =>
    obtain ⟨r, then_⟩ := rest a s
    exact ⟨r, fun g => by
      change SolanaM.bind act next _ = _
      unfold SolanaM.bind
      rw [run g]
      exact then_ g⟩

theorem ite {c : Prop} [Decidable c] {yes no : SolanaM α} (y : Reads yes) (n : Reads no) :
    Reads (if c then yes else no) := by split <;> assumption

end Reads

/-- The goal `Reads (run p)` of a query built from loads and checks, and `Reads act` of such a step. -/
macro "query_reads" : tactic =>
  `(tactic| (
    intros
    repeat' first
      | exact LeanSVM.Verify.Query.Reads.require _ _
      | exact LeanSVM.Verify.Query.Reads.of_run fun _ _ => rfl
      | refine LeanSVM.Verify.Query.Reads.bind ?_ fun _ => ?_
      | refine LeanSVM.Verify.Query.Reads.ite ?_ ?_
      | split))

end Query

/-- A query reads accounts by role and requires at least `len` instruction bytes.
Its `eval` projection is pure. The compiler needs only the `run` projection. -/
structure Query (ι : Type) (len : Nat) (α : Type) where
  run : Query.Cursor ι → SolanaM α
  eval : Query.Inputs ι → Except UInt64 α
  /-- Every field reached before the first rejection fits the account. -/
  bounded : Query.Inputs ι → Prop
  valid : ∀ {x p s}, Query.Decodes len x p s → bounded x → run p s = Query.result s (eval x)
  /-- Reading changes nothing. -/
  onlyReads : ∀ p, Query.Reads (run p) := by query_reads

namespace Query
variable {ι : Type} {l : Nat} {α β : Type}

/-- Retain a shared compiled helper when it implements the same computation. -/
@[inline] def specialize (q : Query ι l α) (impl : Cursor ι → SolanaM α) (eq : q.run = impl) : Query ι l α :=
  ⟨impl, q.eval, q.bounded, fun h => eq ▸ q.valid h, eq ▸ q.onlyReads⟩

@[inline] def pure (x : α) : Query ι l α := ⟨fun _ => Pure.pure x, fun _ => .ok x, fun _ => True, fun _ _ => rfl,
    by query_reads⟩

@[inline] def bind (q : Query ι l α) (f : α → Query ι l β) : Query ι l β :=
  ⟨fun p => q.run p >>= fun a => (f a).run p, fun x => q.eval x >>= fun a => (f a).eval x,
    fun x => q.bounded x ∧ ∀ a, q.eval x = .ok a → (f a).bounded x, by
    intro x p s h bound
    simp only [Bind.bind, SolanaM.bind, q.valid h bound.1]
    cases res : q.eval x with
    | error => rfl
    | ok a => exact (f a).valid h (bound.2 a res), fun p => (q.onlyReads p).bind fun a => (f a).onlyReads p⟩

instance : Monad (Query ι l) where
  pure := pure
  bind := bind

/-- `yes` if `b`, else `no`. A step that both sides would start with belongs before the branch: Lean shares it
as a closure, which `--certify` refuses. -/
@[inline] def branch (b : Bool) (yes no : Query ι l α) : Query ι l α :=
  ⟨fun p => if b then yes.run p else no.run p, fun x => if b then yes.eval x else no.eval x,
    (fun x => if b then yes.bounded x else no.bounded x), fun h => by
      cases b
      · exact no.valid h
      exact yes.valid h, fun p => (yes.onlyReads p).ite (no.onlyReads p)⟩

/-- The reads of a `branch`: those of the side taken. -/
theorem branch_bounded {b : Bool} {yes no : Query ι l α} {x : Inputs ι} (taken : b = true → yes.bounded x)
    (other : b = false → no.bounded x) : (branch b yes no).bounded x := by
  cases b
  · exact other rfl
  · exact taken rfl

@[inline] def check (b : Bool) (err : UInt64) : Query ι l Unit :=
  ⟨fun _ => SolanaM.require b err, fun _ => if b then .ok () else .error err, fun _ => True, fun _ _ => by
    cases b
    all_goals rfl, by query_reads⟩

/-- An input-independent calculation can also run after a clock read. -/
structure Scalar (α : Type) where
  run : SolanaM α
  eval : Except UInt64 α
  valid : ∀ s, run s = result s eval

@[inline] def Scalar.pure (x : α) : Scalar α :=
  ⟨Pure.pure x, .ok x, fun _ => rfl⟩

@[inline] def Scalar.bind (v : Scalar α) (f : α → Scalar β) : Scalar β :=
  ⟨v.run >>= fun a => (f a).run, v.eval >>= fun a => (f a).eval, fun s => by
    simp only [Bind.bind, SolanaM.bind, v.valid s]
    cases v.eval with
    | error => rfl
    | ok a => exact (f a).valid s⟩

instance : Monad Scalar where
  pure := Scalar.pure
  bind := Scalar.bind

/-- Retain a shared compiled helper when it implements the same scalar computation. -/
@[inline] def Scalar.specialize (v : Scalar α) (impl : SolanaM α) (eq : v.run = impl) : Scalar α :=
  ⟨impl, v.eval, fun s => eq ▸ v.valid s⟩

/-- Checked scalar guard failing with custom error code `err` when `b = false`. -/
@[inline] def Scalar.require (b : Bool) (err : UInt64) : Scalar Unit :=
  ⟨SolanaM.require b err, if b then .ok () else .error err, fun _ => by
    cases b
    all_goals rfl⟩

/-- Branching scalar computation selecting `yes` or `no` from a boolean condition. -/
@[inline] def Scalar.ite (b : Bool) (yes no : Scalar α) : Scalar α :=
  ⟨if b then yes.run else no.run, if b then yes.eval else no.eval, fun s => by
    cases b
    · exact no.valid s
    exact yes.valid s⟩

/-- Conditional scalar guard/block executed only when `b = true`. -/
@[inline] def Scalar.when (b : Bool) (body : Scalar Unit) : Scalar Unit :=
  Scalar.ite b body (Scalar.pure ())

@[inline] def Scalar.query (v : Scalar α) : Query ι l α :=
  ⟨fun _ => v.run, fun _ => v.eval, fun _ => True, fun _ _ => v.valid _,
    fun _ _ => ⟨v.eval, fun _ => v.valid _⟩⟩

@[inline] def Scalar.add (a b : UInt64) : Scalar UInt64 :=
  ⟨checkedAdd64 a b,
    if a.toNat + b.toNat < 2 ^ 64 then .ok (a + b) else .error Err.arithmeticOverflow, by
    intro _
    simp only [checkedAdd64, SolanaM.require, decide_eq_true_eq, u64_add_ge_self_iff]
    split
    all_goals rfl⟩

/-- Saturating `UInt64` addition clamping overflow at `0xFFFFFFFFFFFFFFFF` (`2^64 - 1`). -/
@[inline] def Scalar.satAdd (a b : UInt64) : Scalar UInt64 :=
  ⟨Pure.pure (let sum := a + b
    if sum >= a then sum else 0xFFFFFFFFFFFFFFFF),
    .ok (if a.toNat + b.toNat < 2 ^ 64 then a + b else 0xFFFFFFFFFFFFFFFF), fun _ => by
      dsimp only [result, Pure.pure, SolanaM.pure]
      simp only [ge_iff_le, u64_add_ge_self_iff]⟩

@[inline] def Scalar.sub (a b : UInt64) : Scalar UInt64 :=
  ⟨checkedSub64 a b,
    if b ≤ a then .ok (a - b) else .error Err.arithmeticOverflow, by
    intro _
    simp only [checkedSub64, SolanaM.require, ge_iff_le, decide_eq_true_eq]
    split
    all_goals rfl⟩

@[inline] def Scalar.min (a b : UInt64) : Scalar UInt64 :=
  ⟨Pure.pure (if a ≤ b then a else b), .ok (if a ≤ b then a else b), fun _ => rfl⟩

@[inline] def Scalar.mulDiv (a b d : UInt64) : Scalar UInt64 :=
  ⟨Math.mulDiv64 a b d,
    if d ≠ 0 ∧ a.toNat * b.toNat / d.toNat < 2 ^ 64 then .ok (UInt64.ofNat (a.toNat * b.toNat / d.toNat))
    else .error Err.arithmeticOverflow, fun _ => by
      rw [Math.mulDiv64_eval]
      split
      all_goals rfl⟩

theorem Scalar.run_pure (x : α) : (Pure.pure x : Scalar α).run = Pure.pure x := rfl

theorem Scalar.run_bind (v : Scalar α) (f : α → Scalar β) :
    (v >>= f).run = (v.run >>= fun a => (f a).run) := rfl

theorem Scalar.eval_pure (x : α) : (Pure.pure x : Scalar α).eval = .ok x := rfl

theorem Scalar.eval_bind (v : Scalar α) (f : α → Scalar β) :
    (v >>= f).eval = (v.eval >>= fun a => (f a).eval) := rfl

theorem Scalar.eval_ok_pure {x y : α} : (Pure.pure x : Scalar α).eval = .ok y ↔ x = y := by
  simp [Scalar.eval_pure]

theorem Scalar.eval_ok_bind {v : Scalar α} {f : α → Scalar β} {y : β} :
    (v >>= f).eval = .ok y ↔ ∃ a, v.eval = .ok a ∧ (f a).eval = .ok y := by
  change (v.eval >>= fun a => (f a).eval) = .ok y ↔ _
  cases v.eval
  all_goals simp [Bind.bind, Except.bind]

theorem Scalar.eval_require (b : Bool) (err : UInt64) :
    (Scalar.require b err).eval = if b then .ok () else .error err := rfl

theorem Scalar.eval_ok_require {b : Bool} {err : UInt64} {u : Unit} :
    (Scalar.require b err).eval = .ok u ↔ b = true := by
  cases b
  all_goals simp [Scalar.require]

theorem Scalar.eval_err_require {b : Bool} {err e : UInt64} :
    (Scalar.require b err).eval = .error e ↔ b = false ∧ e = err := by
  cases b
  · simp [Scalar.require, eq_comm]
  · simp [Scalar.require]

theorem Scalar.eval_ite (b : Bool) (yes no : Scalar α) :
    (Scalar.ite b yes no).eval = if b then yes.eval else no.eval := rfl

theorem Scalar.eval_ok_ite {b : Bool} {yes no : Scalar α} {r : α} :
    (Scalar.ite b yes no).eval = .ok r ↔
      (b = true ∧ yes.eval = .ok r) ∨ (b = false ∧ no.eval = .ok r) := by
  cases b
  all_goals simp [Scalar.ite]

theorem Scalar.eval_err_ite {b : Bool} {yes no : Scalar α} {e : UInt64} :
    (Scalar.ite b yes no).eval = .error e ↔
      (b = true ∧ yes.eval = .error e) ∨ (b = false ∧ no.eval = .error e) := by
  cases b
  all_goals simp [Scalar.ite]

theorem Scalar.eval_when (b : Bool) (body : Scalar Unit) :
    (Scalar.when b body).eval = if b then body.eval else .ok () := rfl

theorem Scalar.eval_ok_when {b : Bool} {body : Scalar Unit} {u : Unit} :
    (Scalar.when b body).eval = .ok u ↔ (b = true → body.eval = .ok ()) := by
  cases b
  all_goals simp [Scalar.when, Scalar.ite, Scalar.pure]

theorem Scalar.eval_satAdd (a b : UInt64) :
    (Scalar.satAdd a b).eval =
      .ok (if a.toNat + b.toNat < 2 ^ 64 then a + b else 0xFFFFFFFFFFFFFFFF) := rfl

theorem Scalar.eval_satAdd_toNat (a b : UInt64) {r : UInt64}
    (h : (Scalar.satAdd a b).eval = .ok r) :
    r.toNat = Min.min (a.toNat + b.toNat) (2 ^ 64 - 1) := by
  rw [Scalar.eval_satAdd, Except.ok.injEq] at h
  subst h
  have hMax : (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 := by decide
  split
  · rename_i hLt
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt hLt]
    omega
  · rename_i hGe
    rw [hMax]
    omega

theorem Scalar.run_ok_iff (v : Scalar α) (s : SvmState) (r : α) :
    v.run s = .ok r s ↔ v.eval = .ok r := by
  rw [v.valid s]
  cases v.eval with
  | ok a => simp [result]
  | error e => simp [result]

theorem Scalar.run_err_iff (v : Scalar α) (s : SvmState) (e : UInt64) :
    v.run s = .err e s ↔ v.eval = .error e := by
  rw [v.valid s]
  cases v.eval with
  | ok a => simp [result]
  | error e' => simp [result]

@[inline] def add (a b : UInt64) : Query ι l UInt64 := (Scalar.add a b).query

@[inline] def satAdd (a b : UInt64) : Query ι l UInt64 := (Scalar.satAdd a b).query

@[inline] def sub (a b : UInt64) : Query ι l UInt64 := (Scalar.sub a b).query

@[inline] def min (a b : UInt64) : Query ι l UInt64 := (Scalar.min a b).query

@[inline] def mulDiv (a b d : UInt64) : Query ι l UInt64 := (Scalar.mulDiv a b d).query

@[inline] def same (a b : Key ι) : Query ι l Bool :=
  ⟨fun p => pubkeyEq (a.ptr p) (b.ptr p), fun x => .ok (decide (a.get x = b.get x)),
    fun x => a.fits x ∧ b.fits x, by
    intro x p s h fit
    exact (pubkeyEq_ok_iff ..).mpr ⟨by rw [h.key a fit.1, h.key b fit.2], rfl⟩, by query_reads⟩

@[inline] def writable (i : ι) : Query ι l Bool :=
  ⟨fun p => AccountView.isWritable (p.slot i), fun x => .ok (x.writable i), fun _ => True, fun h _ => h.writable i,
    by query_reads⟩

@[inline] def signer (i : ι) : Query ι l Bool :=
  ⟨fun p => AccountView.isSigner (p.slot i), fun x => .ok (x.signer i), fun _ => True, fun h _ => h.signer i,
    by query_reads⟩

@[inline] def size (i : ι) : Query ι l UInt64 :=
  ⟨fun p => AccountView.dataLen (p.slot i), fun x => .ok (UInt64.ofNat (x.acct i).data.size),
    fun _ => True, fun h _ => h.size i, by query_reads⟩

/-- The account's balance in the header. -/
@[inline] def lamports (i : ι) : Query ι l UInt64 :=
  ⟨fun p => AccountView.lamports (p.slot i), fun x => .ok (x.acct i).lamports, fun _ => True, fun h _ => h.lamports i,
    by query_reads⟩

/-- Reject an account without lamports, because the runtime removes it at the end of the transaction.

    The check is for more than 0 lamports, not for the rent minimum. It says what is true when it is evaluated.
    It does not promise that the account survives: the handler, a call or a later instruction can still take
    the lamports out.

    If you check an account once and store its address, ask whether it can lose its lamports, vanish, and
    reappear at the same address; if so, check its lamports when you store it, or re-check its content on
    every use. -/
@[inline] def requireLamports (i : ι) (err : UInt64 := Err.accountNotRentExempt) : Query ι l Unit :=
  lamports i >>= fun v => check (v != 0) err

open AccountView (dataPtr)
@[inline] def byte (i : ι) (o : UInt64) : Query ι l UInt8 :=
  ⟨fun p => loadU8 (dataPtr (p.slot i)) o, fun x => .ok (byteArrayRead (x.acct i).data o.toNat),
    fun x => Fits x i o 1, fun h => h.byte i o, by query_reads⟩

@[inline] def tag (i : ι) (o : UInt64) : Query ι l UInt32 :=
  ⟨fun p => loadU32 (dataPtr (p.slot i)) o, fun x => .ok (byteArrayReadU32 (x.acct i).data o.toNat),
    fun x => Fits x i o 4, fun h => h.tag i o, by query_reads⟩

/-- A little-endian `UInt16` field, read as its two bytes. -/
@[inline] def u16 (i : ι) (o : UInt64) : Query ι l UInt16 :=
  byte i o >>= fun lo => byte i (o + 1) >>= fun hi => Query.pure (lo.toUInt16 ||| (hi.toUInt16 <<< 8))

@[inline] def word (i : ι) (o : UInt64) : Query ι l UInt64 :=
  ⟨fun p => loadU64 (dataPtr (p.slot i)) o, fun x => .ok (byteArrayReadU64 (x.acct i).data o.toNat),
    fun x => Fits x i o 8, fun h => h.word i o, by query_reads⟩

@[inline] def arg (o : UInt64) (fit : o.toNat + 8 ≤ l := by decide) : Query ι l UInt64 :=
  ⟨fun p => loadU64 p.ix.ptr o, fun x => .ok (byteArrayReadU64 x.ix o.toNat), fun _ => True, fun h _ => h.arg o fit,
    by query_reads⟩

@[inline] def ixLen : Query ι l UInt64 :=
  ⟨fun p => Pure.pure p.ix.len, fun x => .ok (UInt64.ofNat x.ix.size), fun _ => True,
    fun h _ => congrArg (fun v => SvmStep.ok v _) h.ixLen, by query_reads⟩

@[inline] def argByteAt (o : UInt64) : Query ι l UInt8 :=
  ⟨fun p => loadU8 p.ix.ptr o, fun x => .ok (byteArrayRead x.ix o.toNat),
    fun x => o.toNat + 1 ≤ x.ix.size, fun h fit => h.argByteAt o fit, by query_reads⟩

@[inline] def argAt (o : UInt64) : Query ι l UInt64 :=
  ⟨fun p => loadU64 p.ix.ptr o, fun x => .ok (byteArrayReadU64 x.ix o.toNat),
    fun x => o.toNat + 8 ≤ x.ix.size, fun h fit => h.argAt o fit, by query_reads⟩


theorem requireLamports_bounded (i : ι) (err : UInt64) (x : Inputs ι) :
    (requireLamports (l := l) i err).bounded x := ⟨trivial, fun _ _ => trivial⟩

theorem requireLamports_eval_ok_iff (i : ι) (err : UInt64) (x : Inputs ι) :
    (requireLamports (l := l) i err).eval x = .ok () ↔ (x.acct i).lamports ≠ 0 := by
  change (if ((x.acct i).lamports != 0) = true then Except.ok () else Except.error err) = Except.ok () ↔ _
  by_cases h : (x.acct i).lamports = 0
  · simp [h]
  · simp [h]

/-- Any read extending past the serialized account length fails the `Fits` check. -/
theorem Fits.past_end {x : Inputs ι} {i : ι} {off : UInt64} {width : Nat}
    (past : (x.acct i).data.size < off.toNat + width) : ¬ Fits x i off width := by
  intro fit
  unfold Fits AccountRegion.fits at fit
  rw [UInt64.toNat_ofNat'] at fit
  exact Nat.not_le.mpr past (Nat.le_trans fit (Nat.mod_le _ _))

/-- When the account size fits in 64 bits, `Fits` is exact `off + width ≤ data.size`
    (strictly `data_len`, never `data_len + MAX_PERMITTED_DATA_INCREASE`). -/
theorem Fits.iff_le_size {x : Inputs ι} {i : ι} {off : UInt64} {width : Nat}
    (hSmall : (x.acct i).data.size < 2 ^ 64) :
    Fits x i off width ↔ off.toNat + width ≤ (x.acct i).data.size := by
  unfold Fits AccountRegion.fits
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hSmall]

/-- Any non-empty read starting at or past `data_len` (including inside the 10 KiB growth
    reserve `[data_len, data_len + 10240)`) fails `Fits`. -/
theorem Fits.not_in_growth_reserve {x : Inputs ι} {i : ι} {off : UInt64} {width : Nat}
    (hGe : (x.acct i).data.size ≤ off.toNat) (hw : 0 < width) : ¬ Fits x i off width :=
  Fits.past_end (Nat.lt_of_le_of_lt hGe (Nat.lt_add_of_pos_right hw))

/-- Under SIMD-0460 direct mapping, any load extending past `data_len` faults on the initial
    `AccountRegion` even if it falls within `[data_len, data_len + 10240)`. -/
theorem Fits.load_false_of_past_end {x : Inputs ι} {i : ι} {off : UInt64} {width : Nat}
    (delta : Int) (past : (x.acct i).data.size < off.toNat + width) :
    (region x i delta).load off.toNat width = false :=
  AccountRegion.initial_load_oob (x.acct i) x.pid (x.writable i) delta past

theorem byte_past_end {x : Inputs ι} {i : ι} {off : UInt64}
    (past : (x.acct i).data.size < off.toNat + 1) : ¬ (byte (l := l) i off).bounded x :=
  Fits.past_end past

/-- `u16` gives the two bytes at `o`, the low one first. -/
theorem u16_eval (i : ι) (o : UInt64) (x : Inputs ι) (small : o.toNat + 1 < 2 ^ 64) :
    (u16 (l := l) i o).eval x = .ok ((byteArrayRead (x.acct i).data o.toNat).toUInt16 |||
      ((byteArrayRead (x.acct i).data (o.toNat + 1)).toUInt16 <<< 8)) := by
  have next : (o + 1).toNat = o.toNat + 1 := by
    rw [UInt64.toNat_add]
    exact Nat.mod_eq_of_lt small
  change Except.ok ((byteArrayRead (x.acct i).data o.toNat).toUInt16 |||
    ((byteArrayRead (x.acct i).data (o + 1).toNat).toUInt16 <<< 8)) = _
  rw [next]

theorem u16_bounded (i : ι) (o : UInt64) (x : Inputs ι) (small : o.toNat + 1 < 2 ^ 64) (fit : Fits x i o 2) :
    (u16 (l := l) i o).bounded x := by
  have next : (o + 1).toNat = o.toNat + 1 := by
    rw [UInt64.toNat_add]
    exact Nat.mod_eq_of_lt small
  have low : Fits x i o 1 := Nat.le_trans (Nat.le_succ _) fit
  have high : Fits x i (o + 1) 1 := by
    unfold Fits AccountRegion.fits at fit ⊢
    rw [next]
    exact fit
  exact ⟨low, fun _ _ => ⟨high, fun _ _ => trivial⟩⟩

theorem tag_past_end {x : Inputs ι} {i : ι} {off : UInt64}
    (past : (x.acct i).data.size < off.toNat + 4) : ¬ (tag (l := l) i off).bounded x :=
  Fits.past_end past

theorem word_past_end {x : Inputs ι} {i : ι} {off : UInt64}
    (past : (x.acct i).data.size < off.toNat + 8) : ¬ (word (l := l) i off).bounded x :=
  Fits.past_end past

theorem field_past_end {x : Inputs ι} {i : ι} {off : UInt64} (other : Key ι)
    (past : (x.acct i).data.size < off.toNat + 32) : ¬ (same (l := l) (.field i off) other).bounded x :=
  fun h => Fits.past_end past h.1

theorem field_past_end_right {x : Inputs ι} {i : ι} {off : UInt64} (other : Key ι)
    (past : (x.acct i).data.size < off.toNat + 32) : ¬ (same (l := l) other (.field i off)).bounded x :=
  fun h => Fits.past_end past h.2

/-- Offset zero still faults when the account is absent. No part of the growth reserve is readable. -/
theorem empty_word (x : Inputs ι) (i : ι) (empty : (x.acct i).data.size = 0) :
    ¬ (word (l := l) i 0).bounded x :=
  word_past_end (by simp [empty])

end Query
end LeanSVM.Verify
