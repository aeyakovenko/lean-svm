import LeanSVM.Math
import LeanSVM.RecordAction
import LeanSVM.Verify.AccountRegion

/-! A read-only computation with a pure interpretation and an inlined implementation.
For bounded reads they return identical values or identical program errors. -/
namespace LeanSVM.Verify
namespace Query

/-- Transaction accounts indexed by role, the instruction and the executing program. -/
structure Inputs (ι : Type) where
  key : ι → Pubkey
  acct : ι → ChainAcct
  writable : ι → Bool
  signer : ι → Bool
  ix : ByteArray
  pid : Pubkey

structure Cursor (ι : Type) where
  slot : ι → AccountView
  ix : ByteSlice
  pid : Ptr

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
  argAt : ∀ o : UInt64, o.toNat + 8 ≤ x.ix.size → loadU64 p.ix.ptr o s = .ok (byteArrayReadU64 x.ix o.toNat) s

def result (s : SvmState) {α : Type} : Except UInt64 α → SvmStep α
  | .ok a => .ok a s
  | .error err => .err err s

end Query

/-- A query reads accounts by role and requires at least `len` instruction bytes.
Its `eval` projection is pure. The compiler needs only the `run` projection. -/
structure Query (ι : Type) (len : Nat) (α : Type) where
  run : Query.Cursor ι → SolanaM α
  eval : Query.Inputs ι → Except UInt64 α
  /-- Every field reached before the first rejection fits the account. -/
  bounded : Query.Inputs ι → Prop
  valid : ∀ {x p s}, Query.Decodes len x p s → bounded x → run p s = Query.result s (eval x)

namespace Query
variable {ι : Type} {l : Nat} {α β : Type}

/-- Retain a shared compiled helper when it implements the same computation. -/
@[inline] def specialize (q : Query ι l α) (impl : Cursor ι → SolanaM α) (eq : q.run = impl) : Query ι l α :=
  ⟨impl, q.eval, q.bounded, fun h => eq ▸ q.valid h⟩

@[inline] def pure (x : α) : Query ι l α := ⟨fun _ => Pure.pure x, fun _ => .ok x, fun _ => True, fun _ _ => rfl⟩

@[inline] def bind (q : Query ι l α) (f : α → Query ι l β) : Query ι l β :=
  ⟨fun p => q.run p >>= fun a => (f a).run p, fun x => q.eval x >>= fun a => (f a).eval x,
    fun x => q.bounded x ∧ ∀ a, q.eval x = .ok a → (f a).bounded x, by
    intro x p s h bound
    simp only [Bind.bind, SolanaM.bind, q.valid h bound.1]
    cases res : q.eval x with
    | error => rfl
    | ok a => exact (f a).valid h (bound.2 a res)⟩

instance : Monad (Query ι l) where
  pure := pure
  bind := bind

@[inline] def branch (b : Bool) (yes no : Query ι l α) : Query ι l α :=
  ⟨fun p => if b then yes.run p else no.run p, fun x => if b then yes.eval x else no.eval x,
    (fun x => if b then yes.bounded x else no.bounded x), fun h => by
      cases b
      · exact no.valid h
      exact yes.valid h⟩

@[inline] def check (b : Bool) (err : UInt64) : Query ι l Unit :=
  ⟨fun _ => SolanaM.require b err, fun _ => if b then .ok () else .error err, fun _ => True, fun _ _ => by
    cases b
    all_goals rfl⟩

/-- An input-independent calculation can also run after a clock read. -/
structure Scalar (α : Type) where
  run : SolanaM α
  eval : Except UInt64 α
  valid : ∀ s, run s = result s eval

@[inline] def Scalar.query (v : Scalar α) : Query ι l α :=
  ⟨fun _ => v.run, fun _ => v.eval, fun _ => True, fun _ _ => v.valid _⟩

@[inline] def Scalar.add (a b : UInt64) : Scalar UInt64 :=
  ⟨checkedAdd64 a b,
    if a.toNat + b.toNat < 2 ^ 64 then .ok (a + b) else .error Err.arithmeticOverflow, by
    intro _
    simp only [checkedAdd64, SolanaM.require, decide_eq_true_eq, u64_add_ge_self_iff]
    split
    all_goals rfl⟩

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

@[inline] def add (a b : UInt64) : Query ι l UInt64 := (Scalar.add a b).query

@[inline] def sub (a b : UInt64) : Query ι l UInt64 := (Scalar.sub a b).query

@[inline] def min (a b : UInt64) : Query ι l UInt64 := (Scalar.min a b).query

@[inline] def mulDiv (a b d : UInt64) : Query ι l UInt64 := (Scalar.mulDiv a b d).query

@[inline] def same (a b : Key ι) : Query ι l Bool :=
  ⟨fun p => pubkeyEq (a.ptr p) (b.ptr p), fun x => .ok (decide (a.get x = b.get x)),
    fun x => a.fits x ∧ b.fits x, by
    intro x p s h fit
    exact (pubkeyEq_ok_iff ..).mpr ⟨by rw [h.key a fit.1, h.key b fit.2], rfl⟩⟩

@[inline] def writable (i : ι) : Query ι l Bool :=
  ⟨fun p => AccountView.isWritable (p.slot i), fun x => .ok (x.writable i), fun _ => True, fun h _ => h.writable i⟩

@[inline] def signer (i : ι) : Query ι l Bool :=
  ⟨fun p => AccountView.isSigner (p.slot i), fun x => .ok (x.signer i), fun _ => True, fun h _ => h.signer i⟩

@[inline] def size (i : ι) : Query ι l UInt64 :=
  ⟨fun p => AccountView.dataLen (p.slot i), fun x => .ok (UInt64.ofNat (x.acct i).data.size),
    fun _ => True, fun h _ => h.size i⟩

open AccountView (dataPtr)
@[inline] def byte (i : ι) (o : UInt64) : Query ι l UInt8 :=
  ⟨fun p => loadU8 (dataPtr (p.slot i)) o, fun x => .ok (byteArrayRead (x.acct i).data o.toNat),
    fun x => Fits x i o 1, fun h => h.byte i o⟩

@[inline] def tag (i : ι) (o : UInt64) : Query ι l UInt32 :=
  ⟨fun p => loadU32 (dataPtr (p.slot i)) o, fun x => .ok (byteArrayReadU32 (x.acct i).data o.toNat),
    fun x => Fits x i o 4, fun h => h.tag i o⟩

@[inline] def word (i : ι) (o : UInt64) : Query ι l UInt64 :=
  ⟨fun p => loadU64 (dataPtr (p.slot i)) o, fun x => .ok (byteArrayReadU64 (x.acct i).data o.toNat),
    fun x => Fits x i o 8, fun h => h.word i o⟩

@[inline] def arg (o : UInt64) (fit : o.toNat + 8 ≤ l := by decide) : Query ι l UInt64 :=
  ⟨fun p => loadU64 p.ix.ptr o, fun x => .ok (byteArrayReadU64 x.ix o.toNat), fun _ => True, fun h _ => h.arg o fit⟩

@[inline] def ixLen : Query ι l UInt64 :=
  ⟨fun p => Pure.pure p.ix.len, fun x => .ok (UInt64.ofNat x.ix.size), fun _ => True,
    fun h _ => congrArg (fun v => SvmStep.ok v _) h.ixLen⟩

@[inline] def argAt (o : UInt64) : Query ι l UInt64 :=
  ⟨fun p => loadU64 p.ix.ptr o, fun x => .ok (byteArrayReadU64 x.ix o.toNat),
    fun x => o.toNat + 8 ≤ x.ix.size, fun h fit => h.argAt o fit⟩


/-- Any read extending past the serialized account length fails the `Fits` check. -/
theorem Fits.past_end {x : Inputs ι} {i : ι} {off : UInt64} {width : Nat}
    (past : (x.acct i).data.size < off.toNat + width) : ¬ Fits x i off width := by
  intro fit
  unfold Fits AccountRegion.fits at fit
  rw [UInt64.toNat_ofNat'] at fit
  exact Nat.not_le.mpr past (Nat.le_trans fit (Nat.mod_le _ _))

theorem byte_past_end {x : Inputs ι} {i : ι} {off : UInt64}
    (past : (x.acct i).data.size < off.toNat + 1) : ¬ (byte (l := l) i off).bounded x :=
  Fits.past_end past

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
