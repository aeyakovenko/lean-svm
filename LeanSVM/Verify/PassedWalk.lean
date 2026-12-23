import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.DslLifecycle
import LeanSVM.Verify.QueryTrailingDecode

/-!
# Write to each passed account (lean-svm#188)

Accounts: `n` declared ones, then at most `max` passed ones. Each used record of a table in a declared account
has exactly one passed account. A passed account says which record is its own: by an id word that the record
repeats, and the record holds the account's key. The ids must rise strictly, so no record comes twice.

1. declared checks and `read`
2. every passed account: the checks of `passed` and `backRefs`, then `look` folds four words. Nothing is written.
3. `decide` on those words
4. every passed account again: `step` computes new words for this account and its record.
5. `finish` writes the table account, from the last state and from sums over all records

`Walk` is what an author writes. This module holds those types only, so that `#audit_check` can allow it without
allowing the model (`PassedWalkModel`: `Walk.eval`, a fold over the passed accounts, and `Walk.WellFormed`).
-/
set_option autoImplicit false
namespace LeanSVM.Verify.PassedWalk
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
  LeanSVM.Verify.HandlerContract LeanSVM.Verify.DslLifecycle

/-- A reader of a window of `l` bytes: a record, or the data of a passed account. (`Query` reads through an
    account cursor, header and data; a record is a bare window, so this is a smaller type.) -/
structure View (l : Nat) (α : Type) where
  run : Ptr → SolanaM α
  eval : ByteArray → α
  valid : ∀ (s : SvmState) (p : Ptr) (d : ByteArray), l ≤ d.size → p.toNat + d.size ≤ 2 ^ 64 →
    d = readByteArray s p d.size → run p s = .ok (eval d) s

namespace View
variable {l : Nat} {α β : Type}

@[inline, dsl_unroll] def pure (a : α) : View l α := ⟨fun _ => Pure.pure a, fun _ => a, fun _ _ _ _ _ _ => rfl⟩
@[inline, dsl_unroll] def bind (v : View l α) (f : α → View l β) : View l β :=
  ⟨fun p => v.run p >>= fun a => (f a).run p, fun d => (f (v.eval d)).eval d, fun s p d len fit held => by
    change (match v.run p s with | .ok a s' => (f a).run p s' | .err e s' => .err e s') = _
    rw [v.valid s p d len fit held]
    exact (f (v.eval d)).valid s p d len fit held⟩
instance : Monad (View l) where
  pure := View.pure
  bind := View.bind

theorem word {s : SvmState} {p : Ptr} {d : ByteArray} (off : UInt64) (fit : p.toNat + d.size ≤ 2 ^ 64)
    (held : d = readByteArray s p d.size) (h : off.toNat + 8 ≤ d.size) :
    s.readU64 (p + off) = byteArrayReadU64 d off.toNat := by
  conv => rhs; rw [held]
  rw [byteArrayReadU64_readByteArray s p d.size off.toNat h (by omega), UInt64.ofNat_toNat]

theorem byte {s : SvmState} {p : Ptr} {d : ByteArray} (at_ : Nat) (held : d = readByteArray s p d.size)
    (h : at_ < d.size) : byteArrayRead d at_ = s.mem (p + UInt64.ofNat at_) := by
  conv => lhs; rw [held]
  exact byteArrayRead_readByteArray s p d.size at_ h

theorem at_offset (p off : UInt64) (k : Nat) : p + off + UInt64.ofNat k = p + UInt64.ofNat (off.toNat + k) := by
  rw [UInt64.ofNat_add, UInt64.ofNat_toNat, UInt64.add_assoc]

@[inline, dsl_unroll] def u8 (off : UInt64) (h : off.toNat + 1 ≤ l := by decide) : View l UInt8 :=
  ⟨fun p => loadU8 p off, fun d => byteArrayRead d off.toNat, fun s p d len _ held => by
    rw [(TxForward.fwd_loadU8 p off s).run, byte off.toNat held (by omega), UInt64.ofNat_toNat]
    rfl⟩

/-- Little-endian. -/
def read16 (d : ByteArray) (off : Nat) : UInt16 :=
  (byteArrayRead d off).toUInt16 ||| ((byteArrayRead d (off + 1)).toUInt16 <<< 8)

@[inline, dsl_unroll] def u16 (off : UInt64) (h : off.toNat + 2 ≤ l := by decide) : View l UInt16 :=
  ⟨fun p => loadU16 p off, fun d => read16 d off.toNat, fun s p d len _ held => by
    have one : p + off + 1 = p + UInt64.ofNat (off.toNat + 1) := at_offset p off 1
    rw [(TxForward.fwd_loadU16 p off s).run]
    simp only [SvmState.readU16, read16, byte off.toNat held (by omega), byte (off.toNat + 1) held (by omega),
      one, UInt64.ofNat_toNat]⟩

@[inline, dsl_unroll] def u64 (off : UInt64) (h : off.toNat + 8 ≤ l := by decide) : View l UInt64 :=
  ⟨fun p => loadU64 p off, fun d => byteArrayReadU64 d off.toNat, fun s p d len fit held => by
    rw [(TxForward.fwd_loadU64 p off s).run, word off fit held (by omega)]⟩

/-- One of two words side by side: the one at `off`, or the one 8 bytes behind it. -/
@[inline, dsl_unroll] def pair (second : Bool) (off : UInt64) (h : off.toNat + 16 ≤ l := by decide) :
    View l UInt64 :=
  ⟨fun p => loadU64 (p + (if second then 8 else 0)) off,
   fun d => byteArrayReadU64 d (off.toNat + if second then 8 else 0), fun s p d len fit held => by
    have side : ∀ k : UInt64, k.toNat = off.toNat + (if second then 8 else 0) →
        p + (if second then 8 else 0) + off = p + k := by
      intro k hk
      have eq : k = off + (if second then 8 else 0) := by
        apply UInt64.toNat_inj.mp
        rw [hk, UInt64.toNat_add]
        cases second <;> simp <;> omega
      rw [eq, UInt64.add_assoc, UInt64.add_comm off]
    have small : off.toNat + (if second then 8 else 0) < 2 ^ 64 := by
      have := off.toNat_lt
      cases second <;> simp <;> omega
    have k := side (UInt64.ofNat (off.toNat + if second then 8 else 0)) (UInt64.toNat_ofNat_of_lt' small)
    rw [(TxForward.fwd_loadU64 _ off s).run, k, word _ fit held (by
      rw [UInt64.toNat_ofNat_of_lt' small]
      cases second <;> simp <;> omega), UInt64.toNat_ofNat_of_lt' small]⟩

end View

/-- `w` with byte `i` (0 to 7, from the low end) replaced. -/
@[inline, dsl_unroll] def setByte (w i : UInt64) (b : UInt8) : UInt64 :=
  (w &&& ((0xFFFFFFFFFFFFFFFF : UInt64) - ((0xFF : UInt64) <<< (8 * i)))) ||| (b.toUInt64 <<< (8 * i))

/-- What the calls hand from one passed account to the next: four words, on the stack. -/
structure State where
  (a b c d : UInt64)

/-- A table of records in a declared account. All offsets but `first` are inside a record. -/
structure Table (n : Nat) where
  acc : Fin n          -- the account that holds it
  first : UInt64       -- where record 0 starts
  size : UInt64        -- bytes of a record
  count : UInt64       -- records
  used : UInt64        -- a byte that is not 0 if the record is in use
  id : UInt64          -- the id word
  key : UInt64         -- the key of the record's account
  accId : UInt64       -- where the passed account holds its id

/-- Pass 1 on one account. It only reads. -/
structure Look (la lr : Nat) (γ δ : Type) where
  row : View lr δ
  acc : δ → View la γ
  compute : State → γ → δ → Scalar State

/-- One rewriting of a passed account and its record. `compute` is pure. -/
structure Step (i o : Type) (la lr : Nat) (γ δ ρ : Type) where
  row : View lr δ                          -- the record
  acc : δ → View la γ                      -- the passed account
  compute : i → γ → δ → Scalar ρ
  next : ρ → o
  accWords : ρ → LeanSVM.Writes            -- offsets in the passed account's data
  recWords : ρ → LeanSVM.Writes            -- offsets in the record
  clear : ρ → Bool := fun _ => false       -- then set the whole record to zero

structure Walk (n : Nat) (len : UInt64) (la lr : Nat) (α γ δ ρ : Type) where
  specs : List (Fin n × AccountSpec (Fin n))
  distinct : List (Fin n × Fin n) := []
  passed : AccountSpec (Option (Fin n))    -- every passed account
  backRefs : List (UInt64 × Fin n) := []   -- the 32 bytes at this offset of a passed account are that key
  table : Table n
  max : UInt64
  read : Query (Fin n) len.toNat α
  start : α → UInt64 → State               -- the second argument is the clock slot
  look : Look la lr γ δ                    -- pass 1
  decide : α → State → Scalar State
  step : Step State State la lr γ δ ρ      -- pass 2
  sums : List UInt64                       -- record offsets to add up over all records
  finish : α → State → List UInt64 → LeanSVM.Writes   -- offsets in the table account
  errDup : UInt64 := Err.invalidAccountData    -- a passed account, or a declared one, comes twice
  errCount : UInt64 := Err.invalidArgument
  errOrder : UInt64 := Err.invalidArgument
  errRecord : UInt64 := Err.invalidArgument
  errKey : UInt64 := Err.invalidArgument

end LeanSVM.Verify.PassedWalk
