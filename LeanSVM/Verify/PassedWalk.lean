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

`Walk` is what an author writes. `Walk.eval` says what a successful call means: a fold over the list of passed
accounts, without pointers.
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

namespace Walk
variable {n : Nat} {len : UInt64} {la lr : Nat} {α γ δ ρ : Type} (w : Walk n len la lr α γ δ ρ)

/-! ## What a successful call means: accounts, one list, no pointers -/

def recAt (j : Nat) : Nat := w.table.first.toNat + j * w.table.size.toNat
def record (t : ByteArray) (j : Nat) : ByteArray := t.extract (w.recAt j) (w.recAt j + w.table.size.toNat)
def inUse (t : ByteArray) (j : Nat) : Bool := byteArrayRead t (w.recAt j + w.table.used.toNat) != 0
def idOf (e : TrailEntry) : UInt64 := byteArrayReadU64 e.acct.data w.table.accId.toNat

/-- The record of a passed account: the first used one with its id. It must hold the account's key. -/
def place (t : ByteArray) (e : TrailEntry) : Except UInt64 Nat :=
  match (List.range w.table.count.toNat).find? fun j =>
      w.inUse t j && byteArrayReadU64 t (w.recAt j + w.table.id.toNat) == w.idOf e with
  | none => .error w.errRecord
  | some j =>
    if byteArrayReadPubkey t (w.recAt j + w.table.key.toNat) == e.key then .ok j else .error w.errKey

/-- The checks on one passed account. -/
def admit (x : Query.Inputs (Fin n)) (e : TrailEntry) : Except UInt64 Unit := do
  if e.dup then .error w.passed.errWritable
  (w.passed.check (l := len.toNat) none).eval (x.extend e)
  for r in w.backRefs do
    if byteArrayReadPubkey e.acct.data r.1.toNat != x.key r.2 then .error Err.invalidAccountData

def rising (accounts : List TrailEntry) : Bool :=
  let ids := accounts.map w.idOf
  ids.all (· != 0) && Decidable.decide (ids.Pairwise (fun a b : UInt64 => a.toNat < b.toNat))

def lookOne (t : ByteArray) (s : State) (e : TrailEntry) : Except UInt64 State := do
  let j ← w.place t e
  let r := w.look.row.eval (w.record t j)
  (w.look.compute s ((w.look.acc r).eval e.acct.data) r).eval

def shift (by_ : Nat) (ws : Contract.Words) : Contract.Words := ws.map fun p => (p.1 + UInt64.ofNat by_, p.2)

/-- Pass 2 on one account: the state, the words of the account, the words of its record. -/
def writeOne (s : State) (d r : ByteArray) : Except UInt64 (State × Contract.Words × Contract.Words) := do
  let row := w.step.row.eval r
  let v ← (w.step.compute s ((w.step.acc row).eval d) row).eval
  let zero : Contract.Words := if w.step.clear v
    then (List.range (w.table.size.toNat / 8)).map fun k => (UInt64.ofNat (8 * k), 0) else []
  return (w.step.next v, (w.step.accWords v).words, (w.step.recWords v).words ++ zero)

/-- The state and the table so far, the writes to the passed accounts, and the writes to the table account. -/
structure Done where
  state : State
  table : ByteArray
  passed : List (Pubkey × Contract.Words)
  head : Contract.Words

def writeStep (g : Done) (e : TrailEntry) : Except UInt64 Done := do
  let j ← w.place g.table e      -- looked up again, in the table as it is now
  let (s, av, rv) ← w.writeOne g.state e.acct.data (w.record g.table j)
  let rv := shift (w.recAt j) rv
  return ⟨s, applyWordsBytes g.table rv, g.passed ++ [(e.key, av)], g.head ++ rv⟩

/-- The whole call: the words written, one entry per account, so each account is listed once. -/
def eval (x : Query.Inputs (Fin n)) (slot : UInt64) : Except UInt64 (List (Pubkey × Contract.Words)) := do
  if x.ix.size < len.toNat then .error Err.invalidInstructionData
  let a ← (guardedRead w.specs Err.invalidAccountData w.distinct w.read).eval x
  let t := (x.acct w.table.acc).data
  if w.max.toNat < x.rest.length then .error w.errCount
  if x.rest.length ≠ (List.range w.table.count.toNat).countP (w.inUse t) then .error w.errCount
  x.rest.forM (w.admit x)
  if !w.rising x.rest then .error w.errOrder
  let s ← x.rest.foldlM (w.lookOne t) (w.start a slot)
  let s ← (w.decide a s).eval
  let g ← x.rest.foldlM w.writeStep ⟨s, t, [], []⟩
  let sums ← w.sums.mapM fun off => do
    let v := ((List.range w.table.count.toNat).map fun j =>
      (byteArrayReadU64 g.table (w.recAt j + off.toNat)).toNat).sum
    if v < 2 ^ 64 then .ok (UInt64.ofNat v) else .error Err.arithmeticOverflow
  return g.passed ++ [(x.key w.table.acc, g.head ++ (w.finish a g.state sums).words)]

/-! ## Static conditions: every read and write lies inside its window. None depends on a transaction.

`svm_passed_walk` proves them as `name.wellFormed`, clause by clause (`name.wf.table`, ...). -/

/-- The table lies inside its account, and `finish` writes inside it. -/
def TableFits : Prop := ∃ s, (w.table.acc, s) ∈ w.specs ∧ s.writable = true ∧ s.owner = .program ∧
  w.table.first.toNat + w.table.count.toNat * w.table.size.toNat ≤ s.minSize.toNat ∧
  ∀ a st sums, Contract.Fits s.minSize.toNat (w.finish a st sums).words

/-- A passed account is writable and the program's, and what is read of it lies inside `la` bytes. -/
def PassedFits : Prop := w.passed.writable = true ∧ w.passed.owner = .program ∧ w.passed.minSize.toNat = la ∧
  w.table.accId.toNat + 8 ≤ la ∧ (∀ r ∈ w.backRefs, r.1.toNat + 32 ≤ la) ∧ w.backRefs.length ≤ 8

/-- The steps do not check these, so a passed account may not ask for them. -/
def Unchecked : Prop := w.passed.signer = false ∧ w.passed.magic = none ∧ ∀ off v, w.passed.tag = some (off, v) →
  off.toNat + 4 ≤ la

/-- The record views span one record, whose size and offsets the compiled loops can hold. -/
def RecordFits : Prop := lr = w.table.size.toNat ∧ w.table.size.toNat % 8 = 0 ∧ w.table.size.toNat < 65536 ∧
  w.table.used.toNat + 1 ≤ w.table.size.toNat ∧ w.table.id.toNat + 8 ≤ w.table.size.toNat ∧
  w.table.key.toNat + 32 ≤ w.table.size.toNat

/-- The declared read stays inside its accounts, as for a `VerifiedHandler`. -/
def ReadBounded : Prop := ∀ x : Query.Inputs (Fin n), len.toNat ≤ x.ix.size →
  (guardedRead w.specs Err.invalidAccountData w.distinct w.read).bounded x

/-- Every summed offset is a word of a record. -/
def SumsFit : Prop := ∀ off ∈ w.sums, off.toNat + 8 ≤ w.table.size.toNat

/-- `step` writes inside the account and inside the record. Words may overlap, each other or `used`, `id`, `key`:
    `eval` applies them in order, and `ran` says no more than that. -/
def WordsFit : Prop :=
  ∀ v, Contract.Fits la (w.step.accWords v).words ∧ Contract.Fits w.table.size.toNat (w.step.recWords v).words

structure WellFormed : Prop where
  table : w.TableFits
  passed : w.PassedFits
  unchecked : w.Unchecked
  record : w.RecordFits
  bounded : w.ReadBounded
  sums : w.SumsFit
  words : w.WordsFit

end Walk
end LeanSVM.Verify.PassedWalk
