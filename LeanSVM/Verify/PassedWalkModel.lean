import LeanSVM.Verify.PassedWalk

/-!
# What a passed walk means, for proofs (lean-svm#188)

`Walk.eval` says what a successful call means: a fold over the list of passed accounts, without pointers.
`Walk.WellFormed` are the static conditions under which the compiled loops do that.
-/
set_option autoImplicit false
namespace LeanSVM.Verify.PassedWalk
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
  LeanSVM.Verify.HandlerContract LeanSVM.Verify.DslLifecycle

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
