import LeanSVM.Verify.PassedWalk

/-! The compiled form of a `Walk`. Table loops take numbers only, so one copy serves every walk. The two loops over
the passed accounts are written once per instance. -/
set_option autoImplicit false
namespace LeanSVM.Verify.PassedWalk
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler

theorem up {n i : UInt64} (h : ¬ i ≥ n) : (n - (i + 1)).toNat < (n - i).toNat := by
  have hlt : i.toNat < n.toNat := Nat.lt_of_not_ge fun hge => h (UInt64.le_iff_toNat_le.mpr hge)
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hn := n.toNat_lt
  have hadd : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add, h1]; exact Nat.mod_eq_of_lt (by omega)
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)),
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hadd]
  omega

/-! A certified loop takes at most five numbers, so a table layout is packed into one:
the size of a record, the used byte and the id word, 16 bits each. -/
@[inline, dsl_unroll] def layout (size used idOff : UInt64) : UInt64 := size ||| (used <<< 16) ||| (idOff <<< 32)

def countUsed (first count lay i acc : UInt64) : SolanaM UInt64 := do
  if h : i ≥ count then return acc
  else
    let b ← loadU8 (first + i * (lay &&& 0xFFFF)) ((lay >>> 16) &&& 0xFFFF)
    countUsed first count lay (i + 1) (if b != 0 then acc + 1 else acc)
termination_by (count - i).toNat
decreasing_by exact up h

/-- The first used record with this id, or `count`. -/
def findId (first count lay id i : UInt64) : SolanaM UInt64 := do
  if h : i ≥ count then return count
  else
    let p := first + i * (lay &&& 0xFFFF)
    if (← loadU8 p ((lay >>> 16) &&& 0xFFFF)) != 0 then
      if (← loadU64 p (lay >>> 32)) == id then return i
    findId first count lay id (i + 1)
termination_by (count - i).toNat
decreasing_by exact up h

def sumWords (word size count i acc : UInt64) : SolanaM UInt64 := do
  if h : i ≥ count then return acc
  else sumWords word size count (i + 1) (← checkedAdd64 acc (← loadU64 (word + i * size) 0))
termination_by (count - i).toNat
decreasing_by exact up h

def zeroWords (p i words : UInt64) : SolanaM Unit := do
  if h : i ≥ words then return ()
  else
    storeU64 p (i * 8) 0
    zeroWords p (i + 1) words
termination_by (words - i).toNat
decreasing_by exact up h

/-- `zeroWords` for a fresh stack frame and nothing else. The spill check gives a helper one state for all its
callers: with a pointer of its own kind at every call, this one keeps it, and the account headers with it. -/
@[noinline] def zeroFrame (p i words : UInt64) : SolanaM Unit := do
  if h : i ≥ words then return ()
  else
    storeU64 p (i * 8) 0
    zeroFrame p (i + 1) words
termination_by (words - i).toNat
decreasing_by exact up h

theorem zeroFrame_eq (p i words : UInt64) : zeroFrame p i words = zeroWords p i words := by
  rw [zeroFrame, zeroWords]
  by_cases h : i ≥ words
  · simp only [dif_pos h]
  · simp only [dif_neg h]
    rw [zeroFrame_eq p (i + 1) words]
termination_by (words - i).toNat
decreasing_by exact up h

/-! ### What the steps hand on, on the stack: state, last id, program id, the keys of `backRefs` -/

@[inline, dsl_unroll] def loadState (run : Ptr) : SolanaM State := do
  return ⟨← loadU64 run 0, ← loadU64 run 8, ← loadU64 run 16, ← loadU64 run 24⟩

/-- `irreducible` only for the elaborator: without it, checking an unrolled step whose `compute` cannot fail takes
    minutes. The compiler inlines it. -/
@[irreducible, inline] def saveState (run : Ptr) (s : State) : SolanaM Unit := do
  storeU64 run 0 s.a
  storeU64 run 8 s.b
  storeU64 run 16 s.c
  storeU64 run 24 s.d

/-- `x`, hidden from the elaborator for the reason given at `saveState`: what a step computes. -/
@[irreducible, inline] def hide {ρ : Type} (x : SolanaM ρ) : SolanaM ρ := x

theorem hide_eq {ρ : Type} (x : SolanaM ρ) : hide x = x := by unfold hide; rfl

/-! ### One passed account -/

variable {n : Nat} {len : UInt64} {la lr : Nat} {α γ δ ρ : Type}

/-- The checks of `passed`. `WellFormed` asks for `writable` and `owner := .program`. -/
@[inline, dsl_unroll] def checkPassed (spec : AccountSpec (Option (Fin n))) (acc pid : Ptr) : SolanaM Unit := do
  SolanaM.require ((← AccountView.lamports acc) != 0) spec.errLamports
  SolanaM.require (← AccountView.isWritable acc) spec.errWritable
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr acc) pid) spec.errOwner
  let size ← AccountView.dataLen acc
  SolanaM.require (size >= spec.minSize) spec.errSize
  match spec.exactSize with
  | none => pure ()
  | some l => SolanaM.require (size == l) spec.errSize
  match spec.tag with
  | none => pure ()
  | some (off, v) => SolanaM.require ((← loadU32 (AccountView.dataPtr acc) off) == v) spec.errTag

@[inline, dsl_unroll] def checkRefs : List (UInt64 × Fin n) → UInt64 → Ptr → Ptr → SolanaM Unit
  | [], _, _, _ => pure ()
  | (off, _) :: rest, at_, data, run => do
    SolanaM.require (← pubkeyEq (data + off) (← loadU64 run at_)) Err.invalidAccountData
    checkRefs rest (at_ + 8) data run

@[inline, dsl_unroll] def findRecord (w : Walk n len la lr α γ δ ρ) (acc first : Ptr) (id : UInt64) : SolanaM Ptr := do
  let j ← findId first w.table.count (layout w.table.size w.table.used w.table.id) id 0
  SolanaM.require (j < w.table.count) w.errRecord
  let rec_ := first + j * w.table.size
  SolanaM.require (← pubkeyEq (rec_ + w.table.key) (AccountView.keyPtr acc)) w.errKey
  return rec_

/-- Pass 1: check the account, then fold. Writes only the stack. -/
@[inline, dsl_unroll] def lookBody (w : Walk n len la lr α γ δ ρ) (acc first run : Ptr) :
    SolanaM Unit := do
  AccountView.requireNonDup acc w.errDup
  checkPassed w.passed acc (← loadU64 run 48)
  let data := AccountView.dataPtr acc
  checkRefs w.backRefs 56 data run
  let id ← loadU64 data w.table.accId
  SolanaM.require ((← loadU64 run 32) < id) w.errOrder
  storeU64 run 32 id
  let rec_ ← findRecord w acc first id
  let r ← w.look.row.run rec_
  let g ← (w.look.acc r).run data
  let s ← (w.look.compute (← loadState run) g r).run
  saveState run s

/-- Pass 2: compute, then write the account, its record and the state. -/
@[inline, dsl_unroll] def writeBody (w : Walk n len la lr α γ δ ρ) (acc first run : Ptr) :
    SolanaM Unit := do
  AccountView.requireNonDup acc w.errDup
  let data := AccountView.dataPtr acc
  let rec_ ← findRecord w acc first (← loadU64 data w.table.accId)
  let r ← w.step.row.run rec_
  let g ← (w.step.acc r).run data
  let v ← hide (w.step.compute (← loadState run) g r).run
  (w.step.accWords v).emit data (pure ())
  (w.step.recWords v).emit rec_ (pure ())
  if w.step.clear v then zeroWords rec_ 0 (w.table.size >>> 3)
  saveState run (w.step.next v)

/-! ### The whole call -/

@[inline, dsl_unroll] def saveKeys (slot : Fin n → AccountView) : List (UInt64 × Fin n) → UInt64 → Ptr → SolanaM Unit
  | [], _, _ => pure ()
  | (_, i) :: rest, at_, run => do
    storeU64 run at_ (AccountView.keyPtr (slot i))
    saveKeys slot rest (at_ + 8) run

/-- The sums, handed on one by one, so that no list exists at run time. -/
@[inline, dsl_unroll] def sumAll (first size count : UInt64) :
    List UInt64 → (List UInt64 → SolanaM Unit) → SolanaM Unit
  | [], k => k []
  | off :: rest, k => do
    let v ← sumWords (first + off) size count 0 0
    sumAll first size count rest fun l => k (v :: l)

/-- Everything but the two loops, which an instance passes in: `loop acc table run count i`. -/
@[inline, dsl_unroll] def main (w : Walk n len la lr α γ δ ρ)
    (loop₁ loop₂ : AccountView → Ptr → Ptr → UInt64 → UInt64 → SolanaM Unit)
    (clock : SolanaM UInt64) (input : Ptr) : SolanaM Unit :=
  withPrefixTrailing n input w.errDup fun cur => do
    let slot ← clock
    SolanaM.require (cur.ix.len >= len) Err.invalidInstructionData
    let a ← (guardedRead w.specs Err.invalidAccountData w.distinct w.read).run cur
    let count := cur.rest.count
    SolanaM.require (count <= w.max) w.errCount
    let head := AccountView.dataPtr (cur.slot w.table.acc)
    let first := head + w.table.first
    let used ← countUsed first w.table.count (layout w.table.size w.table.used w.table.id) 0 0
    SolanaM.require (used == count) w.errCount
    let run ← stackAlloc 120
    saveState run (w.start a slot)
    storeU64 run 32 0
    storeU64 run 48 cur.pid
    saveKeys cur.slot w.backRefs 56 run
    loop₁ cur.rest.start first run count 0
    let s ← (w.decide a (← loadState run)).run
    saveState run s
    loop₂ cur.rest.start first run count 0
    sumAll first w.table.size w.table.count w.sums fun sums => do
      (w.finish a (← loadState run) sums).emit head (pure ())

/-! ### The walk itself, with the loops over `w`. A compiled instance is proved equal to this. -/

def lookLoop (w : Walk n len la lr α γ δ ρ) (acc : AccountView) (first run : Ptr)
    (count i : UInt64) : SolanaM Unit := do
  if h : i ≥ count then return ()
  else
    lookBody w acc first run
    lookLoop w (← AccountView.nextCursor acc) first run count (i + 1)
termination_by (count - i).toNat
decreasing_by exact up h

def writeLoop (w : Walk n len la lr α γ δ ρ) (acc : AccountView) (first run : Ptr)
    (count i : UInt64) : SolanaM Unit := do
  if h : i ≥ count then return ()
  else
    writeBody w acc first run
    writeLoop w (← AccountView.nextCursor acc) first run count (i + 1)
termination_by (count - i).toNat
decreasing_by exact up h

/-- Any loop with the same unfolding equation is the walk's loop. -/
theorem loop_eq (body : AccountView → Ptr → Ptr → SolanaM Unit)
    (f g : AccountView → Ptr → Ptr → UInt64 → UInt64 → SolanaM Unit)
    (hf : ∀ acc first run count i, f acc first run count i =
      if i ≥ count then Pure.pure () else body acc first run >>= fun _ =>
        AccountView.nextCursor acc >>= fun nxt => f nxt first run count (i + 1))
    (hg : ∀ acc first run count i, g acc first run count i =
      if i ≥ count then Pure.pure () else body acc first run >>= fun _ =>
        AccountView.nextCursor acc >>= fun nxt => g nxt first run count (i + 1)) : f = g := by
  funext acc first run count i
  induction h : (count - i).toNat using Nat.strongRecOn generalizing i acc with
  | _ m ih =>
    rw [hf, hg]
    split
    · rfl
    · next more =>
      refine congrArg _ (funext fun _ => congrArg _ (funext fun nxt => ?_))
      exact ih _ (h ▸ up more) nxt (i + 1) rfl

def Walk.entry (w : Walk n len la lr α γ δ ρ) (clock : SolanaM UInt64) (input : Ptr) : SolanaM Unit :=
  main w (lookLoop w) (writeLoop w) clock input

end LeanSVM.Verify.PassedWalk
