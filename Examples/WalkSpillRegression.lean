/-
  Examples.WalkSpillRegression
  Build-time regression for the spill gate on walks over accounts (lean-svm#188).

  Every `probe*` writes through a pointer that the gate cannot place and must be refused. Every `ctrl*` is
  its nearest safe program and must compile. The gate only keeps writes away from spill slots; bounds inside
  the serialized input are not its job.
-/
import LeanSVM
import LeanSVM.Compiler.Driver
import LeanSVM.Verify.Hygiene

namespace Examples.WalkSpillRegression
open LeanSVM

@[noinline] def bumpOne (a : AccountView) : SolanaM Unit := do
  AccountView.requireNonDup a 7
  let d := AccountView.dataPtr a
  storeU64 d 0 ((← loadU64 d 0) + 1)
@[noinline] def bumpRaw (a : AccountView) : SolanaM Unit := do
  let d := AccountView.dataPtr a
  storeU64 d 0 ((← loadU64 d 0) + 1)

theorem dec {rem : UInt64} (h : ¬ rem = 0) : (rem - 1).toNat < rem.toNat := by
  have h0 : rem.toNat ≠ 0 := fun e => h (UInt64.toNat_inj.mp e)
  have h1 : (1 : UInt64).toNat = 1 := rfl
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]; omega

def walk (cur rem : UInt64) : SolanaM Unit := do
  if h : rem = 0 then return ()
  else
    bumpOne cur
    walk (← AccountView.nextCursor cur) (rem - 1)
termination_by rem.toNat
decreasing_by exact dec h
def walkRaw (cur rem : UInt64) : SolanaM Unit := do
  if h : rem = 0 then return ()
  else
    bumpRaw cur
    walkRaw (← AccountView.nextCursor cur) (rem - 1)
termination_by rem.toNat
decreasing_by exact dec h
/-- Each turn also writes the account after the current one, checked or not. -/
def walkAhead (cur rem : UInt64) : SolanaM Unit := do
  if h : rem = 0 then return ()
  else
    bumpOne cur
    let nxt ← AccountView.nextCursor cur
    bumpRaw nxt
    walkAhead nxt (rem - 1)
termination_by rem.toNat
decreasing_by exact dec h
def walkAheadOk (cur rem : UInt64) : SolanaM Unit := do
  if h : rem = 0 then return ()
  else
    bumpOne cur
    walkAheadOk (← AccountView.nextCursor cur) (rem - 1)
termination_by rem.toNat
decreasing_by exact dec h

def ctrlWalk (input : Ptr) : SolanaM Unit := do
  walk (Input.firstAccount input) (← Input.numAccounts input)
def probeNoDupCheck (input : Ptr) : SolanaM Unit := do
  walkRaw (Input.firstAccount input) (← Input.numAccounts input)
def probeOnePast (input : Ptr) : SolanaM Unit := do
  walk (Input.firstAccount input) ((← Input.numAccounts input) + 1)
@[inline] def fromSecond (input : Ptr) (skipped : UInt64) : SolanaM Unit := do
  let n ← Input.numAccounts input
  SolanaM.require (n >= 1) 1
  let c0 := Input.firstAccount input
  AccountView.requireNonDup c0 7
  walk (← AccountView.nextCursor c0) (n - skipped)
def ctrlFromSecond (input : Ptr) : SolanaM Unit := fromSecond input 1
def probeFromSecond (input : Ptr) : SolanaM Unit := fromSecond input 0
def probeTwoPast (input : Ptr) : SolanaM Unit := do
  walk (Input.firstAccount input) ((← Input.numAccounts input) + 2)
def probeAhead (input : Ptr) : SolanaM Unit := do
  walkAhead (Input.firstAccount input) (← Input.numAccounts input)

/-- Both branches bound the same count `n - 1`; only `lo` accounts are known after the join. -/
@[inline] def joinedCount (input : Ptr) (lo : UInt64) : SolanaM Unit := do
  let n ← Input.numAccounts input
  SolanaM.require (n >= 1) 1
  let c0 := Input.firstAccount input
  AccountView.requireNonDup c0 7
  let x ← loadU64 (AccountView.dataPtr c0) 0
  let rem ← if x == 0 then do
      SolanaM.require (n >= 4) 1
      storeU64 (AccountView.dataPtr c0) 8 1
      pure (n - 1)
    else do
      SolanaM.require (n >= lo) 1
      storeU64 (AccountView.dataPtr c0) 8 2
      pure (n - 1)
  let c1 ← AccountView.nextCursor c0
  AccountView.requireNonDup c1 7
  let c2 ← AccountView.nextCursor c1
  AccountView.requireNonDup c2 7
  let c3 ← AccountView.nextCursor c2
  AccountView.requireNonDup c3 7
  let c4 ← AccountView.nextCursor c3
  storeU64 (AccountView.dataPtr c4) 0 rem
def ctrlJoinedCount (input : Ptr) : SolanaM Unit := joinedCount input 4
def probeJoinedCount (input : Ptr) : SolanaM Unit := joinedCount input 2

/-- The count of one path against the cursor of the other. -/
@[inline] def mixed (input : Ptr) (k : UInt64) : SolanaM Unit := do
  let n ← Input.numAccounts input
  SolanaM.require (n >= 3) 1
  let c0 := Input.firstAccount input
  AccountView.requireNonDup c0 7
  let c1 ← AccountView.nextCursor c0
  AccountView.requireNonDup c1 7
  let c2 ← AccountView.nextCursor c1
  let x ← loadU64 (AccountView.dataPtr c0) 0
  let (cur, rem) ← if x == 0 then do
      storeU64 (AccountView.dataPtr c0) 8 1
      pure (c1, n - 1)
    else do
      storeU64 (AccountView.dataPtr c0) 8 2
      pure (c2, n - k)
  walk cur rem
def ctrlMixed (input : Ptr) : SolanaM Unit := mixed input 2
def probeMixed (input : Ptr) : SolanaM Unit := mixed input 0

/-- A stack slot that holds the count on one path and another word on the other. -/
@[inline] def slot (input : Ptr) (other : Bool) : SolanaM Unit := do
  let n ← Input.numAccounts input
  SolanaM.require (n >= 1) 1
  let c0 := Input.firstAccount input
  AccountView.requireNonDup c0 7
  let x ← loadU64 (AccountView.dataPtr c0) 0
  let box ← stackAlloc 8
  if x == 0 then storeU64 box 0 n
  else if other then storeU64 box 0 (← loadU64 (AccountView.dataPtr c0) 8)
  else storeU64 box 0 n
  walk c0 (← loadU64 box 0)
def ctrlSlot (input : Ptr) : SolanaM Unit := slot input false
def probeSlot (input : Ptr) : SolanaM Unit := slot input true

@[inline] def offset (input : Ptr) (mask : UInt64) : SolanaM Unit := do
  let c0 := Input.firstAccount input
  AccountView.requireNonDup c0 7
  let v ← loadU64 (AccountView.dataPtr c0) 0
  storeU64 (AccountView.dataPtr c0 + (v &&& mask)) 0 v
def ctrlOffset (input : Ptr) : SolanaM Unit := offset input 1023
def probeOffset (input : Ptr) : SolanaM Unit := offset input 0xffffffffffffffff

/-! The two shapes that were refused before. -/

def skip (cur rem : UInt64) : SolanaM UInt64 := do
  if h : rem = 0 then return cur
  else skip (← AccountView.nextCursor cur) (rem - 1)
termination_by rem.toNat
decreasing_by exact dec h
/-- The walk to the end pins the account count; the write loop's turns must still stay apart. -/
def ctrlAfterSkip (input : Ptr) : SolanaM Unit := do
  let n ← Input.numAccounts input
  let e ← skip (Input.firstAccount input) n
  SolanaM.require ((← loadU64 e 0) == 0) 1
  walk (Input.firstAccount input) n

@[noinline] def bumpBy (a k : UInt64) : SolanaM Unit := do
  AccountView.requireNonDup a 7
  let d := AccountView.dataPtr a
  storeU64 d 0 ((← loadU64 d 0) + k)

@[noinline] def walkThree (c0 k1 k2 k3 n : UInt64) : SolanaM Unit := do
  if n == 0 then return ()
  bumpBy c0 k1
  let c1 ← AccountView.nextCursor c0
  if n == 1 then return ()
  bumpBy c1 k2
  let c2 ← AccountView.nextCursor c1
  if n == 2 then return ()
  bumpBy c2 k3
@[noinline] def flags (p : Ptr) : SolanaM UInt64 := do
  if (← loadU64 p 24) == 0 then return 0
  loadU64 p 32
/-- The count goes to the helper through a stack slot, after two result paths bounded it differently. -/
def ctrlCountSlot (input : Ptr) : SolanaM Unit := do
  let n ← Input.numAccounts input
  SolanaM.require (n >= 1) 1
  let a0 := Input.firstAccount input
  AccountView.requireNonDup a0 7
  let c ← AccountView.nextCursor a0
  let rem := n - 1
  SolanaM.require (rem <= 3) 1
  SolanaM.require ((← flags (AccountView.dataPtr a0)) == rem) 1
  let d0 := AccountView.dataPtr a0
  walkThree c (← loadU64 d0 0) (← loadU64 d0 8) (← loadU64 d0 16) rem

/-! Loops that move a pointer along the data of one account. Its offset has to be widened, or the analysis takes a step for
every 8 bytes that an account can have. -/

def sumAlong (p rem acc : UInt64) : SolanaM UInt64 := do
  if h : rem = 0 then return acc
  else sumAlong (p + 8) (rem - 1) (acc + (← loadU64 p 0))
termination_by rem.toNat
decreasing_by exact dec h
def ctrlReadAlong (input : Ptr) : SolanaM Unit := do
  let a := Input.firstAccount input
  AccountView.requireNonDup a 7
  let n ← AccountView.dataLen a
  SolanaM.require ((← sumAlong (AccountView.dataPtr a) (n >>> 3) 0) == 0) 1

def clearAlong (p rem : UInt64) : SolanaM Unit := do
  if h : rem = 0 then return ()
  else
    storeU64 p 0 0
    clearAlong (p + 8) (rem - 1)
termination_by rem.toNat
decreasing_by exact dec h
/-- The same loop with a write: nothing says where it ends. -/
def probeWriteAlong (input : Ptr) : SolanaM Unit := do
  let a := Input.firstAccount input
  AccountView.requireNonDup a 7
  clearAlong (AccountView.dataPtr a) (← loadU64 (AccountView.dataPtr a) 0)

/-- A loop that writes to one of three places, whichever the account asks for: its offset moves, but not far. -/
def pickAlong (d p rem : UInt64) : SolanaM Unit := do
  if h : rem = 0 then return ()
  else
    storeU64 p 0 rem
    let x ← loadU64 d 24
    if x == 1 then pickAlong d (d + 8) (rem - 1)
    else if x == 2 then pickAlong d (d + 16) (rem - 1)
    else pickAlong d d (rem - 1)
termination_by rem.toNat
decreasing_by all_goals exact dec h
def ctrlPickAlong (input : Ptr) : SolanaM Unit := do
  let a := Input.firstAccount input
  AccountView.requireNonDup a 7
  let d := AccountView.dataPtr a
  pickAlong d d (← loadU64 d 32)
/-- The same, and then a walk over all accounts, which needs every header to be as it was. -/
def ctrlPickThenWalk (input : Ptr) : SolanaM Unit := do
  let n ← Input.numAccounts input
  SolanaM.require (n >= 1) 1
  let a := Input.firstAccount input
  AccountView.requireNonDup a 7
  SolanaM.require ((← AccountView.dataLen a) >= 64) 1
  let d := AccountView.dataPtr a
  pickAlong d d (← loadU64 d 32)
  walk a n

open Lean Elab Command LeanSVM.Compiler

run_cmd do
  let env ← getEnv
  for nm in [``probeNoDupCheck,
      ``probeOnePast,
      ``probeTwoPast,
      ``probeFromSecond,
      ``probeAhead,
      ``probeJoinedCount,
      ``probeMixed,
      ``probeSlot,
      ``probeOffset,
      ``probeWriteAlong] do
    match compileEntrypoint env nm with
    | .ok _ => throwError s!"lean-svm#188 REGRESSION: `{nm}` compiled but must be refused"
    | .error e =>
      unless (e.splitOn "TraceSpillSafe violation").length > 1 && (e.splitOn "unsafe destination").length > 1 do
        throwError s!"lean-svm#188 REGRESSION: `{nm}` refused for another reason: {e}"
  for nm in [``ctrlWalk,
      ``ctrlFromSecond,
      ``ctrlJoinedCount,
      ``ctrlMixed,
      ``ctrlSlot,
      ``ctrlOffset,
      ``ctrlAfterSkip,
      ``ctrlCountSlot,
      ``ctrlReadAlong,
      ``ctrlPickAlong,
      ``ctrlPickThenWalk] do
    if let .error e := compileEntrypoint env nm then
      throwError s!"lean-svm#188 REGRESSION: `{nm}` must compile: {e}"

end Examples.WalkSpillRegression
