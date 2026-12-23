import LeanSVM.Verify.PassedWalkCommand

/-! `svm_passed_walk` on a small walk, and the walks it refuses, with the words it uses. -/
set_option autoImplicit false
namespace LeanSVM.Verify.PassedWalk.Test
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.PassedWalk LeanSVM.Verify.VerifiedHandler

def rec_ : View 56 UInt8 := View.u8 0
def amount (_ : UInt8) : View 16 UInt64 := View.u64 8

def add (s : State) (a : UInt64) (_ : UInt8) : Scalar State := Scalar.pure { s with a := s.a + a }
def copy (s : State) (a : UInt64) (_ : UInt8) : Scalar (State × UInt64) := Scalar.pure (s, a)

/-- Each passed account holds an id and an amount. Its record holds the id, the key and a copy of the amount.
    The call copies the amounts and writes their total. -/
def sum : Walk 1 0 16 56 UInt64 UInt64 UInt8 (State × UInt64) where
  specs := [(0, { writable := true, owner := .program, minSize := 232 })]
  passed := { writable := true, owner := .program, minSize := 16 }
  table := { acc := 0, first := 8, size := 56, count := 4, used := 0, id := 8, key := 16, accId := 0 }
  max := 4
  read := Pure.pure 0
  start _ _ := ⟨0, 0, 0, 0⟩
  look := { row := rec_, acc := amount, compute := add }
  decide _ s := Scalar.pure s
  step := { row := rec_, acc := amount, compute := copy, next := (·.1), accWords := fun _ => .nil,
            recWords := fun p => .put 48 p.2 .nil }
  sums := [48]
  finish
    | _, _, [total] => .put 0 total .nil
    | _, _, _ => .nil

svm_passed_walk sumCmd := sum

example : sum.WellFormed := sumCmd.wellFormed

/-- A clause proved by hand is taken as it is. -/
theorem handCmd.wf.sums : sum.SumsFit := fun off h => by
  change off ∈ [48] at h
  rw [List.mem_singleton.mp h]; decide

svm_passed_walk handCmd := sum

/-! ## Refused -/

def wordBeyond : Walk 1 0 16 56 UInt64 UInt64 UInt8 (State × UInt64) :=
  { sum with step := { sum.step with recWords := fun p => .put 52 p.2 .nil } }

/-- error: `recWords`: field at 52 does not fit into 56 bytes of the record -/
#guard_msgs in
svm_passed_walk wordBeyondCmd := wordBeyond

def unsigned : Walk 1 0 16 56 UInt64 UInt64 UInt8 (State × UInt64) :=
  { sum with passed := { sum.passed with signer := true } }

/-- error: a passed account cannot be asked to sign -/
#guard_msgs in
svm_passed_walk unsignedCmd := unsigned

def shortRecord : View 52 UInt8 := View.u8 0

def oddSize : Walk 1 0 16 52 UInt64 UInt64 UInt8 (State × UInt64) :=
  { sum with
    table := { sum.table with size := 52 }
    look := { row := shortRecord, acc := amount, compute := add }
    step := { row := shortRecord, acc := amount, compute := copy, next := (·.1), accWords := fun _ => .nil,
              recWords := fun _ => .nil }
    sums := [] }

/-- error: record size 52 is not a multiple of 8 -/
#guard_msgs in
svm_passed_walk oddSizeCmd := oddSize

def manyRefs : Walk 1 0 48 56 UInt64 UInt64 UInt8 (State × UInt64) :=
  { sum with
    passed := { sum.passed with minSize := 48 }
    backRefs := List.replicate 9 (16, 0)
    look := { row := rec_, acc := fun _ => View.u64 8, compute := add }
    step := { row := rec_, acc := fun _ => View.u64 8, compute := copy, next := (·.1), accWords := fun _ => .nil,
              recWords := fun _ => .nil } }

/-- error: 9 back references, at most 8 -/
#guard_msgs in
svm_passed_walk manyRefsCmd := manyRefs

def finishBeyond : Walk 1 0 16 56 UInt64 UInt64 UInt8 (State × UInt64) :=
  { sum with finish := fun _ _ _ => .put 228 0 .nil }

/-- error: `finish`: field at 228 does not fit into 232 bytes of the table account -/
#guard_msgs in
svm_passed_walk finishBeyondCmd := finishBeyond

end LeanSVM.Verify.PassedWalk.Test
