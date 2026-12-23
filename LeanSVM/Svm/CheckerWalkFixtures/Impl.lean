import LeanSVM.Svm.DeclExt
import LeanSVM.Verify.PassedWalk

/-!
# LeanSVM.Svm.CheckerWalkFixtures.Impl

A program over a list of accounts (`Verify.PassedWalk`) for `CheckerWalkTest`. A `book` account has four records.
Each record in use names one item account, which holds an id and an amount. The one instruction takes the book and
then the items: it adds up their amounts, writes the total into the book and sets each amount to 0.
-/

set_option autoImplicit false

namespace LeanSVM.Svm.CheckerWalkFixtures.Impl

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.PassedWalk LeanSVM.Verify.VerifiedHandler

structure Item where
  id : UInt64
  amount : UInt64

def Item.readBytes (data : ByteArray) : Item := ⟨byteArrayReadU64 data 0, byteArrayReadU64 data 8⟩

/-- The item accounts that the records in use name. -/
structure Book where
  items : List Pubkey

def Book.readBytes (data : ByteArray) : Book :=
  ⟨((List.range 4).filter fun j => byteArrayRead data (8 + j * 56) != 0).map fun j =>
    byteArrayReadPubkey data (8 + j * 56 + 16)⟩

accounts Collect := book

def rec_ : View 56 UInt8 := View.u8 0
def amount (_ : UInt8) : View 16 UInt64 := View.u64 8

def add (s : State) (a : UInt64) (_ : UInt8) : Scalar State := Scalar.pure { s with a := s.a + a }
def copy (s : State) (a : UInt64) (_ : UInt8) : Scalar (State × UInt64) := Scalar.pure (s, a)

def walk : Walk 1 0 16 56 UInt64 UInt64 UInt8 (State × UInt64) where
  specs := [(0, { writable := true, owner := .program, minSize := 232 })]
  passed := { writable := true, owner := .program, minSize := 16 }
  table := { acc := 0, first := 8, size := 56, count := 4, used := 0, id := 8, key := 16, accId := 0 }
  max := 4
  read := Pure.pure 0
  start _ _ := ⟨0, 0, 0, 0⟩
  look := { row := rec_, acc := amount, compute := add }
  decide _ s := Scalar.pure s
  step := { row := rec_, acc := amount, compute := copy, next := (·.1), accWords := fun _ => .put 8 0 .nil,
            recWords := fun p => .put 48 p.2 .nil }
  sums := [48]
  finish
    | _, _, [total] => .put 0 total .nil
    | _, _, _ => .nil

end LeanSVM.Svm.CheckerWalkFixtures.Impl
