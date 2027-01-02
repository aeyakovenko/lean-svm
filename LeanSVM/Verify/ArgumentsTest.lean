import LeanSVM.Verify.PromiseSyntax
import LeanSVM.Svm.CheckerPromiseFixtures.Program

/-!
# LeanSVM.Verify.ArgumentsTest

`arguments` (`lean-svm#246`):

1. Fields follow each other from byte 1, `@ n` leaves a gap, and an array has one reader per element.
2. `svm_call .. arguments ..` gives `d.field`, `d.DataComplete` and `d.DataExact`, which are the reads at those bytes.
3. Refused: a handler that asks for fewer bytes than the field needs, two fields on one byte, a field with the name of
   an account, a type that the command does not have.
4. `@ 0` serves a program that has no opcode.
-/

set_option autoImplicit false

open LeanSVM LeanSVM.Verify LeanSVM.Svm.CheckerPromiseFixtures

namespace LeanSVM.Verify.ArgumentsTest

/-- The data of an order. A doc comment may stand here. -/
arguments Order where
  side : u8
  amount : u64
  holder : pubkey
  price : u64[3] @ 50

-- A variable may still be called `arguments`.
def arguments : Nat := 3
example : arguments = 3 := rfl

example : Order.len = 74 := rfl
example : Order.sideOff = 1 ∧ Order.amountOff = 2 ∧ Order.holderOff = 10 ∧ Order.priceOff = 50 := ⟨rfl, rfl, rfl, rfl⟩

example : (Order.arg.side : Query (Fin 1) Order.len.toNat UInt8) = Query.argByteAt 1 := rfl
example : (Order.arg.amount : Query (Fin 1) Order.len.toNat UInt64) = Query.arg 2 := rfl
example : (Order.arg.holder : Query (Fin 1) Order.len.toNat Pubkey) = DslPubkeyQuery.argPubkey 10 := rfl
example : (Order.arg.price2 : Query (Fin 1) Order.len.toNat UInt64) = Query.arg 66 := rfl

svm_call Place accounts Impl.Stamp arguments Order entry Program.entry opcode 0

example (d : Place) : d.side = byteArrayRead d.ix 1 := rfl
example (d : Place) : d.amount = byteArrayReadU64 d.ix 2 := rfl
example (d : Place) : d.holder = byteArrayReadPubkey d.ix 10 := rfl
example (d : Place) (i : Fin 3) : d.price i = byteArrayReadU64 d.ix (50 + 8 * i.val) := rfl
example (d : Place) : d.price 2 = byteArrayReadU64 d.ix 66 := rfl

-- the array has no element 3
example (d : Place) : True := by
  fail_if_success have := d.price 3
  fail_if_success have := fun i : Nat => d.price i
  have := d.price 2
  trivial
example (d : Place) : d.DataComplete = (74 ≤ d.ix.size) := rfl
example (d : Place) : d.DataExact = (d.ix.size = 74) := rfl

/-! ### A handler that asks for 9 bytes cannot read a field that ends after them -/

arguments Flag where
  flag : u8 @ 10

example : True := by
  fail_if_success have : Query (Fin 1) 9 Pubkey := Order.arg.holder
  fail_if_success have : Query (Fin 1) 9 UInt8 := Flag.arg.flag
  fail_if_success have : Query (Fin 1) 9 UInt64 := Order.arg.price0
  have : Query (Fin 1) 11 UInt8 := Flag.arg.flag
  trivial

/-! ### Declarations that are refused -/

/-- error: arguments: `second` and `first` share a byte -/
#guard_msgs in
arguments Overlap where
  first : u64
  second : u8 @ 8

/-- error: arguments: the name `price1` is used twice or is reserved -/
#guard_msgs in
arguments Twice where
  price1 : u64
  price : u64[2]

/-- error: arguments: a field is a u8, a u64 or a pubkey, not a `u32` -/
#guard_msgs in
arguments Narrow where
  value : u32

arguments Clash where
  record : u64

/-- error: svm_call: an argument cannot be called `record`: `d.record` already means something -/
#guard_msgs in
svm_call Clashing accounts Impl.Stamp arguments Clash entry Program.entry opcode 0

/-! ### Without an opcode -/

arguments Raw where
  value : u64 @ 0
  rest : u64

example : Raw.len = 16 := rfl
example : (Raw.arg.value : Query (Fin 1) Raw.len.toNat UInt64) = Query.arg 0 := rfl

end LeanSVM.Verify.ArgumentsTest
