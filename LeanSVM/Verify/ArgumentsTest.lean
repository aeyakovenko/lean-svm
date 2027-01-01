import LeanSVM.Svm.AccountsMacro
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.HandlerForm
import LeanSVM.Verify.ArgumentsMacro
import LeanSVM.Verify.PromiseSyntax
import LeanSVM.Compiler.CertifyDriver
import LeanSVM.Verify.Hygiene

/-!
# Checks of `arguments` and of `svm_call .. arguments ..` (`lean-svm#246`)

1. The positions: one field after the other from byte 1, and at the byte after `@`.
2. The reader of a handler and the reader of a promise are the ones written by hand with the same number.
3. `svm_call` gives one reader for each field, also with a binder and next to `records` and `passed`.
4. A handler compiles to the same bytes with the names as with the numbers.
5. What is refused, and with which words.
-/

set_option autoImplicit false

namespace LeanSVM.Verify.ArgumentsTest
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslGenericEntry

/-! ### Positions and readers -/

arguments OrderArgs := side : u8, price : u64, owner : pubkey, limit : u64 @ 48, flag : u8 @ 44, last : u8

/-- The end of the field that ends last, which is not the last one of the list. -/
example : OrderArgs.size = 56 := rfl

variable {ι : Type}

example : (OrderArgs.side : Query ι 56 UInt8) = Query.argByteAt 1 := rfl
example : (OrderArgs.price : Query ι 56 UInt64) = Query.arg 2 := rfl
example : (OrderArgs.owner : Query ι 56 Pubkey) = DslPubkeyQuery.argPubkey 10 := rfl
example : (OrderArgs.limit : Query ι 56 UInt64) = Query.arg 48 := rfl
example : (OrderArgs.flag : Query ι 56 UInt8) = Query.argByteAt 44 := rfl
example : (OrderArgs.last : Query ι 56 UInt8) = Query.argByteAt 45 := rfl

example (ix : ByteArray) : OrderArgs.sideIn ix = byteArrayRead ix 1 := rfl
example (ix : ByteArray) : OrderArgs.priceIn ix = byteArrayReadU64 ix 2 := rfl
example (ix : ByteArray) : OrderArgs.ownerIn ix = byteArrayReadPubkey ix 10 := rfl
example (ix : ByteArray) : OrderArgs.limitIn ix = byteArrayReadU64 ix 48 := rfl

/-- What the handler reads is what the promise reads. -/
example (x : Inputs ι) : (OrderArgs.price (l := 56)).eval x = .ok (OrderArgs.priceIn x.ix) := rfl
example (x : Inputs ι) : (OrderArgs.side (l := 56)).eval x = .ok (OrderArgs.sideIn x.ix) := rfl
example (x : Inputs ι) : (OrderArgs.owner (l := 56)).eval x = .ok (OrderArgs.ownerIn x.ix) := rfl

/-- The word is not reserved. -/
def usesArguments (arguments : Nat) : Nat := arguments + 1

/-! ### The same bytes -/

accounts Note := record, owner

arguments NoteArgs := kind : u8, amount : u64 @ 4, who : pubkey

@[inline] def named (_ : UInt64) : Handler 1 (Fin Note.count) NoteArgs.size (UInt64 × Pubkey) Unit where
  targets := fun _ => Note.record
  specs := [(Note.record, { writable := true, minSize := 8 }), (Note.owner, { signer := true })]
  errAlias := Err.invalidAccountData
  read := do
    check ((← ixLen) == 44) Err.invalidInstructionData
    check ((← NoteArgs.kind) == 7) Err.invalidInstructionData
    let amount ← NoteArgs.amount
    let who ← NoteArgs.who
    Query.pure (amount, who)
  compute := fun _ _ => Pure.pure ()
  fields := fun _ (amount, who) _ _ => Writes.put 0 (amount ^^^ who.w3) Writes.nil
  event := fun _ slot _ => ⟨1, slot, 0, 0, 0⟩

@[inline] def numbered (_ : UInt64) : Handler 1 (Fin Note.count) 44 (UInt64 × Pubkey) Unit where
  targets := fun _ => Note.record
  specs := [(Note.record, { writable := true, minSize := 8 }), (Note.owner, { signer := true })]
  errAlias := Err.invalidAccountData
  read := do
    check ((← ixLen) == 44) Err.invalidInstructionData
    check ((← argByteAt 1) == 7) Err.invalidInstructionData
    let amount ← arg 4
    let who ← DslPubkeyQuery.argPubkey 12
    Query.pure (amount, who)
  compute := fun _ _ => Pure.pure ()
  fields := fun _ (amount, who) _ _ => Writes.put 0 (amount ^^^ who.w3) Writes.nil
  event := fun _ slot _ => ⟨1, slot, 0, 0, 0⟩

theorem named_is_numbered : named = numbered := rfl

def namedEntry (input : Ptr) : SolanaM Unit := dsl_entry named getClockSlot Err.invalidAccountData input
def numberedEntry (input : Ptr) : SolanaM Unit := dsl_entry numbered getClockSlot Err.invalidAccountData input

run_meta do
  let env ← Lean.getEnv
  let .ok a := LeanSVM.Compiler.compileEntrypointCertifiedStrict env ``namedEntry
    | throwError "the entry with names does not certify"
  let .ok b := LeanSVM.Compiler.compileEntrypointCertifiedStrict env ``numberedEntry
    | throwError "the entry with numbers does not certify"
  unless a.lowerValid && a.heapBytes == 0 do throwError "{a.lowerValid} {a.heapBytes}"
  unless a.elfBytes == b.elfBytes do throwError "names and numbers give different programs"

/-! ### `svm_call` -/

structure Mark where
  slot : UInt64

def Mark.readBytes (data : ByteArray) : Mark := ⟨byteArrayReadU64 data 0⟩

svm_call Call accounts Note entry namedEntry opcode 1 arguments NoteArgs records record : Mark passed others : Mark

example (d : Call) : d.kind = byteArrayRead d.ix 1 := rfl
example (d : Call) : d.amount = byteArrayReadU64 d.ix 4 := rfl
example (d : Call) : d.who = byteArrayReadPubkey d.ix 12 := rfl
example (d : Call) : List (AttemptAccount Mark) := d.record :: d.others

-- With a binder.
svm_call Either (op : UInt8) accounts Note entry namedEntry opcode op arguments NoteArgs

example (op : UInt8) (d : Either op) : d.amount = byteArrayReadU64 d.ix 4 := rfl

/-! ### What is refused -/

/-- error: arguments: there are two fields `a` -/
#guard_msgs in
arguments Twice := a : u64, b : u8, a : u64

/-- error: arguments: the name `size` is reserved -/
#guard_msgs in
arguments Reserved := size : u64

/-- error: arguments: the name `a.b` must be a simple identifier -/
#guard_msgs in
arguments Dotted := a.b : u64

/-- error: arguments: a field is a `u8`, a `u64` or a `pubkey`, not `u16` -/
#guard_msgs in
arguments Narrow := a : u16

/-- error: arguments: byte 0 is the opcode, so no field starts there -/
#guard_msgs in
arguments OnOpcode := a : u8 @ 0

/-- error: arguments: `b` takes bytes 5 to 12, and `a` takes 1 to 8 -/
#guard_msgs in
arguments Overlap := a : u64, b : u64 @ 5

/-- error: arguments: `a` ends at byte 10248, and instruction data has at most 10240 -/
#guard_msgs in
arguments TooFar := a : u64 @ 10240

-- None of these declared anything.
open Lean in
run_meta do
  for n in [`Twice, `Reserved, `Dotted, `Narrow, `OnOpcode, `Overlap, `TooFar] do
    if (← getEnv).contains (`LeanSVM.Verify.ArgumentsTest ++ n ++ `size) then throwError "{n} was declared"

/--
error: could not synthesize default value for parameter 'fit' using tactics
---
error: Tactic `decide` proved that the proposition
  12 ≤ 11
is false
-/
#guard_msgs in
example : Query ι 11 UInt64 := NoteArgs.amount

/-- error: svm_call: no `arguments Nothing` declaration, or more than one: [] -/
#guard_msgs in
svm_call Lost accounts Note entry namedEntry opcode 1 arguments Nothing

arguments OwnerArgs := owner : pubkey
/-- error: svm_call: `owner` is an argument and also names accounts; rename one of them -/
#guard_msgs in
svm_call Same accounts Note entry namedEntry opcode 1 arguments OwnerArgs

arguments OthersArgs := others : u8
/-- error: svm_call: `others` is an argument and also names accounts; rename one of them -/
#guard_msgs in
svm_call SameRest accounts Note entry namedEntry opcode 1 arguments OthersArgs passed others : Mark

arguments IxArgs := ix : u8
/-- error: svm_call: an argument cannot be called `ix` -/
#guard_msgs in
svm_call Taken accounts Note entry namedEntry opcode 1 arguments IxArgs

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.ArgumentsTest."

end LeanSVM.Verify.ArgumentsTest
