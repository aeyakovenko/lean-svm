import LeanSVM.Program
import LeanSVM.Verify.CreateHandlerForm
import LeanSVM.Verify.TypedRecordForm

/-!
# LeanSVM.Svm.CheckerCreateFixtures.Impl

A small program for `CheckerCreateTest`: a person signs a guest book once. The book counts its guests, and the entry of
each guest is a new account at the address of the book and the guest. `Program` holds the entry point.
-/

set_option autoImplicit false

namespace LeanSVM.Svm.CheckerCreateFixtures.Impl

open LeanSVM LeanSVM.Verify LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.DslPdaExt LeanSVM.Verify.Query

accounts Sign := book, entry, guest, sys

svm_struct Book marker "BOOK" where
  | guests : u64

svm_struct GuestEntry marker "GUST" where
  | bump : u8 @ 4
  | none1 : u8 @ 5
  | none2 : u16 @ 6
  | number : u64 @ 8
  | slot : u64 @ 16

/-- The entry that `guest` pays for. Its number is the new count of the book. It keeps the bump
of its address, as an account that signs later must. -/
@[inline] def guestEntry : CreateCall (Fin Sign.count) UInt64 UInt64 where
  address := { tag := 0x74736575, seed1 := .account Sign.book, seed2 := .account Sign.guest, account := Sign.entry }
  payer := Sign.guest
  system := Sign.sys
  size := GuestEntry.size
  contents := fun _ slot number bump => GuestEntry.init { bump, none1 := 0, none2 := 0, number, slot }

/-- Count the guest. Then the entry point creates `guestEntry`. -/
@[inline] def sign (_now : UInt64) : Handler 1 (Fin Sign.count) 1 UInt64 UInt64 where
  targets := fun _ => Sign.book
  specs := [(Sign.book, Book.account { writable := true })]
  errAlias := Err.invalidAccountData
  read := Book.q.guests Sign.book
  compute := fun guests _ => .add guests 1
  fields := fun _ _ _ number => Book.set [.guests number]
  event := fun _ slot number => ⟨1, slot, number, 0, 0⟩

end LeanSVM.Svm.CheckerCreateFixtures.Impl
