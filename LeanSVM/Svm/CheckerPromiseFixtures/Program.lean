import LeanSVM.Svm.CheckerPromiseFixtures.Impl
import LeanSVM.Verify.DispatchRows
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.HandlerForm

/-!
# LeanSVM.Svm.CheckerPromiseFixtures.Program

Deployed program of the fixture: the first data byte chooses the instruction. `stamp` writes the slot into a record
and takes no extra accounts. `pay` writes it too and moves an amount out of a vault that the program signs for.
-/

set_option autoImplicit false

namespace LeanSVM.Svm.CheckerPromiseFixtures.Program

open LeanSVM LeanSVM.Verify LeanSVM.Verify.CheckedDispatch LeanSVM.Verify.DslGenericEntry
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Svm.CheckerPromiseFixtures.Impl

@[inline] def stamp (now : UInt64) : Handler 1 (Fin Stamp.count) 1 Unit Unit where
  targets := fun _ => Stamp.record
  specs := [(Stamp.owner, { signer := true }),
    (Stamp.record, { writable := true, owner := .program, minSize := 8 })]
  errAlias := Err.invalidAccountData
  read := Pure.pure ()
  compute := fun _ _ => Pure.pure ()
  fields := fun _ _ _ _ => Writes.put 0 now Writes.nil
  event := fun _ slot _ => ⟨1, slot, 0, 0, 0⟩

def payOut : SplTransferCall (Fin Pay.count) UInt64 Unit :=
  { tokProg := Pay.tokProg, src := Pay.vault, mint := Pay.mint, dst := Pay.receiver,
    auth := .pda Pay.authority 0x746c7576 Pay.mint (fun _ => 254), amount := fun a _ => a, decimals := fun _ => 6,
    programs := .classic }

@[inline] def pay (now : UInt64) : Handler 1 (Fin Pay.count) PayArgs.len UInt64 Unit where
  targets := fun _ => Pay.record
  specs := [(Pay.owner, { signer := true }),
    (Pay.record, { writable := true, owner := .program, minSize := 8 })]
  errAlias := Err.invalidAccountData
  read := PayArgs.arg.amount
  compute := fun _ _ => Pure.pure ()
  fields := fun _ _ _ _ => Writes.put 0 now Writes.nil
  event := fun a slot _ => ⟨2, a, slot, 0, 0⟩
  after := fun a _ b p => if a != 0 then payOut.run a b p else Pure.pure ()

def stampEntry (input : Ptr) : SolanaM Unit := dsl_entry exactly stamp getClockSlot Err.invalidAccountData input

def payEntry (input : Ptr) : SolanaM Unit := dsl_entry pay getClockSlot Err.invalidAccountData input

def rows : OpcodeRows := [(0, stampEntry), (1, payEntry)]

def entry (input : Ptr) : SolanaM Unit := unroll_entry (dispatchRows rows Err.invalidInstructionData input)

end LeanSVM.Svm.CheckerPromiseFixtures.Program
