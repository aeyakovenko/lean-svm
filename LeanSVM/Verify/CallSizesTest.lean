import LeanSVM.Verify.DslBoundCpiExt

/-!
# The computed stack sizes of a declared call (`lean-svm#245`)

`reserve` is `40 + 72 * (accounts + the `passed` maximum)` and `ixReserve` the length of the data rounded up to 8,
whatever values the instruction has. A number of accounts or a length that depends on a value is an error.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.CallSizesTest

open LeanSVM LeanSVM.Verify.DslBoundCpiExt

def two : BoundEntries (Fin 4) := BoundEntries.cons 1 false true (BoundEntries.cons 2 true false BoundEntries.nil)

/-- A byte and an amount, 9 bytes, and two accounts. -/
def pay : BoundCpiSpecExt (Fin 4) UInt64 Unit :=
  .unsigned (.account 3) 3 (fun amount _ _ => IxBytes.u8 7 (IxBytes.u64 amount IxBytes.nil)) (fun _ _ _ => two)

example : pay.reserve = 184 ∧ pay.ixReserve = 16 := ⟨rfl, rfl⟩

/-- A byte takes 8, and up to 8 further accounts take their rows too. -/
def handOn : BoundCpiSpecExt (Fin 4) UInt64 Unit :=
  .unsigned (.account 3) 3 (fun _ _ _ => IxBytes.u8 7 IxBytes.nil) (fun _ _ _ => two) (passed := some 8)

example : handOn.reserve = 760 ∧ handOn.ixReserve = 8 := ⟨rfl, rfl⟩

/-- One of the accounts is chosen by a value: the number of them is still 1. -/
def chosen : BoundCpiSpecExt (Fin 4) UInt64 Unit :=
  .unsigned (.account 3) 3 (fun _ _ _ => IxBytes.u8 7 IxBytes.nil)
    (fun amount _ _ => BoundEntries.cons (if amount = 0 then 1 else 2) true false BoundEntries.nil)

example : chosen.reserve = 112 := rfl

/-- error: call_sizes: the length of the data of this call depends on a value -/
#guard_msgs (substring := true) in
def longer : BoundCpiSpecExt (Fin 4) UInt64 Unit :=
  .unsigned (.account 3) 3
    (fun amount _ _ => if amount = 0 then IxBytes.u8 7 IxBytes.nil else IxBytes.u64 amount IxBytes.nil)
    (fun _ _ _ => two)

/-- error: call_sizes: the number of accounts of this call depends on a value -/
#guard_msgs (substring := true) in
def more : BoundCpiSpecExt (Fin 4) UInt64 Unit :=
  .unsigned (.account 3) 3 (fun _ _ _ => IxBytes.u8 7 IxBytes.nil)
    (fun amount _ _ => if amount = 0 then two else BoundEntries.nil)

end LeanSVM.Verify.CallSizesTest
