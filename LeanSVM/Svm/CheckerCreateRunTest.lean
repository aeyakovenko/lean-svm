import LeanSVM.Verify.AgaveTxn
import LeanSVM.Svm.CheckerCreateFixtures.Program

/-!
# LeanSVM.Svm.CheckerCreateRunTest

The program of `CheckerCreateFixtures` run on whole transactions, with the runtime's account checks before each call
and at the end (`lean-svm#140`). Only the guest signs. The entry holds its bump, 254, at byte 4.
`svm-runner/tests/create_account.rs` runs the program in LiteSVM.
-/

set_option autoImplicit false

namespace LeanSVM.Svm.CheckerCreateRunTest

open LeanSVM LeanSVM.Verify LeanSVM.Svm.CheckerCreateFixtures

def programId : Pubkey := ⟨1, 0, 0, 0⟩
def book : Pubkey := ⟨13, 0, 0, 0⟩
def guest : Pubkey := ⟨3, 0, 0, 0⟩
/-- The address for `book` and `guest`. -/
def entry : Pubkey := ⟨6312196876768080766, 5797988176553145926, 15899305078125203734, 8611930836768900398⟩
def elsewhere : Pubkey := ⟨12, 0, 0, 0⟩

/-- A book with 4 guests, what the guest has, and what somebody sent to the address of the entry before. -/
def holdings (has sent : UInt64) : List ChainAcct :=
  [{ key := book, owner := programId, lamports := 1,
     data := ⟨#[0x42, 0x4F, 0x4F, 0x4B, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0]⟩ },
   { key := entry, owner := systemProgId, lamports := sent, data := ByteArray.empty },
   { key := guest, owner := systemProgId, lamports := has, data := ByteArray.empty }]

def chain (has sent : UInt64) : Chain :=
  { slot := 100
    rent := { lamportsPerByteYear := 3480, exemptionThresholdBits := 0x4000000000000000 }
    accts := fun k => (holdings has sent).find? (·.key == k)
    keysConsistent := fun k a found => by
      have := List.find?_some found
      exact beq_iff_eq.mp this }

def sign (c : Chain) (target : Pubkey) : Chain × Bool :=
  executeAgaveTxnWithStatus c programId Program.entry
    [⟨book, true⟩, ⟨target, true⟩, ⟨guest, true⟩, ⟨systemProgId, false⟩] [guest] ⟨#[0]⟩

/-- Did it succeed? Then the number of guests, what the guest has, and the entry: owned by the program, lamports,
number and slot. -/
def outcome (run : Chain × Bool) : Bool × UInt64 × UInt64 × Bool × UInt64 × UInt64 × UInt64 :=
  let made := run.1.acctOrEmpty entry
  (run.2, byteArrayReadU64 (run.1.acctOrEmpty book).data 8, (run.1.acctOrEmpty guest).lamports,
    made.owner == programId && made.data.size == 24 && byteArrayRead made.data 4 == 254,
    made.lamports, byteArrayReadU64 made.data 8,
    byteArrayReadU64 made.data 16)

/-- **Kernel witness.** The rent for 24 bytes is 1057920 lamports on this chain, and 5 were there already. -/
theorem signs : outcome (sign (chain 10000000 5) entry) =
    (true, 5, 10000000 - 1057915, true, 1057920, 5, 100) := by
  decide +kernel

/-- **Kernel witness.** Another address is refused, and nothing changes. -/
theorem elsewhere_refused : outcome (sign (chain 10000000 5) elsewhere) = (false, 4, 10000000, false, 5, 0, 0) := by
  decide +kernel

-- The guest pays all of it, nothing if enough is there already, and can spend everything.
#guard outcome (sign (chain 10000000 0) entry) == (true, 5, 10000000 - 1057920, true, 1057920, 5, 100)
#guard outcome (sign (chain 10000000 2000000) entry) == (true, 5, 10000000, true, 2000000, 5, 100)
#guard outcome (sign (chain 1057920 0) entry) == (true, 5, 0, true, 1057920, 5, 100)
-- One lamport too few. Then a second signature.
#guard outcome (sign (chain 1057919 0) entry) == (false, 4, 1057919, false, 0, 0, 0)
#guard (sign (sign (chain 10000000 0) entry).1 entry).2 == false

end LeanSVM.Svm.CheckerCreateRunTest
