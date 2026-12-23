import LeanSVM.Verify.Transaction

/-!
# LeanSVM.Svm.CheckerPosFixtures.DeployedCounter

A deployed counter program for `CheckerTxTest`, passed in `extraAllowed` to the audit. Its one instruction
adds 1 to the 8-byte account it is given, if the program owns it.
-/

set_option autoImplicit false

namespace LeanSVM.Svm.CheckerPosFixtures.DeployedCounter

open LeanSVM LeanSVM.Verify

def programId : Pubkey := ⟨1, 0, 0, 0⟩

def entry (input : Ptr) : SolanaM Unit := fun s =>
  let r : Ptr := input + 8
  if s.readU64 input = 1 && s.readU8 (r + ABI.accIsWritableOffset) != 0 &&
      readPubkey s (AccountView.ownerPtr r) == programId && s.readU64 (r + ABI.accDataLenOffset) == 8 &&
      decide (s.readU64 (AccountView.dataPtr r) < 0xFFFFFFFFFFFFFFFF) then
    .ok () (s.writeU64 (AccountView.dataPtr r) (s.readU64 (AccountView.dataPtr r) + 1))
  else .err 1 s

def deployment : Deployment := Deployment.anyone programId entry (fun _ => False) (fun _ => False)

end LeanSVM.Svm.CheckerPosFixtures.DeployedCounter
