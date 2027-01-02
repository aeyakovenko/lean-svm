/-
  Examples.AccountPointers
  The pointers that follow the program id in the input (SIMD-0449): one address per instruction account.
  `svm-runner/tests/account_pointers.rs` runs this program on LiteSVM. The `#guard`s below run it in the model.
-/
import LeanSVM
import LeanSVM.Verify.Harness

open LeanSVM

namespace Examples.AccountPointers

/-- Accounts: `a`, `b`, `a` again. Checks that the pointers are the parsed addresses of `a`, `b` and again
    `a` (not of the third entry), and writes into `b` what it reads through them: `a`'s data length, then
    the first word of `a`'s and of `b`'s key. Nothing behind the third pointer is read. -/
def reportThroughPointers (input : Ptr) : SolanaM Unit := do
  let (a, b, _, _, programId) ← Input.parse3 input
  let table := (programId + 39) &&& ABI.align8Mask
  let pa ← rawLoadU64 table
  let pb ← rawLoadU64 (table + 8)
  let again ← rawLoadU64 (table + 16)
  SolanaM.require (pa == a && pb == b && again == a) Err.invalidArgument
  let len ← rawLoadU64 (again + ABI.accDataLenOffset)
  let keyA ← rawLoadU64 (again + ABI.accKeyOffset)
  let keyB ← rawLoadU64 (pb + ABI.accKeyOffset)
  rawStoreU64 (AccountView.dataPtr b) len
  rawStoreU64 (AccountView.dataPtr b + 8) keyA
  rawStoreU64 (AccountView.dataPtr b + 16) keyB

/-! ### The model on this program -/

open LeanSVM.Verify LeanSVM.Verify.Harness

private def program : Pubkey := testPubkey 9

private def zeros (n : Nat) : ByteArray := bytesOfList (List.replicate n 0)

private def tx (aLen ixLen : Nat) : HarnessTx :=
  let a : HarnessAcc := { key := testPubkey 1, owner := program, data := zeros aLen, isWritable := true }
  { programId := program
    accounts := [ a, { key := testPubkey 2, owner := program, data := zeros 27, isWritable := true }, a ]
    ixData := zeros ixLen }

-- Every padding between the program id and the pointers. `a` without data and with a length that needs padding.
#guard [0, 8, 13].all fun aLen => (List.range 9).all fun ixLen =>
  match (tx aLen ixLen).run reportThroughPointers with
  | .ok () s =>
    let b := accPtrAt (tx aLen ixLen) 1
    readAccDataU64 s b == UInt64.ofNat aLen && readAccDataU64 s b 8 == 1 && readAccDataU64 s b 16 == 2
  | .err _ _ => false

end Examples.AccountPointers
