/-
  Examples.ModelGaps
  Programs on which the runtime model and Solana disagreed (lean-svm#181, #182, #194, #234).
  `svm-runner/tests/model_gaps.rs` runs them on LiteSVM; the `#guard`s below run the same programs in
  the model.
-/
import LeanSVM
import LeanSVM.Verify.CalleeLink
import LeanSVM.Verify.Harness

open LeanSVM

namespace Examples.ModelGaps

/-! ### #182: a slice with a null pointer and a non-zero length -/

/-- One slice `(0, 4)`, given to the hash syscall `hash`; the digest goes to the data of the account. -/
@[always_inline, inline] private def hashSliceAtNull (hash : Ptr → UInt64 → Ptr → SolanaM UInt64)
    (input : Ptr) : SolanaM Unit := do
  let (account, _, _) ← Input.parse1 input
  let dlen ← AccountView.dataLen account
  SolanaM.require (dlen >= 32) Err.invalidAccountData
  let desc ← stackAlloc 16
  storeU64 desc 0 0
  storeU64 desc 8 4
  let rc ← hash desc 1 (AccountView.dataPtr account)
  SolanaM.require (rc == 0) Err.invalidArgument

def sha256Null (input : Ptr) : SolanaM Unit := hashSliceAtNull sha256 input
def keccak256Null (input : Ptr) : SolanaM Unit := hashSliceAtNull keccak256 input
def blake3Null (input : Ptr) : SolanaM Unit := hashSliceAtNull blake3 input

/-! ### #181: `InitializeAccount3` on an account below the rent minimum -/

/-- Accounts: new token account, mint, token program, authority. -/
def initToken (input : Ptr) : SolanaM Unit := do
  let (account, mint, token, authority, _, _) ← Input.parse4 input
  CPI.tokenInitializeAccount3 token account mint (AccountView.keyPtr authority)

/-! ### The model on these programs -/

open LeanSVM.Verify LeanSVM.Verify.Harness

private def program : Pubkey := testPubkey 9
private def calleeId : Pubkey := testPubkey 8

private def hashTx : HarnessTx :=
  { programId := program
    accounts := [ { key := testPubkey 1, owner := program, data := bytesOfList (List.replicate 32 0),
                    isWritable := true } ] }

#guard !hashTx.succeeds sha256Null
#guard !hashTx.succeeds keccak256Null
#guard !hashTx.succeeds blake3Null

private def initTx (lamports : UInt64) : HarnessTx :=
  let mintData := (List.replicate 45 (0 : UInt8)) ++ [1] ++ List.replicate 36 0
  { programId := program
    accounts :=
      [ { key := testPubkey 1, owner := splTokenProgId, lamports := lamports,
          data := bytesOfList (List.replicate 165 0), isWritable := true },
        { key := testPubkey 2, owner := splTokenProgId, lamports := 1000000000, data := bytesOfList mintData },
        { key := splTokenProgId, executable := true },
        { key := testPubkey 3 } ] }

#guard (initTx 1000000000).succeeds initToken
#guard !(initTx 1000).succeeds initToken
-- #194: the default rent of a 165-byte account is mainnet's.
#guard rentExemptMinBalance {} 165 == 754475
#guard (initTx 754475).succeeds initToken
#guard !(initTx 754474).succeeds initToken

end Examples.ModelGaps
