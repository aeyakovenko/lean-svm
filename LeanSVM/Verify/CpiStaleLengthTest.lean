/-
# A call with a stale data length is refused

A program fills in a `SolAccountInfo`, changes the length of the account, and calls with the old
information. For an account of the calling program the VM lets this call SUCCEED: the callee sees the
length in the information and the caller keeps the length it set (LiteSVM). The model's writeback from a
linked callee would set the caller's length back, so the model refuses the call.
-/
import LeanSVM.CPI
import LeanSVM.Verify.CalleeLink

set_option autoImplicit false

namespace LeanSVM.Verify.CpiStaleLengthTest

open LeanSVM LeanSVM.Verify

/-- Accounts `[own, program]`, data `[newLen u64]`: describe `own` for a call, set its length to
`newLen`, then call without describing it again. -/
def resizeThenCall (input : Ptr) : SolanaM Unit := do
  let num ← Input.numAccounts input
  SolanaM.require (num >= 2) Err.notEnoughAccountKeys
  let own := Input.firstAccount input
  let prog ← AccountView.nextCursor own
  let after ← Input.skipAccounts prog (num - 1)
  let ixLen ← rawLoadU64 after
  SolanaM.require (ixLen >= 8) Err.invalidInstructionData
  let newLen ← loadU64 (after + 8) 0
  let sc ← stackAlloc 256
  CPI.writeMeta sc own 1 0
  CPI.writeAccountInfo (sc + 16) own
  storeU64 own ABI.accDataLenOffset newLen
  storeU64 (sc + 112) 0 0
  storeU64 (sc + 112) 8 0
  CPI.writeInstruction (sc + 72) (AccountView.keyPtr prog) sc 1 (sc + 112) 16
  let rc ← sysInvokeSignedC (sc + 72) (sc + 16) 1 0 0
  SolanaM.require (rc == 0) rc

def pid : Pubkey := ⟨10, 0, 0, 0⟩
def ownKey : Pubkey := ⟨1, 0, 0, 0⟩
def calleeKey : Pubkey := ⟨3, 0, 0, 0⟩

def chain (len : Nat) : Chain where
  accts := fun k =>
    let mk (key : Pubkey) (data : ByteArray) (ex : Bool) : ChainAcct :=
      { key := key, owner := pid, lamports := 10000000, data := data, executable := ex }
    [mk ownKey ⟨Array.replicate len 0xAA⟩ false, mk calleeKey ByteArray.empty true].find?
      (fun a => decide (a.key = k))
  keysConsistent := fun _ _ h => of_decide_eq_true (List.find?_some h :)

/-- Length of `own` after a successful run, or the error. -/
def lengthAfter (before new : Nat) (linked : Bool) : Except UInt64 UInt64 :=
  let metas : List TxAccMeta := [⟨ownKey, true⟩, ⟨calleeKey, false⟩]
  let ix : ByteArray := ⟨(Array.range 8).map fun i => (UInt64.ofNat new >>> UInt64.ofNat (8 * i)).toUInt8⟩
  let base : SvmState := { serializeTx (chain before) metas [] ix pid with cpiHandler := fun mem _ => (0, mem) }
  let s := if linked then withCalleeLinkedCpi base calleeKey (pure 0) else base
  match resizeThenCall ACC_MEM_LO s with
  | .ok () post =>
    .ok (post.readU64 (accPtr ACC_MEM_LO (txAccSpecs (chain before) metas []) 0 + ABI.accDataLenOffset))
  | .err code _ => .error code

#guard lengthAfter 16 16 false matches .ok 16
#guard lengthAfter 16 16 true matches .ok 16
#guard lengthAfter 32 16 false matches .error 1
#guard lengthAfter 16 32 false matches .error 1
#guard lengthAfter 32 16 true matches .error 1
#guard lengthAfter 16 32 true matches .error 1

end LeanSVM.Verify.CpiStaleLengthTest
