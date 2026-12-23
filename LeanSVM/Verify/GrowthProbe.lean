import LeanSVM.CPI
import LeanSVM.Verify.CalleeLink
set_option autoImplicit false
namespace LeanSVM.Verify.GrowthProbe
open LeanSVM LeanSVM.Verify

def growTwice (input : Ptr) : SolanaM Unit := do
  let num ← Input.numAccounts input
  SolanaM.require (num >= 2) Err.notEnoughAccountKeys
  let own := Input.firstAccount input
  let prog ← AccountView.nextCursor own
  let sc ← stackAlloc 256
  CPI.writeMeta sc own 1 0
  CPI.writeAccountInfo (sc + 16) own
  storeU64 (sc + 112) 0 0
  CPI.writeInstruction (sc + 72) (AccountView.keyPtr prog) sc 1 (sc + 112) 8
  let rc ← sysInvokeSignedC (sc + 72) (sc + 16) 1 0 0
  SolanaM.require (rc == 0) rc
  let rc ← sysInvokeSignedC (sc + 72) (sc + 16) 1 0 0
  SolanaM.require (rc == 0) rc

def pid : Pubkey := ⟨10, 0, 0, 0⟩
def ownKey : Pubkey := ⟨1, 0, 0, 0⟩
def calleeKey : Pubkey := ⟨3, 0, 0, 0⟩

def chain : Chain where
  accts := fun k =>
    [({ key := ownKey, owner := calleeKey, lamports := 10000000, data := ⟨Array.replicate 16 0⟩, executable := false } : ChainAcct),
     { key := calleeKey, owner := pid, lamports := 10000000, data := ByteArray.empty, executable := true }].find?
      (fun a => decide (a.key = k))
  keysConsistent := fun _ _ h => of_decide_eq_true (List.find?_some h :)

/-- Grow by 10240; on the second call also write 10272 bytes past the data: the next account's key. -/
def callee (mem : UInt64 → UInt8) (inv : CpiInvocation) : UInt64 × (UInt64 → UInt8) :=
  match inv.infos with
  | [i] =>
    let len := memReadU64 mem (i.infoPtr + 16)
    let m := memWriteU64 (memWriteU64 mem (i.infoPtr + 16) (len + 10240)) (i.lamportsPtr + 8) (len + 10240)
    (0, if len > 16 then memWriteU64 m (i.dataPtr + 10272) 0x4141414141414141 else m)
  | _ => (1, mem)

def result : Except UInt64 (UInt64 × UInt64) :=
  let metas : List TxAccMeta := [⟨ownKey, true⟩, ⟨calleeKey, false⟩]
  let s : SvmState := { serializeTx chain metas [] ByteArray.empty pid with cpiHandler := callee }
  match growTwice ACC_MEM_LO s with
  | .ok () post =>
    let specs := txAccSpecs chain metas []
    .ok (post.readU64 (accPtr ACC_MEM_LO specs 0 + ABI.accDataLenOffset),
      post.readU64 (accPtr ACC_MEM_LO specs 1 + ABI.accKeyOffset))
  | .err code _ => .error code

#eval match result with | .ok p => s!"ok len={p.1} nextKeyWord={p.2}" | .error e => s!"err {e}"

end LeanSVM.Verify.GrowthProbe
