import LeanSVM.MappedRead
import LeanSVM.Input
import LeanSVM.Verify.Harness
import LeanSVM.Verify.CalleeLink
import LeanSVM.Svm.ChainCallee

/-! The two program bodies and harness transaction from SolanaPerc's #304.
    A transaction alone does not determine the program's read-only bytes. -/
set_option autoImplicit false
open LeanSVM LeanSVM.Verify.Harness LeanSVM.Svm
open LeanSVM.Verify hiding sha256
namespace Issue304.Source


/-- Hash one slice (address 0, length 4) into the account. -/
@[always_inline, inline] def body (input : Ptr) : SolanaM Unit := do
  let (account, _, _) ← Input.parse1 input
  let dlen ← AccountView.dataLen account
  SolanaM.require (dlen >= 32) Err.invalidAccountData
  let desc ← stackAlloc 16
  storeU64 desc 0 0
  storeU64 desc 8 4
  let rc ← sha256 desc 1 (AccountView.dataPtr account)
  SolanaM.require (rc == 0) Err.invalidArgument

def plain (input : Ptr) : SolanaM Unit := body input

def withLog (input : Ptr) : SolanaM Unit := do
  log "hello"
  body input

def tx : HarnessTx :=
  { programId := testPubkey 9
    accounts := [ { key := testPubkey 1, owner := testPubkey 9, isWritable := true,
                    data := bytesOfList (List.replicate 32 0) } ] }


def image (tx : HarnessTx) (pool : ByteArray) : SvmState :=
  serializeTxWithRodata (if pool.size == 0 then 0 else 8) pool tx.toChain tx.toMetas
    tx.toSigners tx.ixData tx.programId tx.cpiHandler STACK_MEM_HI

def pair (logged : Bool) : Bool :=
  let pool := if logged then "hello".toUTF8 else ByteArray.empty
  let s := image tx pool
  let check := fun (t : SvmState) (data : List UInt8) =>
    let acc := accPtrAt tx 0
    t.roMapped == s.roMapped && t.callerProgramId == s.callerProgramId &&
    t.returnData.isEmpty && t.logs == (if logged then ["hello"] else []) &&
    readAccLamports t acc == 0 && readAccOwner t acc == tx.programId &&
    (readAccDataBytes t acc).data.toList == data
  match (if logged then withLog else plain) ACC_MEM_LO s with
  | .err e t => !logged && e == Err.invalidArgument && check t (List.replicate 32 0)
  | .ok () t => logged && check t (Sha256.hash [0,0,0,0])

#guard pair false
#guard pair true
#guard !tx.succeeds plain && !tx.succeeds withLog

private def reads (s : SvmState) (n : UInt64) (expected : Option (List UInt8)) : Bool :=
  let t := (s.writeU64 ACC_MEM_LO 0).writeU64 (ACC_MEM_LO + 8) n
  let out := ACC_MEM_LO + 32
  let hashOk := fun (f : UInt64 → UInt64 → UInt64 → SolanaM UInt64) (hash : List UInt8 → List UInt8) =>
    let refused := match f ACC_MEM_LO 1 0 t with
      | .err e _ => e == Err.invalidArgument
      | _ => false
    refused && match f ACC_MEM_LO 1 out t, expected with
      | .ok 0 u, some bs => u.readBytes out 32 == hash bs
      | .err e u, none => e == Err.invalidArgument && u.readBytes out 32 == t.readBytes out 32
      | _, _ => false
  let retOk := match sysSetReturnData 0 n t, expected with
    | .ok () u, some bs => u.returnData == bs && u.returnDataProgramId == t.callerProgramId
    | .err e u, none => e == Err.invalidInstructionData && u.returnData == t.returnData
    | _, _ => false
  retOk && hashOk sysSha256 Sha256.hash && hashOk sysKeccak256 Keccak256.hash &&
    hashOk sysBlake3 Blake3.hash

private def bounds (payload size : Nat) : Bool :=
  let s := image tx (ByteArray.mk (Array.replicate payload 42))
  let bytes := List.replicate 8 0 ++ List.replicate payload 42 ++ List.replicate (size-8-payload) 0
  s.roMapped == size && reads s 0 (some []) && reads s size.toUInt64 (some bytes) &&
    reads s (size+1).toUInt64 none
#guard bounds 1 16
#guard bounds 7 16
#guard bounds 8 16
#guard bounds 9 24
#guard reads tx.build.1 0 (some []) && reads tx.build.1 1 none
#guard match sysSetReturnData 0 1025 (image tx (ByteArray.mk (Array.replicate 1025 1))) with
  | .err e t => e == Err.invalidInstructionData && t.roMapped > 1025
  | _ => false

namespace Linked
def caller := testPubkey 7
def callee := testPubkey 9
def tx : HarnessTx :=
  { programId := caller
    accounts := [{key := callee, executable := true},
      {key := testPubkey 1, owner := callee, isWritable := true, lamports := 1000,
       data := bytesOfList (List.replicate 32 0)}] }

def call : SolanaM UInt64 := do
  let (prog, acc, _, _) ← Input.parseStrict2 ACC_MEM_LO
  let buf ← stackAlloc 128
  CPI.writeMeta buf acc 1 0
  CPI.writeAccountInfo (buf + 16) acc
  CPI.writeInstruction (buf + 72) (AccountView.keyPtr prog) buf 1 (buf + 112) 0
  sysInvokeSignedC (buf + 72) (buf + 16) 1 0 0


private def linked (logged : Bool) : SolanaM UInt64 := fun cs =>
  let s := serializeCalleeWithRodata (if logged then 8 else 0)
    (if logged then "hello".toUTF8 else ByteArray.empty) cs
  match (if logged then withLog else plain) ACC_MEM_LO s with
  | .ok () t => .ok 0 t
  | .err e t => .err e t

private def isolated (hasCaller hasCallee : Bool) : Bool :=
  let s := image tx (if hasCaller then "ABC".toUTF8 else ByteArray.empty)
  let state := withCalleeLinkedCpi s callee (linked hasCallee)
  let check := fun (rc : UInt64) (t : SvmState) =>
    let restored := match sysSetReturnData 0 12 t with
      | .ok () u => hasCaller && u.returnData == List.replicate 8 0 ++ [65,66,67,0]
      | .err e _ => !hasCaller && e == Err.invalidInstructionData
    (rc == 0) == hasCallee && t.callerProgramId == pubkeyToBytes caller &&
      t.roMapped == s.roMapped && restored &&
      (readAccDataBytes t (accPtrAt tx 1)).data.toList ==
        (if hasCallee then Sha256.hash [0,0,0,0] else List.replicate 32 0)
  match call state with
  | .err e t => !hasCallee && e == 1 && check e t
  | .ok rc t => hasCallee && check rc t

#guard isolated true false
#guard isolated false true
#guard isolated true true
end Linked
end Issue304.Source
