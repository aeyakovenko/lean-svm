/-
  Examples.ModelGaps
  Programs on which the runtime model and Solana disagreed (lean-svm#180, #181, #182, #194, #209, #234),
  and the clock that a callee reads (#256).
  `svm-runner/tests/model_gaps.rs` runs them on LiteSVM; the `#guard`s below run the same programs in
  the model.
-/
import LeanSVM
import LeanSVM.Verify.CalleeLink
import LeanSVM.Verify.AgaveTxn
import LeanSVM.Verify.MessageLayer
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

/-- Same slice as `sha256Null`. The string puts a read-only segment at address zero (#304). -/
def sha256NullWithLog (input : Ptr) : SolanaM Unit := do
  log "hello"
  hashSliceAtNull sha256 input

def keccak256Null (input : Ptr) : SolanaM Unit := hashSliceAtNull keccak256 input
def blake3Null (input : Ptr) : SolanaM Unit := hashSliceAtNull blake3 input

/-! ### #181: `InitializeAccount3` on an account below the rent minimum -/

/-- Accounts: new token account, mint, token program, authority. -/
def initToken (input : Ptr) : SolanaM Unit := do
  let (account, mint, token, authority, _, _) ← Input.parse4 input
  CPI.tokenInitializeAccount3 token account mint (AccountView.keyPtr authority)

/-! ### #234: a callee grows an account -/

/-- The callee: sets the length of its account to 16 and writes `0xAA` at offset 12. -/
def growCallee (input : Ptr) : SolanaM Unit := do
  let (account, _, _) ← Input.parse1 input
  rawStoreU64 (account + ABI.accDataLenOffset) 16
  storeU8 (AccountView.dataPtr account) 12 0xAA

/-- The caller: calls the callee on its account and returns the byte it then reads at offset 12.
    Accounts: the callee's account (8 bytes), the callee. -/
def growCaller (input : Ptr) : SolanaM Unit := do
  let (account, callee, _, _) ← Input.parse2 input
  let buf ← stackAlloc 128
  let metas := buf + 40
  let infos := buf + 56
  let out := buf + 112
  CPI.writeMeta metas account 1 0
  CPI.writeAccountInfo infos account
  CPI.writeInstruction buf (AccountView.keyPtr callee) metas 1 out 0
  let rc ← sysInvokeSignedC buf infos 1 0 0
  SolanaM.require (rc == 0) rc
  let byte ← loadU8 (AccountView.dataPtr account) 12
  storeU8 out 0 byte
  setReturnData out 1

/-! ### #256: a callee reads its caller's clock -/

/-- The callee: writes the slot and the unix time that it reads into its account. -/
def clockCallee (input : Ptr) : SolanaM Unit := do
  let (account, _, _) ← Input.parse1 input
  let clock ← stackAlloc 40
  let _ ← getClock clock
  storeU64 (AccountView.dataPtr account) 0 (← loadU64 clock 0)
  storeU64 (AccountView.dataPtr account) 8 (← loadU64 clock 32)

/-- The caller: calls the callee on its account and returns the 16 bytes written there, if they are the slot and the
    unix time that it reads itself. Accounts: the callee's account (16 bytes), the callee. -/
def clockCaller (input : Ptr) : SolanaM Unit := do
  let (account, callee, _, _) ← Input.parse2 input
  let buf ← stackAlloc 160
  let metas := buf + 40
  let infos := buf + 56
  let clock := buf + 112
  CPI.writeMeta metas account 1 0
  CPI.writeAccountInfo infos account
  CPI.writeInstruction buf (AccountView.keyPtr callee) metas 1 clock 0
  let rc ← sysInvokeSignedC buf infos 1 0 0
  SolanaM.require (rc == 0) rc
  let _ ← getClock clock
  let slot ← loadU64 (AccountView.dataPtr account) 0
  let time ← loadU64 (AccountView.dataPtr account) 8
  SolanaM.require (slot == (← loadU64 clock 0)) Err.invalidArgument
  SolanaM.require (time == (← loadU64 clock 32)) Err.invalidArgument
  setReturnData (AccountView.dataPtr account) 16

/-! ### #209: the growth limit counts from the length at the start of the instruction -/

/-- The callee: grows its account by `more` bytes. -/
@[always_inline, inline] private def growBy (more : UInt64) (input : Ptr) : SolanaM Unit := do
  let (account, _, _) ← Input.parse1 input
  let len ← AccountView.dataLen account
  rawStoreU64 (account + ABI.accDataLenOffset) (len + more)

def growBy10240 (input : Ptr) : SolanaM Unit := growBy 10240 input
def growBy5000 (input : Ptr) : SolanaM Unit := growBy 5000 input

/-- Calls the callee on its account twice. Accounts: the callee's account, the callee. -/
def growTwice (input : Ptr) : SolanaM Unit := do
  let (account, callee, _, _) ← Input.parse2 input
  let buf ← stackAlloc 128
  let metas := buf + 40
  let infos := buf + 56
  let out := buf + 112
  CPI.writeMeta metas account 1 0
  CPI.writeAccountInfo infos account
  CPI.writeInstruction buf (AccountView.keyPtr callee) metas 1 out 0
  let rc ← sysInvokeSignedC buf infos 1 0 0
  SolanaM.require (rc == 0) rc
  let rc ← sysInvokeSignedC buf infos 1 0 0
  SolanaM.require (rc == 0) rc

/-- A callee that does nothing. -/
def idle (_ : Ptr) : SolanaM Unit := pure ()

/-- Grows its own account by 6000 bytes, calls the callee without accounts, grows it by 6000 bytes again.
    Accounts: the program's account, the callee. -/
def growAroundCall (input : Ptr) : SolanaM Unit := do
  let (account, callee, _, _) ← Input.parse2 input
  let len ← AccountView.dataLen account
  rawStoreU64 (account + ABI.accDataLenOffset) (len + 6000)
  let buf ← stackAlloc 128
  let metas := buf + 40
  let infos := buf + 56
  let out := buf + 112
  CPI.writeInstruction buf (AccountView.keyPtr callee) metas 0 out 0
  let rc ← sysInvokeSignedC buf infos 0 0 0
  SolanaM.require (rc == 0) rc
  rawStoreU64 (account + ABI.accDataLenOffset) (len + 12000)

/-! ### #180: an account changes owner only with all data zero -/

/-- Gives its account to the System program, whatever is in it. -/
def disown (input : Ptr) : SolanaM Unit := do
  let (account, _, _) ← Input.parse1 input
  rawStoreU64 (account + ABI.accOwnerOffset) 0
  rawStoreU64 (account + ABI.accOwnerOffset + 8) 0
  rawStoreU64 (account + ABI.accOwnerOffset + 16) 0
  rawStoreU64 (account + ABI.accOwnerOffset + 24) 0

/-- Calls `disown` on its account. Accounts: the callee's account, the callee. -/
def disownByCall (input : Ptr) : SolanaM Unit := do
  let (account, callee, _, _) ← Input.parse2 input
  let buf ← stackAlloc 128
  let metas := buf + 40
  let infos := buf + 56
  let out := buf + 112
  CPI.writeMeta metas account 1 0
  CPI.writeAccountInfo infos account
  CPI.writeInstruction buf (AccountView.keyPtr callee) metas 1 out 0
  let rc ← sysInvokeSignedC buf infos 1 0 0
  SolanaM.require (rc == 0) rc

/-- Gives its account to the System program and then passes it to a callee. Accounts: the program's account, the
callee. -/
def disownThenCall (input : Ptr) : SolanaM Unit := do
  let (account, callee, _, _) ← Input.parse2 input
  disown input
  let buf ← stackAlloc 128
  let metas := buf + 40
  let infos := buf + 56
  let out := buf + 112
  CPI.writeMeta metas account 1 0
  CPI.writeAccountInfo infos account
  CPI.writeInstruction buf (AccountView.keyPtr callee) metas 1 out 0
  let rc ← sysInvokeSignedC buf infos 1 0 0
  SolanaM.require (rc == 0) rc

/-! ### #193: a callee has another program give an account away -/

/-- Has the System program assign its account to the program at `[7; 32]`. Accounts: the account, which signs, the
System program. -/
def assignAway (input : Ptr) : SolanaM Unit := do
  let (account, system, _, _) ← Input.parse2 input
  let buf ← stackAlloc 160
  let metas := buf + 40
  let infos := buf + 56
  let data := buf + 112
  storeU32 data 0 1
  storeU64 data 4 0x0707070707070707
  storeU64 data 12 0x0707070707070707
  storeU64 data 20 0x0707070707070707
  storeU64 data 28 0x0707070707070707
  CPI.writeMeta metas account 1 1
  CPI.writeAccountInfo infos account
  CPI.writeInstruction buf (AccountView.keyPtr system) metas 1 data 36
  let rc ← sysInvokeSignedC buf infos 1 0 0
  SolanaM.require (rc == 0) rc

/-- Calls `assignAway` on its account. Accounts: the account, which signs, the System program, the callee. -/
def assignByCall (input : Ptr) : SolanaM Unit := do
  let (account, system, callee, _, _) ← Input.parse3 input
  let buf ← stackAlloc 184
  let metas := buf + 40
  let infos := buf + 72
  let out := buf + 176
  CPI.writeMeta metas account 1 1
  CPI.writeMeta (metas + 16) system 0 0
  CPI.writeAccountInfo infos account
  CPI.writeAccountInfo (infos + 56) system
  CPI.writeInstruction buf (AccountView.keyPtr callee) metas 2 out 0
  let rc ← sysInvokeSignedC buf infos 2 0 0
  SolanaM.require (rc == 0) rc

/-! ### #220: a callee has another program move lamports -/

/-- Has the System program move 1000000 lamports. Accounts: the payer, which signs, the receiver, the System program. -/
def payAway (input : Ptr) : SolanaM Unit := do
  let (source, target, system, _, _) ← Input.parse3 input
  let buf ← stackAlloc 200
  let metas := buf + 40
  let infos := buf + 72
  let data := buf + 184
  storeU32 data 0 2
  storeU64 data 4 1000000
  CPI.writeMeta metas source 1 1
  CPI.writeMeta (metas + 16) target 1 0
  CPI.writeAccountInfo infos source
  CPI.writeAccountInfo (infos + 56) target
  CPI.writeInstruction buf (AccountView.keyPtr system) metas 2 data 12
  let rc ← sysInvokeSignedC buf infos 2 0 0
  SolanaM.require (rc == 0) rc

/-- Calls `payAway` on its accounts. Accounts: the payer, which signs, the receiver, the System program, the callee. -/
def payByCall (input : Ptr) : SolanaM Unit := do
  let (source, target, system, callee, _, _) ← Input.parse4 input
  let buf ← stackAlloc 264
  let metas := buf + 40
  let infos := buf + 88
  let out := buf + 256
  CPI.writeMeta metas source 1 1
  CPI.writeMeta (metas + 16) target 1 0
  CPI.writeMeta (metas + 32) system 0 0
  CPI.writeAccountInfo infos source
  CPI.writeAccountInfo (infos + 56) target
  CPI.writeAccountInfo (infos + 112) system
  CPI.writeInstruction buf (AccountView.keyPtr callee) metas 3 out 0
  let rc ← sysInvokeSignedC buf infos 3 0 0
  SolanaM.require (rc == 0) rc

/-- `payByCall`, but the call lists the receiver twice. -/
def payByCallListedTwice (input : Ptr) : SolanaM Unit := do
  let (source, target, system, callee, _, _) ← Input.parse4 input
  let buf ← stackAlloc 344
  let metas := buf + 40
  let infos := buf + 104
  let out := buf + 328
  CPI.writeMeta metas source 1 1
  CPI.writeMeta (metas + 16) target 1 0
  CPI.writeMeta (metas + 32) system 0 0
  CPI.writeMeta (metas + 48) target 1 0
  CPI.writeAccountInfo infos source
  CPI.writeAccountInfo (infos + 56) target
  CPI.writeAccountInfo (infos + 112) system
  CPI.writeAccountInfo (infos + 168) target
  CPI.writeInstruction buf (AccountView.keyPtr callee) metas 4 out 0
  let rc ← sysInvokeSignedC buf infos 4 0 0
  SolanaM.require (rc == 0) rc

/-! ### #173: the runtime's rules at a call, on an input that the caller has changed -/

/-- A callee that returns the length of its account. -/
def reportLength (input : Ptr) : SolanaM Unit := do
  let (account, _, _) ← Input.parse1 input
  let out ← stackAlloc 8
  storeU64 out 0 (← AccountView.dataLen account)
  setReturnData out 8

/-- Calls `callee` with one writable meta for `account` and `count` infos. `before` changes what is to be sent: it gets
the metas and the infos, which hold `account` twice. The meta is written without `CPI.writeMeta`, which refuses a
writable program account: these programs show what Solana does. -/
@[always_inline, inline] private def callWith (account callee : AccountView) (count : UInt64)
    (before : Ptr → Ptr → SolanaM Unit) : SolanaM Unit := do
  let buf ← stackAlloc 184
  let metas := buf + 40
  let infos := buf + 56
  let out := buf + 176
  storeU64 metas 0 (AccountView.keyPtr account)
  storeU8 metas 8 1
  storeU8 metas 9 0
  CPI.writeAccountInfo infos account
  CPI.writeAccountInfo (infos + 56) account
  CPI.writeInstruction buf (AccountView.keyPtr callee) metas 1 out 0
  before metas infos
  let rc ← sysInvokeSignedC buf infos count 0 0
  SolanaM.require (rc == 0) rc

/-- The meta of an executable account is writable. Accounts: the callee. -/
def writableExecutable (input : Ptr) : SolanaM Unit := do
  let (callee, _, _) ← Input.parse1 input
  callWith callee callee 0 fun _ _ => pure ()

/-- `writableExecutable` with the meta from the SDK, which refuses it before the call. Accounts: the callee. -/
def writableExecutableBySdk (input : Ptr) : SolanaM Unit := do
  let (callee, _, _) ← Input.parse1 input
  callWith callee callee 0 fun metas _ => CPI.writeMeta metas callee 1 0

/-- Sends `len` as the length of the account, and leaves the length word of its input alone. Accounts: the program's
account (8 bytes), the callee. -/
@[always_inline, inline] private def sendLength (len : UInt64) (input : Ptr) : SolanaM Unit := do
  let (account, callee, _, _) ← Input.parse2 input
  callWith account callee 1 fun _ infos => storeU64 infos 16 len

def sendShorter (input : Ptr) : SolanaM Unit := sendLength 4 input
def sendLonger (input : Ptr) : SolanaM Unit := sendLength 16 input

/-- `sendShorter`, and gives the account to the callee (`[8; 32]`) in the same call. -/
def sendShorterAndGive (input : Ptr) : SolanaM Unit := do
  let (account, callee, _, _) ← Input.parse2 input
  rawStoreU64 (account + ABI.accOwnerOffset) 0x0808080808080808
  rawStoreU64 (account + ABI.accOwnerOffset + 8) 0x0808080808080808
  rawStoreU64 (account + ABI.accOwnerOffset + 16) 0x0808080808080808
  rawStoreU64 (account + ABI.accOwnerOffset + 24) 0x0808080808080808
  callWith account callee 1 fun _ infos => storeU64 infos 16 4

/-- `sendShorter` with a read-only meta. -/
def sendShorterReadonly (input : Ptr) : SolanaM Unit := do
  let (account, callee, _, _) ← Input.parse2 input
  callWith account callee 1 fun metas infos => do
    storeU8 metas 8 0
    storeU64 infos 16 4

/-- Writes a new length to the info and to the input, calls, and puts the old one back. Accounts: the program's account,
the callee. -/
@[always_inline, inline] private def resizeAndCall (len : UInt64) (input : Ptr) : SolanaM Unit := do
  let (account, callee, _, _) ← Input.parse2 input
  let old ← AccountView.dataLen account
  callWith account callee 1 fun _ infos => do
    storeU64 infos 16 len
    rawStoreU64 (account + ABI.accDataLenOffset) len
  rawStoreU64 (account + ABI.accDataLenOffset) old

def raiseToLimit (input : Ptr) : SolanaM Unit := resizeAndCall 10248 input
def raiseOverLimit (input : Ptr) : SolanaM Unit := resizeAndCall 10249 input

/-- Refuses every call with code 7. -/
def refuse (_ : Ptr) : SolanaM Unit := SolanaM.require false 7

/-- Passes, beside the account that the meta names, an info of a second account that says it has `len` bytes.
Accounts: the program's account, another of its accounts (8 bytes), the callee. -/
@[always_inline, inline] private def sendBeside (len : UInt64) (input : Ptr) : SolanaM Unit := do
  let (account, other, callee, _, _) ← Input.parse3 input
  callWith account callee 2 fun _ infos => do
    CPI.writeAccountInfo (infos + 56) other
    storeU64 (infos + 56) 16 len

def limitBesideMetas (input : Ptr) : SolanaM Unit := sendBeside 10248 input
def lieBesideMetas (input : Ptr) : SolanaM Unit := sendBeside 10249 input

/-- Grows its account to 5000 bytes and passes it on. Accounts: the program's account (8 bytes), the callee. -/
def growAndPassOn (input : Ptr) : SolanaM Unit := do
  let (account, callee, _, _) ← Input.parse2 input
  rawStoreU64 (account + ABI.accDataLenOffset) 5000
  callWith account callee 1 fun _ _ => pure ()

/-- Writes another key over its account's key and names the account by it. Accounts: an account, the callee. -/
def renameKey (input : Ptr) : SolanaM Unit := do
  let (account, callee, _, _) ← Input.parse2 input
  rawStoreU64 (account + ABI.accKeyOffset) 0x0505050505050505
  callWith account callee 1 fun _ _ => pure ()

/-- Writes the second account's key over the first's, then calls with a meta that signs for it. Accounts: one that
signs, another, the callee. -/
def renameSigner (input : Ptr) : SolanaM Unit := do
  let (signer, other, callee, _, _) ← Input.parse3 input
  rawStoreU64 (signer + ABI.accKeyOffset) (← rawLoadU64 (other + ABI.accKeyOffset))
  rawStoreU64 (signer + ABI.accKeyOffset + 8) (← rawLoadU64 (other + ABI.accKeyOffset + 8))
  rawStoreU64 (signer + ABI.accKeyOffset + 16) (← rawLoadU64 (other + ABI.accKeyOffset + 16))
  rawStoreU64 (signer + ABI.accKeyOffset + 24) (← rawLoadU64 (other + ABI.accKeyOffset + 24))
  callWith signer callee 1 fun metas _ => do
    storeU8 metas 8 0
    storeU8 metas 9 1

/-- Returns whether the input says that the first account is writable. -/
def reportWritable (input : Ptr) : SolanaM Unit := do
  let (account, _, _, _) ← Input.parse2 input
  let out ← stackAlloc 8
  storeU64 out 0 0
  storeU8 out 0 (← rawLoadU8 (account + ABI.accIsWritableOffset))
  setReturnData out 1

/-- Writes over the marker of the second account and calls on the third. Accounts: any, any, an account, the callee. -/
def overwriteMarker (input : Ptr) : SolanaM Unit := do
  let (_, middle, account, callee, _, _) ← Input.parse4 input
  storeU8 middle 0 0
  callWith account callee 1 fun _ _ => pure ()

/-- Says in its input that it has one account and calls on the second. Accounts: any, an account, the callee. -/
def overwriteCount (input : Ptr) : SolanaM Unit := do
  let (_, account, callee, _, _) ← Input.parse3 input
  rawStoreU64 input 1
  callWith account callee 1 fun _ _ => pure ()

/-- Marks its account executable and calls with a read-only meta and no info for it. Accounts: an account, the
callee. -/
def markExecutable (input : Ptr) : SolanaM Unit := do
  let (account, callee, _, _) ← Input.parse2 input
  storeU8 account ABI.accIsExecutableOffset 1
  callWith account callee 0 fun metas _ => storeU8 metas 8 0

/-- Two infos with the same key; the lamports of the one at `bad` are a copy on the stack. Accounts: an account, the
callee. -/
@[always_inline, inline] private def twoInfos (bad : UInt64) (input : Ptr) : SolanaM Unit := do
  let (account, callee, _, _) ← Input.parse2 input
  let copy ← stackAlloc 16
  storeU64 copy 0 (← loadU64 (account + ABI.accLamportsOffset) 0)
  storeU64 copy 8 (← AccountView.dataLen account)
  callWith account callee 2 fun _ infos => storeU64 infos (bad * 56 + 8) copy

def trueInfoFirst (input : Ptr) : SolanaM Unit := twoInfos 1 input
def copiedInfoFirst (input : Ptr) : SolanaM Unit := twoInfos 0 input

/-! ### #267: the account info lies in the account's own data

A called program could write it there, so Solana refuses the call (`cpi.rs:917-922`), and so does the model. The compiler
refuses to produce `infoInData`, so `model_gaps.rs` runs a hand-written program (`scripts/emit_account_info.lean`). -/

/-- Calls the callee on its account, with the account info on the stack or at the start of the account's data.
`input + 96` is the data of the first account. Accounts: the program's account (at least 56 bytes), the callee. -/
@[always_inline, inline] private def callWithInfoAt (inData : Bool) (input : Ptr) : SolanaM Unit := do
  let (account, callee, _, _) ← Input.parse2 input
  let buf ← stackAlloc 128
  let metas := buf + 40
  let infos := if inData then input + 96 else buf + 56
  let out := buf + 112
  CPI.writeMeta metas account 1 0
  CPI.writeAccountInfo infos account
  CPI.writeInstruction buf (AccountView.keyPtr callee) metas 1 out 0
  let rc ← sysInvokeSignedC buf infos 1 0 0
  SolanaM.require (rc == 0) rc

def infoOnStack (input : Ptr) : SolanaM Unit := callWithInfoAt false input
def infoInData (input : Ptr) : SolanaM Unit := callWithInfoAt true input

/-! ### #281: a transfer of 0 lamports from another program's account -/

/-- Has the System program move `amount` lamports. Accounts: the source, which signs, the receiver, the System
program. -/
@[always_inline, inline] private def transferOf (amount : UInt64) (input : Ptr) : SolanaM Unit := do
  let (source, target, system, _, _) ← Input.parse3 input
  let buf ← stackAlloc 200
  let metas := buf + 40
  let infos := buf + 72
  let data := buf + 184
  storeU32 data 0 2
  storeU64 data 4 amount
  CPI.writeMeta metas source 1 1
  CPI.writeMeta (metas + 16) target 1 0
  CPI.writeAccountInfo infos source
  CPI.writeAccountInfo (infos + 56) target
  CPI.writeInstruction buf (AccountView.keyPtr system) metas 2 data 12
  let rc ← sysInvokeSignedC buf infos 2 0 0
  SolanaM.require (rc == 0) rc

def transferNothing (input : Ptr) : SolanaM Unit := transferOf 0 input
def transferOne (input : Ptr) : SolanaM Unit := transferOf 1 input

/-! ### #276: SPL Token takes extra bytes behind `SetAuthority` -/

/-- Sets the close authority of the token account to none, with one byte too many. Accounts: the token account, its
owner, which signs, SPL Token. -/
def setAuthorityTrailing (input : Ptr) : SolanaM Unit := do
  let (account, owner, token, _, _) ← Input.parse3 input
  let buf ← stackAlloc 200
  let metas := buf + 40
  let infos := buf + 72
  let data := buf + 184
  storeU32 data 0 0x0306
  CPI.writeMeta metas account 1 0
  CPI.writeMeta (metas + 16) owner 0 1
  CPI.writeAccountInfo infos account
  CPI.writeAccountInfo (infos + 56) owner
  CPI.writeInstruction buf (AccountView.keyPtr token) metas 2 data 4
  let rc ← sysInvokeSignedC buf infos 2 0 0
  SolanaM.require (rc == 0) rc

/-! ### #276: anyone can burn tokens of the incinerator or the System program -/

/-- Has SPL Token burn one token. Nobody signs. Accounts: the token account, its mint, any other account, SPL Token. -/
def burnUnsigned (input : Ptr) : SolanaM Unit := do
  let (source, mint, other, token, _, _) ← Input.parse4 input
  let buf ← stackAlloc 272
  let metas := buf + 40
  let infos := buf + 88
  let data := buf + 256
  storeU64 data 0 0x0108
  storeU8 data 8 0
  CPI.writeMeta metas source 1 0
  CPI.writeMeta (metas + 16) mint 1 0
  CPI.writeMeta (metas + 32) other 0 0
  CPI.writeAccountInfo infos source
  CPI.writeAccountInfo (infos + 56) mint
  CPI.writeAccountInfo (infos + 112) other
  CPI.writeInstruction buf (AccountView.keyPtr token) metas 3 data 9
  let rc ← sysInvokeSignedC buf infos 3 0 0
  SolanaM.require (rc == 0) rc

/-! ### The model on these programs -/

open LeanSVM.Verify LeanSVM.Verify.Harness

private def program : Pubkey := testPubkey 9
private def calleeId : Pubkey := testPubkey 8

private def hashTx : HarnessTx :=
  { programId := program
    accounts := [ { key := testPubkey 1, owner := program, data := bytesOfList (List.replicate 32 0),
                    isWritable := true } ] }

#guard !hashTx.succeeds sha256Null
-- #304: LiteSVM succeeds on sha256NullWithLog. The harness has no ELF mapping,
-- so leave the success and digest checks to model_gaps.rs until the model supports it.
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

private def growTx : HarnessTx :=
  { programId := program
    accounts :=
      [ { key := testPubkey 1, owner := calleeId, lamports := 1000000000,
          data := bytesOfList (List.replicate 8 0), isWritable := true },
        { key := calleeId, executable := true } ]
    cpiHandler := calleeLinkedCpiHandler calleeId (do growCallee ACC_MEM_LO; pure 0) defaultCpiHandler }

#guard (match growTx.run growCaller with
  | .ok () s => s.returnData == [0xAA]
  | .err _ _ => false)

private def clockTx : HarnessTx :=
  { programId := program
    accounts :=
      [ { key := testPubkey 1, owner := calleeId, lamports := 1000000000,
          data := bytesOfList (List.replicate 16 0), isWritable := true },
        { key := calleeId, executable := true } ]
    slot := 300
    unixTimestamp := 1700000000
    cpiHandler := calleeLinkedCpiHandler calleeId (do clockCallee ACC_MEM_LO; pure 0) defaultCpiHandler }

#guard (match clockTx.run clockCaller with
  | .ok () s => s.returnData == u64LeBytes 300 ++ u64LeBytes 1700000000
  | .err _ _ => false)

private def calleeTx (size : Nat) (callee : Ptr → SolanaM Unit) (data : List UInt8 := List.replicate size 0) :
    HarnessTx :=
  { programId := program
    accounts :=
      [ { key := testPubkey 1, owner := calleeId, lamports := 1000000000,
          data := bytesOfList data, isWritable := true },
        { key := calleeId, executable := true } ]
    cpiHandler := calleeLinkedCpiHandler calleeId (do callee ACC_MEM_LO; pure 0) defaultCpiHandler }

private def ownTx (data : List UInt8) : HarnessTx :=
  { programId := program
    accounts :=
      [ { key := testPubkey 1, owner := program, lamports := 1000000000, data := bytesOfList data,
          isWritable := true },
        { key := calleeId, executable := true } ]
    cpiHandler := calleeLinkedCpiHandler calleeId (do idle ACC_MEM_LO; pure 0) defaultCpiHandler }

-- #209: a call may not leave an account more than 10 KiB over the length at the start of the instruction. Here the
-- account started with 8 bytes and an earlier call has grown it to 10248. (`growTwice` is too slow to run here: 10 KiB
-- through a linked callee. LiteSVM runs it.)
private def grown : CpiInvocation :=
  { progKeyPtr := 0, metasPtr := 0, metasLen := 0, dataPtr := 0, dataLen := 0, infos := [], seedsPtr := 0,
    seedsLen := 0,
    callerSlots := [{ info := { infoPtr := 0, keyPtr := 0, lamportsPtr := 72, dataLen := 8, dataPtr := 0, ownerPtr := 0,
                                isSigner := false, isWritable := true },
                      isExecutable := false, key := List.replicate 32 0 }] }
private def second : CpiAccountInfo :=
  { infoPtr := 0, keyPtr := 0, lamportsPtr := 72, dataLen := 10248, dataPtr := 0, ownerPtr := 0, isSigner := false,
    isWritable := true }

#guard cpiGrowthOk grown second 10248
#guard !cpiGrowthOk grown second 20488

-- #259: a proposal with two different data lengths, for an account that the called program does not own: the byte at
-- 1008 marks the one meta writable, the one at 2000 makes the program's key differ from the owner.
private def lengthCells : CpiInvocation :=
  { grown with metasPtr := 1000, metasLen := 1, progKeyPtr := 2000, callerSlotPrivileges := fun _ => some (false, true) }
private def other : CpiAccountInfo :=
  { second with infoPtr := 5000, keyPtr := 0, lamportsPtr := 4000, ownerPtr := 3000, dataLen := 0 }
private def before : UInt64 → UInt8 := fun a => if a == 1008 || a == 2000 then 1 else 0

#guard cpiDataLensValid before (fun _ => 0) lengthCells [other]
#guard !cpiDataLensValid before (fun a => if a == 4008 then 1 else 0) lengthCells [other]

-- #237: the entry's length must be the account's also for one passed read-only, unless the caller may resize it
-- (`cpiCallerMayResize`). Here the account is empty, and in `foreign` another program owns it.
private def foreign : CpiInvocation := { lengthCells with callerProgramId := List.replicate 32 5 }
#guard cpiDataLensValid (fun _ => 0) (fun _ => 0) foreign [other]
#guard !cpiDataLensValid (fun _ => 0) (fun _ => 0) foreign [{ other with dataLen := 8 }]
#guard cpiDataLensValid (fun _ => 0) (fun _ => 0) lengthCells [{ other with dataLen := 8 }]

-- #193: a linked callee may come back with an account under a third owner, whatever it holds: here it starts with
-- 8 bytes and the byte at 3000, in its owner, changes. (`assignByCall` is too slow to run here. LiteSVM runs it.)
private def given : CpiInvocation := { lengthCells with infos := [{ other with dataLen := 8 }] }

#guard cpiLamportsBalanced before (fun a => if a == 3000 then 7 else before a) given

-- #220: lamports from nowhere are refused. A debit is written back also for an account that the called program does not
-- own: a call that it makes itself may have paid from it.
#guard !cpiLamportsBalanced before (fun a => if a == 4000 then 1 else before a) given
#guard cpiAddrWritable (fun a => if a == 4000 then 5 else before a) before given 4000

-- #220, through the call itself, in `.direct` mode: a handler that credits the target from nowhere is refused, one that
-- also debits the source is applied, though the source is not the callee's.
private def give (debit : Bool) : VerifyCpiHandler := fun mem inv =>
  match inv.infos with
  | source :: target :: _ =>
    let mem := if debit then
      memWriteU64 mem source.lamportsPtr (memReadU64 mem source.lamportsPtr - 1000000) else mem
    (0, memWriteU64 mem target.lamportsPtr (memReadU64 mem target.lamportsPtr + 1000000))
  | _ => (1, mem)

private def giveTx (debit : Bool) : HarnessTx :=
  { programId := program
    accounts :=
      [ { key := testPubkey 1, lamports := 1000000000, isSigner := true, isWritable := true },
        { key := testPubkey 2, lamports := 1000000000, isWritable := true },
        { key := systemProgId, executable := true },
        { key := calleeId, executable := true } ]
    cpiHandler := give debit }

#guard !(giveTx false).succeeds payByCall
#guard (match (giveTx true).run payByCall with
  | .ok () s => readAccLamports s (accPtrAt (giveTx true) 0) == 999000000 &&
      readAccLamports s (accPtrAt (giveTx true) 1) == 1001000000
  | .err _ _ => false)

-- An account that the call lists twice is counted once in the balance.
#guard (match (giveTx true).run payByCallListedTwice with
  | .ok () s => readAccLamports s (accPtrAt (giveTx true) 0) == 999000000 &&
      readAccLamports s (accPtrAt (giveTx true) 1) == 1001000000
  | .err _ _ => false)

-- #281: the source is owned by the program that calls.
private def sourceTx : HarnessTx :=
  { programId := program
    accounts :=
      [ { key := testPubkey 1, owner := program, lamports := 1000000000, isSigner := true, isWritable := true },
        { key := testPubkey 2, lamports := 1000000000, isWritable := true },
        { key := systemProgId, executable := true } ] }

#guard sourceTx.succeeds transferNothing
#guard !sourceTx.succeeds transferOne

/-- An SPL token account of `mint` that `owner` owns, with `amount`. -/
private def tokenData (mint owner : Pubkey) (amount : UInt64) : List UInt8 :=
  pubkeyToBytes mint ++ pubkeyToBytes owner ++ u64LeBytes amount ++ List.replicate 36 0 ++ [1] ++ List.replicate 56 0

private def authorityTx : HarnessTx :=
  { programId := program
    accounts :=
      [ { key := testPubkey 1, owner := splTokenProgId, lamports := 1000000000,
          data := bytesOfList (tokenData (testPubkey 2) (testPubkey 3) 5), isWritable := true },
        { key := testPubkey 3, isSigner := true },
        { key := splTokenProgId, executable := true } ] }

#guard authorityTx.succeeds setAuthorityTrailing

private def burnTx (owner : Pubkey) : HarnessTx :=
  { programId := program
    accounts :=
      [ { key := testPubkey 1, owner := splTokenProgId, lamports := 1000000000,
          data := bytesOfList (tokenData (testPubkey 2) owner 5), isWritable := true },
        { key := testPubkey 2, owner := splTokenProgId, lamports := 1000000000,
          data := bytesOfList (List.replicate 36 0 ++ u64LeBytes 5 ++ [0, 1] ++ List.replicate 36 0),
          isWritable := true },
        { key := testPubkey 3 },
        { key := splTokenProgId, executable := true } ] }

#guard (burnTx systemProgId).succeeds burnUnsigned
#guard (burnTx incineratorId).succeeds burnUnsigned
#guard !(burnTx (testPubkey 3)).succeeds burnUnsigned

-- #180: a called program gives its account away with data in it.
#guard (calleeTx 2 disown).succeeds disownByCall
#guard !(calleeTx 2 disown [0x12, 0x34]).succeeds disownByCall

/-- Does the handler succeed as a transaction, with the checks of the runtime at its end? -/
private def committed (tx : HarnessTx) (handler : Ptr → SolanaM Unit) : Bool :=
  (executeAgaveTxnWithStatus tx.toChain tx.programId
    (fun input s => handler input { s with cpiHandler := tx.cpiHandler }) tx.toMetas tx.toSigners tx.ixData).2

/-- And as the first of two instructions, the second one of a program that changes nothing? Here the account of `tx`
signs too. -/
private def committedInMessage (tx : HarnessTx) (handler : Ptr → SolanaM Unit) : Bool :=
  let ix : CompiledIx := { programIdIdx := 2, acctIdxs := [0, 1], data := tx.ixData }
  let other : CompiledIx := { programIdIdx := 1, acctIdxs := [0], data := tx.ixData }
  let msg : SolanaMessage :=
    { numRequiredSignatures := 1, numReadonlySigned := 0, numReadonlyUnsigned := 2,
      accountKeys := [testPubkey 1, calleeId, program], instructions := [ix, other] }
  (execCompiledIxs program handler tx.cpiHandler (fun _ c _ _ _ => some c) msg tx.toChain msg.instructions).isSome

-- #180, #209: what a program writes itself is checked when it makes a call and at the end of its instruction.
#guard [committed, committedInMessage].all fun accepts =>
  !accepts (ownTx [0, 0, 0, 0, 0, 0, 0, 0]) growAroundCall &&
  !accepts (ownTx [0x12, 0x34]) disown &&
  accepts (ownTx [0, 0]) disown &&
  !accepts (ownTx [0x12, 0x34]) disownThenCall

/-! ### Every instruction of a transaction is checked, not only the last -/

/-- Gives its account one lamport, and takes it from nobody. -/
def mintLamport (input : Ptr) : SolanaM Unit := do
  let (account, _, _) ← Input.parse1 input
  let lamports ← loadU64 account ABI.accLamportsOffset
  storeU64 account ABI.accLamportsOffset (lamports + 1)

/-- Writes the first data byte of its account, whoever owns it. -/
def writeByte (input : Ptr) : SolanaM Unit := do
  let (account, _, _) ← Input.parse1 input
  storeU8 (AccountView.dataPtr account) 0 0xAA

#guard [committed, committedInMessage].all fun accepts =>
  !accepts (ownTx [0x12, 0x34]) mintLamport &&
  !accepts (calleeTx 2 idle [0x12, 0x34]) writeByte &&
  accepts (ownTx [0x12, 0x34]) writeByte

/-! ### A call that resizes is recorded with the new length -/

/-- Asks the System program for 165 bytes. Accounts: a new account that signs, the System program. -/
def allocate (input : Ptr) : SolanaM Unit := do
  let (account, system, _, _) ← Input.parse2 input
  let buf ← stackAlloc 128
  let metas := buf + 40
  let infos := buf + 56
  let data := buf + 112
  storeU32 data 0 8
  storeU64 data 4 165
  CPI.writeMeta metas account 1 1
  CPI.writeAccountInfo infos account
  CPI.writeInstruction buf (AccountView.keyPtr system) metas 1 data 12
  let rc ← sysInvokeSignedC buf infos 1 0 0
  SolanaM.require (rc == 0) rc

/-- Cuts its account to one byte. -/
def shrink (input : Ptr) : SolanaM Unit := do
  let (account, _, _) ← Input.parse1 input
  rawStoreU64 (account + ABI.accDataLenOffset) 1

private def allocateTx : HarnessTx :=
  { programId := program
    accounts :=
      [ { key := testPubkey 1, owner := (⟨0, 0, 0, 0⟩ : Pubkey), lamports := 1000000000, isSigner := true, isWritable := true },
        { key := (⟨0, 0, 0, 0⟩ : Pubkey), executable := true } ] }

/-- The data lengths that the calls of a run had, when made and when they returned. -/
private def lengths (tx : HarnessTx) (handler : Ptr → SolanaM Unit) : List (List Nat × List Nat) :=
  match tx.run handler with
  | .ok () s => s.cpiCalls.map fun call => (call.sent.map (·.data.length), call.returned.map (·.data.length))
  | .err _ _ => []

#guard lengths allocateTx allocate == [([0], [165])]
#guard lengths (calleeTx 2 shrink [0x12, 0x34]) disownByCall == [([2], [1])]
#guard lengths (calleeTx 2 idle [0x12, 0x34]) disownByCall == [([2], [2])]

/-! `EndAccepted`, which a step of the transaction model asks of this program's own run, does check it. -/

private def endAccepted (tx : HarnessTx) (handler : Ptr → SolanaM Unit) : Bool :=
  match tx.run handler with
  | .ok () post => decide (EndAccepted tx.toChain tx.toMetas tx.toSigners tx.programId post)
  | .err _ _ => false

#guard endAccepted (ownTx [0x12, 0x34]) shrink
#guard !endAccepted (ownTx [0x12, 0x34]) disown
#guard endAccepted (ownTx [0, 0]) disown
#guard !endAccepted (ownTx [0x12, 0x34]) disownThenCall
#guard !endAccepted (ownTx [0, 0, 0, 0, 0, 0, 0, 0]) growAroundCall

/-! ### #173: the same programs in the model -/

/-- The callee answers success and changes nothing: the guards are about what the call itself accepts. -/
private def agree : VerifyCpiHandler := fun mem _ => (0, mem)

private def account (owner : Pubkey) (key : UInt8) : HarnessAcc :=
  { key := testPubkey key, owner := owner, lamports := 1000000000, data := bytesOfList (List.replicate 8 0),
    isWritable := true }

private def callTx (accounts : List HarnessAcc) : HarnessTx :=
  { programId := program, accounts := accounts ++ [{ key := calleeId, executable := true }], cpiHandler := agree }

private def own : HarnessTx := callTx [account program 1]

private def programWritable : HarnessTx :=
  { programId := program, accounts := [{ key := calleeId, executable := true, isWritable := true }],
    cpiHandler := agree }

#guard programWritable.succeeds writableExecutable
#guard programWritable.errCode? writableExecutableBySdk == some Err.invalidAccountData
#guard own.succeeds sendShorter
#guard own.succeeds sendLonger
#guard own.succeeds raiseToLimit
#guard !own.succeeds raiseOverLimit
-- The length is checked before the callee is asked: its code 7 comes back at the limit and not over it.
private def refused : HarnessTx := { own with cpiHandler := fun mem _ => (7, mem) }
#guard refused.errCode? raiseToLimit == some 7
#guard refused.errCode? raiseOverLimit == some 1
-- OPEN: Solana runs this one.
#guard (callTx [account program 1, account program 2]).errCode? lieBesideMetas == some 1
#guard (callTx [account program 1, account program 2]).succeeds limitBesideMetas
#guard own.succeeds growAndPassOn
#guard !own.succeeds renameKey
#guard (callTx [account program 3, account program 2, account program 1]).succeeds overwriteMarker
#guard (callTx [account program 2, account program 1]).succeeds overwriteCount
#guard !(callTx [{ account program 1 with isSigner := true }, account program 2]).succeeds renameSigner
#guard !own.succeeds markExecutable
#guard own.succeeds trueInfoFirst
#guard !own.succeeds copiedInfoFirst

#guard (ownTx (List.replicate 64 0)).succeeds infoOnStack
#guard !(ownTx (List.replicate 64 0)).succeeds infoInData

end Examples.ModelGaps
