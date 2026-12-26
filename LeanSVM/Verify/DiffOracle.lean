/-
  LeanSVM.Verify.DiffOracle
  Deterministic, executable JSON/hex-vector differential oracle over:
  1. `LeanSVM.SBPF.RequisiteVerifier` + `LeanSVM.SBPF.V3Machine` (raw 8-byte sBPF bytecode
     verification, register/memory/CU deltas, `AccessViolation`/`ExceededMaxInstructions`/`Halted`).
  2. `LeanSVM.Runtime` + `LeanSVM.Verify.World` (`rentStateTransitionValid`, `cpiPrivilegesValid`
     privilege-escalation checks on serialized `CpiInvocation` memory, `cpiDirectDiffValid`
     callee account-diff checks, `depthCpiFullHandler` nested-CPI depth budget, and `executeChainTxn`).
  The kernel-checked branch/error self-test vectors live in `LeanSVM.Verify.DiffOracleVectors`.
-/
import LeanSVM.SBPF.V3Machine
import LeanSVM.Verify.CalleeLinkDepth

set_option autoImplicit false

namespace LeanSVM.Verify.DiffOracle

open Lean
open LeanSVM LeanSVM.SBPF LeanSVM.SBPF.V3Decode
open LeanSVM.SBPF.RequisiteVerifier LeanSVM.SBPF.V3Machine LeanSVM.Verify LeanSVM.Verify.CalleeLinkDepth

/-! ### 1. Hex & Error-Tag Codecs -/

def hexNibble? (c : Char) : Option UInt8 :=
  if '0' ≤ c && c ≤ '9' then some (UInt8.ofNat (c.toNat - '0'.toNat))
  else if 'a' ≤ c && c ≤ 'f' then some (UInt8.ofNat (10 + c.toNat - 'a'.toNat))
  else if 'A' ≤ c && c ≤ 'F' then some (UInt8.ofNat (10 + c.toNat - 'A'.toNat))
  else none

def hexToByteArray? (s : String) : Option ByteArray :=
  let cs := s.toList.filter (fun c => !c.isWhitespace)
  if cs.length % 2 != 0 then none
  else
    let rec go : List Char → ByteArray → Option ByteArray
      | [], acc => some acc
      | a :: b :: rest, acc =>
        match hexNibble? a, hexNibble? b with
        | some hi, some lo => go rest (acc.push ((hi <<< 4) ||| lo))
        | _, _ => none
      | _, _ => none
    go cs ByteArray.empty

def pubkeyOfNatSeed (n : Nat) : Pubkey :=
  ⟨UInt64.ofNat n, UInt64.ofNat (n * 3 + 1), UInt64.ofNat (n * 7 + 2), UInt64.ofNat (n * 11 + 3)⟩

def verifyErrTag : VerifyError → String
  | .emptyProgram => "EmptyProgram"
  | .unalignedProgramLength _ => "UnalignedProgramLength"
  | .truncatedInstruction _ => "TruncatedInstruction"
  | .truncatedLddw _ => "TruncatedLddw"
  | .invalidLddwSecondSlot _ => "InvalidLddwSecondSlot"
  | .unknownOpcode _ _ => "UnknownOpcode"
  | .invalidEndianSize _ _ => "InvalidEndianSize"
  | .invalidRegister _ _ => "InvalidRegister"
  | .cannotWriteR10 _ => "CannotWriteR10"
  | .divisionByZero _ => "DivisionByZero"
  | .invalidShiftImmediate _ _ => "InvalidShiftImmediate"
  | .jumpOutOfBounds _ _ => "JumpOutOfBounds"
  | .jumpToMiddleOfLddw _ _ => "JumpToMiddleOfLddw"
  | .cannotFallOffEnd => "CannotFallOffEnd"

def accessDirTag : AccessDir → String
  | .load => "load"
  | .store => "store"

def faultTag : V3Fault → String
  | .accessViolation dir addr sz => s!"AccessViolation({accessDirTag dir},{addr.toNat},{sz})"
  | .exceededMaxInstructions => "ExceededMaxInstructions"
  | .computationalBudgetExceeded => "ComputationalBudgetExceeded"
  | .divideByZero => "DivideByZero" | .callDepthExceeded => "CallDepthExceeded"
  | .callOutsideTextSegment va => s!"CallOutsideTextSegment({va.toNat})"
  | .invalidJumpTarget => "InvalidJumpTarget"
  | .unknownSyscall sym => s!"UnknownSyscall({sym})"
  | .decodeError err => s!"DecodeError({verifyErrTag err})"

def statusTag : V3Status → String
  | .running => "running"
  | .halted => "halted"
  | .fault f => s!"fault:{faultTag f}"

/-! ### 2. sBPF V3 + RequisiteVerifier Differential Oracle -/

abbrev MemFn := UInt64 → UInt8

structure SbpfReq where
  (bytes : ByteArray) (rodata : ByteArray := ByteArray.empty)
  (roBase : UInt64 := 0x8) (textBase : UInt64 := 0)
  (cuBudget : Nat := 200) (maxSteps? : Option Nat := none) (initRegs : List (Nat × UInt64) := [(10, 0x2000)])
  (watchRegs : List Nat := [0]) (watchAddrs : List UInt64 := []) (runOnVerify : Bool := true)

structure SbpfRes where
  (verifyTag vmTag : String) (pc cuUsed : Nat) (r0 : UInt64)
  (regs : List (Nat × UInt64)) (memWords : List (UInt64 × UInt64)) (logs : List String)
  deriving Repr, BEq

/-- Overlay `ro` on `mem` at `[base, base + ro.size)` (wrapping mod `2 ^ 64`): one offset check per read. -/
def writeRoMem (mem : MemFn) (base : UInt64) (ro : ByteArray) : MemFn := fun a =>
  let off := (a - base).toNat
  if off < ro.size then ro.get! off else mem a

def evalSbpf (req : SbpfReq) : SbpfRes :=
  let vTag := match verifyProgram req.bytes with
    | .ok () => "ok"
    | .error e => s!"err:{verifyErrTag e}"
  if vTag != "ok" && !req.runOnVerify then
    { verifyTag := vTag, vmTag := "skipped", pc := 0, cuUsed := 0, r0 := 0, regs := [], memWords := [], logs := [] }
  else
    let roLen := if req.rodata.size == 0 then 64 else req.rodata.size
    let regions := defaultRegions req.roBase roLen 0x1000 0x2000 0x300000000 4096 0x400000000 4096
    let regFn : Reg → UInt64 := fun r =>
      match req.initRegs.find? (fun p => p.1 == r.idx.toNat) with
      | some (_, v) => v
      | none => if r == .r10 then 0x2000 else 0
    let vs0 : V3MachineState :=
      { pc := 0, cuRemaining := req.cuBudget, regs := regFn, mem := writeRoMem (fun _ => 0) req.roBase req.rodata
        host := {}, frames := [], rodataBase := req.roBase, textBase := req.textBase,
        regions := regions, status := .running }
    let maxSteps := req.maxSteps?.getD (req.cuBudget + 1)
    let vsEnd := v3MachineRun req.bytes maxSteps vs0
    let cuUsed := if req.cuBudget ≥ vsEnd.cuRemaining then req.cuBudget - vsEnd.cuRemaining else 0
    { verifyTag := vTag, vmTag := statusTag vsEnd.status, pc := vsEnd.pc, cuUsed := cuUsed, r0 := vsEnd.regs .r0
      regs := req.watchRegs.map (fun i => (i, vsEnd.regs ⟨UInt8.ofNat i⟩))
      memWords := req.watchAddrs.map (fun a => (a, memReadU64 vsEnd.mem a)), logs := vsEnd.host.logs }

/-! ### 3. Runtime / World Differential Oracle (Rent, CPI Privileges/Diff/Depth, Atomic Txn) -/

structure RentReq where
  (lamportsPerByteYear : UInt64 := 3480) (preLamports : UInt64) (preDataLen : Nat) (preOwnerSeed : Nat := 1)
  (postLamports : UInt64) (postDataLen : Nat) (postOwnerSeed : Nat := 1)
/-- A caller slot keyed by `pubkeyOfNatSeed keySeed`, or, when `pdaSeed` is non-empty, by the caller
    program's PDA for that single seed. Callee metas name a slot by its `keySeed`. -/
structure PrivSlotSpec where
  (keySeed : Nat) (isSigner isWritable : Bool) (isExecutable : Bool := false)
  (pdaSeed : ByteArray := ByteArray.empty)
/-- `slotTable` routes the check through the authoritative `CpiInvocation.callerSlots` table (where
    executable slots may never be passed writable). Each `seedGroups` entry is serialized as one
    single-seed `SolSignerSeedsC` group at `seedGroupsPtr + 16 * i`, and the CPI passes `seedsLen`
    groups at `seedsPtr`, so the pointer and the count vary independently of the serialized table. -/
structure PrivReq where
  (callerProgSeed : Nat := 99) (calleeProgSeed : Nat := 77)
  (callerSlots : List PrivSlotSpec) (calleeMetas : List (Nat × Bool × Bool))
  (slotTable : Bool := false) (seedGroups : List ByteArray := [])
  (seedsPtr : UInt64 := 0) (seedsLen : UInt64 := 0)
/-- One callee account slot before/after a directly executing callee, checked by `cpiDirectDiffValid`.
    The slot is owned by the callee (seed `77`) iff `calleeOwned`. -/
structure DiffReq where
  (isWritable calleeOwned : Bool) (oldLam newLam : UInt64) (oldLen : UInt64 := 0) (newLen : UInt64 := 0)
  (oldByte : UInt8 := 0) (newByte : UInt8 := 0) (ownerChanged : Bool := false)
/-- A chain of `hops` nested CPIs run under a `depthCpiFullHandler` budget of `budget` nested levels.
    With `leafFails` the innermost program returns `Err.invalidArgument` instead of succeeding. -/
structure DepthReq where
  (budget hops : Nat) (leafFails : Bool := false)
/-- `fail` credits account 0 and overwrites its data byte before erroring, so a runtime that committed
    an error state would be observable. `pokeData0` is the same data write on the success path. -/
inductive TxnAction where | noop | fail | creditSlot0 (delta : UInt64) | pokeData0 (b : UInt8)
structure TxnReq where
  (acct0Seed : Nat := 10) (acct0Lam : UInt64) (acct0Writable acct0Signer : Bool) (action : TxnAction)
inductive OracleReq where
  | sbpf (r : SbpfReq) | rent (r : RentReq) | priv (r : PrivReq) | txn (r : TxnReq)
  | diff (r : DiffReq) | depth (r : DepthReq)
structure OracleRes where
  (kind : String) (ok : Bool) (verdict : String) (sbpf? : Option SbpfRes := none) (numVal : Nat := 0)
  (auxVal : Nat := 0)
  deriving Repr, BEq

def evalRent (r : RentReq) : OracleRes :=
  let sys : RentSysvar := { lamportsPerByteYear := r.lamportsPerByteYear, exemptionThresholdBits := 0x4000000000000000 }
  let pre : ChainAcct :=
    { key := pubkeyOfNatSeed 1, owner := pubkeyOfNatSeed r.preOwnerSeed
      lamports := r.preLamports, data := ByteArray.mk (Array.replicate r.preDataLen 0) }
  let post : ChainAcct :=
    { key := pubkeyOfNatSeed 1, owner := pubkeyOfNatSeed r.postOwnerSeed
      lamports := r.postLamports, data := ByteArray.mk (Array.replicate r.postDataLen 0) }
  let minBal := rentExemptMinBalance sys r.postDataLen
  let valid := rentStateTransitionValid sys pre post
  { kind := "rent", ok := valid, verdict := if valid then "ok" else "err:InsufficientFundsForRent", numVal := minBal }

abbrev seedGroupsPtr : Ptr := 0x60000

def privSlotKey (r : PrivReq) (sl : PrivSlotSpec) : Pubkey :=
  if sl.pdaSeed.isEmpty then pubkeyOfNatSeed sl.keySeed
  else createProgramAddress sl.pdaSeed.toList (pubkeyOfNatSeed r.callerProgSeed)

def buildPrivInv (r : PrivReq) : MemFn × CpiInvocation :=
  Id.run do
    let mut mem : MemFn := fun _ => 0
    let progPtr : Ptr := 0x10000
    mem := memWritePubkey mem progPtr (pubkeyOfNatSeed r.calleeProgSeed)
    let mut infosRev : List CpiAccountInfo := []
    let mut privRev : List (Ptr × Bool × Bool) := []
    let mut slotsRev : List CpiCallerSlot := []
    let mut slotKeysRev : List (Nat × Pubkey) := []
    let mut idx := 0
    for sl in r.callerSlots do
      let kp : Ptr := 0x20000 + UInt64.ofNat (idx * 256)
      let op : Ptr := kp + 32
      let lp : Ptr := kp + 64
      let dp : Ptr := kp + 80
      let ip : Ptr := kp + 200
      let pk := privSlotKey r sl
      mem := memWritePubkey mem kp pk
      let info : CpiAccountInfo :=
        { infoPtr := ip, keyPtr := kp, lamportsPtr := lp, dataLen := 0,
          dataPtr := dp, ownerPtr := op, isSigner := sl.isSigner, isWritable := sl.isWritable }
      infosRev := info :: infosRev
      privRev := (lp, sl.isSigner, sl.isWritable) :: privRev
      slotsRev := { info, isExecutable := sl.isExecutable, key := pubkeyToBytes pk } :: slotsRev
      slotKeysRev := (sl.keySeed, pk) :: slotKeysRev
      idx := idx + 1
    let infos := infosRev.reverse
    let privList := privRev.reverse
    let slots := slotsRev.reverse
    let slotKeys := slotKeysRev.reverse
    let metasPtr : Ptr := 0x40000
    let mut mIdx := 0
    for (kSeed, isSig, isWrt) in r.calleeMetas do
      let mkp : Ptr := 0x50000 + UInt64.ofNat (mIdx * 64)
      let mp : Ptr := metasPtr + UInt64.ofNat (mIdx * 16)
      mem := memWritePubkey mem mkp
        (((slotKeys.find? (·.1 == kSeed)).map (·.2)).getD (pubkeyOfNatSeed kSeed))
      mem := memWriteU64 mem mp mkp
      mem := fun a =>
        if a == mp + 8 then (if isWrt then 1 else 0)
        else if a == mp + 9 then (if isSig then 1 else 0)
        else mem a
      mIdx := mIdx + 1
    let mut gIdx := 0
    for seed in r.seedGroups do
      let gp : Ptr := r.seedsPtr + UInt64.ofNat (gIdx * 16)
      let sp : Ptr := 0x70000 + UInt64.ofNat (gIdx * 16)
      let bp : Ptr := 0x80000 + UInt64.ofNat (gIdx * 64)
      mem := memWriteU64 (memWriteU64 (writeRoMem mem bp seed) sp bp) (sp + 8) (UInt64.ofNat seed.size)
      mem := memWriteU64 (memWriteU64 mem gp sp) (gp + 8) 1
      gIdx := gIdx + 1
    let privFn : UInt64 → Option (Bool × Bool) := fun lp =>
      (privList.find? (fun p => p.1 == lp)).map (fun p => (p.2.1, p.2.2))
    let inv : CpiInvocation :=
      { progKeyPtr := progPtr, metasPtr := metasPtr, metasLen := UInt64.ofNat r.calleeMetas.length
        dataPtr := 0, dataLen := 0, infos := infos, seedsPtr := r.seedsPtr, seedsLen := r.seedsLen
        callerProgramId := pubkeyToBytes (pubkeyOfNatSeed r.callerProgSeed), txDataAllocated := 0
        callerSlotPrivileges := privFn, callerSlots := if r.slotTable then slots else [] }
    return (mem, inv)

def evalPriv (r : PrivReq) : OracleRes :=
  let (mem, inv) := buildPrivInv r
  let ok := cpiPrivilegesValid mem inv
  { kind := "priv", ok := ok, verdict := if ok then "ok" else "err:PrivilegeEscalation" }

def evalDiff (r : DiffReq) : OracleRes :=
  let p : Ptr := 0x1000
  let slotMem (ownerSeed : Nat) (lam len : UInt64) (b : UInt8) : MemFn :=
    let m := memWriteU64 (memWriteU64 (memWritePubkey (fun _ => 0) (p + 40) (pubkeyOfNatSeed ownerSeed))
      (p + 72) lam) (p + 80) len
    fun a => if a == p + 88 then b else m a
  let ownerSeed := if r.calleeOwned then 77 else 55
  let ok := cpiDirectDiffValid (slotMem ownerSeed r.oldLam r.oldLen r.oldByte)
    (slotMem (if r.ownerChanged then 56 else ownerSeed) r.newLam r.newLen r.newByte)
    (pubkeyToBytes (pubkeyOfNatSeed 77)) [(p, r.isWritable)]
  { kind := "diff", ok := ok, verdict := if ok then "ok" else "err:AccountDiffRejected" }

/-- Program `k + 1` CPIs (no accounts, no data) into program `k` (key seed `200 + k`). Program `0`
    returns, or fails with `Err.invalidArgument` when `leafFails`. -/
def depthChainProg (leafFails : Bool) : Nat → Ptr → SolanaM Unit
  | 0 => fun _ s => if leafFails then .err Err.invalidArgument s else .ok () s
  | k + 1 => fun _ => do
    let buf ← stackAlloc 72
    (fun s => .ok () { s with mem := memWritePubkey s.mem buf (pubkeyOfNatSeed (200 + k)) } : SolanaM Unit)
    CPI.writeInstruction (buf + 32) buf 0 0 0 0
    discard (sysInvokeSignedC (buf + 32) 0 0 0 0)

def runDepthChain (r : DepthReq) (budget : Nat) : SvmStep Unit :=
  let reg : ProgramRegistry := fun pk =>
    ((List.range r.hops).find? (fun k => pubkeyOfNatSeed (200 + k) == pk)).map (depthChainProg r.leafFails)
  let c0 : Chain := { accts := fun _ => none, keysConsistent := fun _ _ h => nomatch h }
  let sPre := serializeTx c0 [] [] ByteArray.empty (pubkeyOfNatSeed (200 + r.hops))
  depthChainProg r.leafFails r.hops ACC_MEM_LO (withDepthCpi sPre reg budget)

/-- A CPI that fails reports the code of the handler, and a call the runtime refuses before the handler runs reports
    that code too, or 1. The code alone therefore does not identify depth exhaustion. A failure is `err:CallDepth` only when the same chain succeeds once the budget
    covers all `hops` nested levels. Every other failure reports its actual error code. -/
def evalDepth (r : DepthReq) : OracleRes :=
  let verdict := match runDepthChain r r.budget with
    | .ok _ _ => "ok"
    | .err e _ => match runDepthChain r r.hops with
      | .ok _ _ => "err:CallDepth"
      | .err _ _ => s!"err:{e}"
  { kind := "depth", ok := verdict == "ok", verdict, numVal := r.hops }

def txnProgram (act : TxnAction) : Ptr → SolanaM Unit := fun base s =>
  let lamPtr := base + 8 + ABI.accLamportsOffset
  let dataPtr := AccountView.dataPtr (base + 8)
  match act with
  | .noop => .ok () s
  | .fail => .err Err.invalidArgument ((s.writeU64 lamPtr (s.readU64 lamPtr + 1)).writeU8 dataPtr 0xff)
  | .creditSlot0 delta => .ok () (s.writeU64 lamPtr (s.readU64 lamPtr + delta))
  | .pokeData0 b => .ok () (s.writeU8 dataPtr b)

def evalTxn (r : TxnReq) : OracleRes :=
  let k := pubkeyOfNatSeed r.acct0Seed
  let acct : ChainAcct := { key := k, owner := pubkeyOfNatSeed 99, lamports := r.acct0Lam, data := ByteArray.mk #[0] }
  let c0 : Chain := { accts := fun pk => if pk == k then some acct else none
                      keysConsistent := fun pk a h => by
                        by_cases he : (pk == k) = true
                        · simp only [he, ↓reduceIte, Option.some.injEq] at h
                          subst h
                          exact (beq_iff_eq.mp he).symm
                        · simp only [he, Bool.false_eq_true, ↓reduceIte] at h
                          cases h }
  let metas : List TxAccMeta := [{ key := k, isWritable := r.acct0Writable }]
  let signers := if r.acct0Signer then [k] else []
  let prog := pubkeyOfNatSeed 99
  let entry := txnProgram r.action
  let sPre := serializeTx c0 metas signers ByteArray.empty prog
  let committed : Bool := match entry ACC_MEM_LO sPre with | SvmStep.ok _ _ => true | SvmStep.err _ _ => false
  let c1 := executeChainTxn c0 prog entry metas signers ByteArray.empty
  let post := c1.acctOrEmpty k
  { kind := "txn", ok := committed, verdict := if committed then "committed" else "reverted"
    numVal := post.lamports.toNat, auxVal := (post.data.get! 0).toNat }

def evalOracle : OracleReq → OracleRes
  | .sbpf r =>
    let sr := evalSbpf r
    { kind := "sbpf", ok := (sr.verifyTag == "ok" && sr.vmTag == "halted"),
      verdict := s!"{sr.verifyTag}/{sr.vmTag}", sbpf? := some sr, numVal := sr.r0.toNat }
  | .rent r => evalRent r
  | .priv r => evalPriv r
  | .txn r => evalTxn r
  | .diff r => evalDiff r
  | .depth r => evalDepth r

/-! ### 4. JSON / JSONL Serialization & Parsing -/

/-- Optional hex field `k` of `j` (absent means empty). -/
def hexField (j : Json) (k : String) : Except String ByteArray :=
  match hexToByteArray? ((j.getObjValAs? String k).toOption.getD "") with
  | some b => pure b
  | none => throw s!"invalid {k}"

def parseSbpfJson (j : Json) : Except String SbpfReq := do
  let some bytes := hexToByteArray? (← j.getObjValAs? String "bytesHex") | throw "invalid bytesHex"
  let rodata ← hexField j "rodataHex"
  let cuBudget := (j.getObjValAs? Nat "cuBudget").toOption.getD 200
  let maxSteps? := (j.getObjValAs? Nat "maxSteps").toOption
  let roBase := UInt64.ofNat ((j.getObjValAs? Nat "roBase").toOption.getD 8)
  let textBase := UInt64.ofNat ((j.getObjValAs? Nat "textBase").toOption.getD 0)
  let runOnVerify := (j.getObjValAs? Bool "runOnVerifyErr").toOption.getD true
  let initRegs : List (Nat × UInt64) :=
    match j.getObjVal? "initRegs" with
    | .ok (.arr xs) => xs.toList.filterMap fun item =>
      match item.getObjValAs? Nat "reg", item.getObjValAs? Nat "val" with
      | .ok r, .ok v => some (r, UInt64.ofNat v)
      | _, _ => none
    | _ => [(10, 0x2000)]
  let watchRegs := (j.getObjValAs? (List Nat) "watchRegs").toOption.getD [0]
  let watchAddrs := ((j.getObjValAs? (List Nat) "watchAddrs").toOption.getD []).map UInt64.ofNat
  return { bytes, rodata, roBase, textBase, cuBudget, maxSteps?, initRegs, watchRegs, watchAddrs, runOnVerify }

def parseOracleJson (j : Json) : Except String OracleReq := do
  let kind := (j.getObjValAs? String "kind").toOption.getD "sbpf"
  match kind with
  | "sbpf" => return .sbpf (← parseSbpfJson j)
  | "rent" =>
    return .rent {
      lamportsPerByteYear := UInt64.ofNat ((j.getObjValAs? Nat "lamportsPerByteYear").toOption.getD 3480)
      preLamports := UInt64.ofNat (← j.getObjValAs? Nat "preLamports")
      preDataLen := ← j.getObjValAs? Nat "preDataLen"
      preOwnerSeed := (j.getObjValAs? Nat "preOwnerSeed").toOption.getD 1
      postLamports := UInt64.ofNat (← j.getObjValAs? Nat "postLamports")
      postDataLen := ← j.getObjValAs? Nat "postDataLen"
      postOwnerSeed := (j.getObjValAs? Nat "postOwnerSeed").toOption.getD 1 }
  | "priv" =>
    let slotsArr ← match j.getObjVal? "callerSlots" with | .ok (.arr a) => pure a.toList | _ => throw "callerSlots"
    let metasArr ← match j.getObjVal? "calleeMetas" with | .ok (.arr a) => pure a.toList | _ => throw "calleeMetas"
    let callerSlots ← slotsArr.mapM fun x => do
      pure { keySeed := ← x.getObjValAs? Nat "keySeed",
             isSigner := ← x.getObjValAs? Bool "isSigner",
             isWritable := ← x.getObjValAs? Bool "isWritable",
             isExecutable := (x.getObjValAs? Bool "isExecutable").toOption.getD false,
             pdaSeed := ← hexField x "pdaSeedHex" : PrivSlotSpec }
    let calleeMetas ← metasArr.mapM fun x => do
      pure (← x.getObjValAs? Nat "keySeed", ← x.getObjValAs? Bool "isSigner", ← x.getObjValAs? Bool "isWritable")
    let seedGroups ← ((j.getObjValAs? (List String) "seedGroupsHex").toOption.getD []).mapM fun h =>
      match hexToByteArray? h with | some b => pure b | none => throw "invalid seedGroupsHex"
    return .priv {
      callerSlots, calleeMetas, seedGroups, slotTable := (j.getObjValAs? Bool "slotTable").toOption.getD false
      seedsPtr := UInt64.ofNat ((j.getObjValAs? Nat "seedsPtr").toOption.getD 0)
      seedsLen := UInt64.ofNat ((j.getObjValAs? Nat "seedsLen").toOption.getD 0) }
  | "diff" =>
    let u64 (k : String) : UInt64 := UInt64.ofNat ((j.getObjValAs? Nat k).toOption.getD 0)
    return .diff {
      isWritable := ← j.getObjValAs? Bool "isWritable", calleeOwned := ← j.getObjValAs? Bool "calleeOwned"
      oldLam := u64 "oldLamports", newLam := u64 "newLamports", oldLen := u64 "oldDataLen"
      newLen := u64 "newDataLen", oldByte := (u64 "oldByte").toUInt8, newByte := (u64 "newByte").toUInt8
      ownerChanged := (j.getObjValAs? Bool "ownerChanged").toOption.getD false }
  | "depth" =>
    return .depth { budget := ← j.getObjValAs? Nat "budget", hops := ← j.getObjValAs? Nat "hops"
                    leafFails := (j.getObjValAs? Bool "leafFails").toOption.getD false }
  | "txn" =>
    let actStr := (j.getObjValAs? String "action").toOption.getD "noop"
    let delta := UInt64.ofNat ((j.getObjValAs? Nat "delta").toOption.getD 10)
    let poke := UInt8.ofNat ((j.getObjValAs? Nat "byte").toOption.getD 1)
    let act := if actStr == "fail" then TxnAction.fail else if actStr == "credit" then .creditSlot0 delta
      else if actStr == "poke" then .pokeData0 poke else .noop
    return .txn {
      acct0Lam := UInt64.ofNat (← j.getObjValAs? Nat "lamports")
      acct0Writable := (j.getObjValAs? Bool "isWritable").toOption.getD true
      acct0Signer := (j.getObjValAs? Bool "isSigner").toOption.getD true
      action := act }
  | other => throw s!"unknown oracle kind: {other}"

def resToJson (res : OracleRes) : Json :=
  let base : List (String × Json) :=
    [("kind", Json.str res.kind), ("ok", Json.bool res.ok), ("verdict", Json.str res.verdict),
     ("numVal", Json.num res.numVal), ("auxVal", Json.num res.auxVal)]
  match res.sbpf? with
  | none => Json.mkObj base
  | some s =>
    Json.mkObj (base ++ [
      ("verify", Json.str s.verifyTag), ("status", Json.str s.vmTag), ("pc", Json.num s.pc),
      ("cuUsed", Json.num s.cuUsed), ("r0", Json.num s.r0.toNat),
      ("regs", Json.arr (s.regs.map (fun p =>
        Json.mkObj [("reg", Json.num p.1), ("val", Json.num p.2.toNat)])).toArray),
      ("memWords", Json.arr (s.memWords.map (fun p =>
        Json.mkObj [("addr", Json.num p.1.toNat), ("val", Json.num p.2.toNat)])).toArray),
      ("logs", Json.arr (s.logs.map Json.str).toArray) ])

def runOracleJsonLine (line : String) : String :=
  match Json.parse line >>= parseOracleJson with
  | .error e => Json.compress (Json.mkObj [("ok", Json.bool false), ("error", Json.str e)])
  | .ok req => Json.compress (resToJson (evalOracle req))

end LeanSVM.Verify.DiffOracle

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM
  (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DiffOracle.")
