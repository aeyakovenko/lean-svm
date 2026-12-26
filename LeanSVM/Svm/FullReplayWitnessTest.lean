/-
  LeanSVM.Svm.FullReplayWitnessTest (`lean-svm#110` H2b):
  Non-vacuous, kernel-verified end-to-end replay certificates closing ALL `#110` axes
  simultaneously (strictly `[propext, Classical.choice, Quot.sound]`):

  `directSpillLogCert : FullReplayCertificate` (`directSpillLogEntry`):
     - Direct-ABI lowering (`hNoAlloc`, `stackAllocBytes = 0`)
     - Real active backend spill (`spillCount = 1`, `n` VReg spilled via `stx [r10-8]` /
       reloaded into `r1..r5` via `ldx [r10-8]`, provably non-empty `directSpillPriv`)
     - Real 5-arg syscall (`sol_log_64_`) + non-empty `.rodata` (`size = 8`)
     - Compiler-validator-free `LeanSVM.Svm.ChainRefines` via `FullReplayCertificate.toChainRefines`
       + concrete 1-account Agave tx execution proving `MachineHalts`, `retCode = 0`, and exact host logs.
-/
import LeanSVM.Compiler.ReplayCertDischarge
import LeanSVM.Verify.Hygiene

set_option autoImplicit false

namespace LeanSVM.Svm.FullReplayWitnessTest

open LeanSVM SBPF Verify Compiler Proofs LowerObservation LowerSource LowerSemantics
open EntrypointSemantics LowerProofs LowerCertificate LowerScratchObs LowerABIEndToEnd
open LowerCursorDisplaced LowerStackAlloc ProgramRefinement ProgramMachine ProgramEndToEnd
open ProgramBlockRefinement ProgramCallRefinement CertifiedElf CertifiedEmission
open CertifiedAdmissibility CertificateSHA256 CertificateSHA256Chunks ExecutionContract
open RuntimeFrameSafety SpillReachability RuntimeHostSafety RuntimeHostHandlers
open LowerSyscallFraming LowerProgramReplay LowerFactsReplay OptimizeReplay MachineReplay
open ElfReplay LowerReachSafety LowerReachAlloc LowerReachClock LowerReachEndToEnd
open StrictElfDischarge StrictElfDischargeCursor ReplayCertDischarge CheckedProgramAuto
open LeanSVM.Svm

/-! ## Shared Helpers -/

def witnessRodata : ByteArray := ByteArray.mk #[42, 0, 0, 0, 0, 0, 0, 0]

private theorem readU64_eq_loadBytes (mem : UInt64 → UInt8) (s : SvmState) (ptr : Ptr)
    (hMem : mem = s.mem) : s.readU64 ptr = loadBytes mem ptr .b8 := by
  subst hMem
  exact CompileProofs.svmState_readU64_eq_loadBytes s ptr

private theorem readU64_overlay_acc (mem : UInt64 → UInt8) (s0 : SvmState)
    (hEq : s0.mem = mem) :
    ({ s0 with mem := overlayRodata 8 witnessRodata mem }).readU64 ACC_MEM_LO =
      s0.readU64 ACC_MEM_LO := by
  have hM : ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
      overlayRodata 8 witnessRodata mem a = mem a := by
    intro a hAcc
    dsimp only [overlayRodata]
    have hRo : ¬ ((8 : UInt64).toNat ≤ a.toNat ∧
        a.toNat < (8 : UInt64).toNat + witnessRodata.size) := by
      have : (8 : UInt64).toNat = 8 := rfl
      have : witnessRodata.size = 8 := rfl
      have : ACC_MEM_LO.toNat = 0x400000000 := rfl
      omega
    simp only [hRo, ↓reduceIte]
  subst hEq
  simp only [SvmState.readU64, SvmState.readU32]
  rw [hM _ (by decide), hM _ (by decide), hM _ (by decide), hM _ (by decide),
    hM _ (by decide), hM _ (by decide), hM _ (by decide), hM _ (by decide)]

private theorem oneAcctTx_setup (progId acctKey : Pubkey) (priv : Ptr → Prop)
    (hPrivAcc : ∀ addr : UInt64, priv addr → addr.toNat < ACC_MEM_LO.toNat) :
    let emptyChain : Chain := { accts := fun _ => none }
    let m : TxAccMeta := { key := acctKey, isWritable := false }
    let s := serializeTxWithRodata 8 witnessRodata emptyChain [m] [] ByteArray.empty progId
      defaultCpiHandler STACK_MEM_HI
    let x := Input.ofSvmState ACC_MEM_LO s sbpfInitStackSp 8 priv
    RuntimeInputContract x s ∧ RodataMirror x.initMem 8 witnessRodata ∧
    s.readU64 ACC_MEM_LO = 1 := by
  intro emptyChain m s x
  have hSmall : ∀ m' ∈ [m],
      (emptyChain.acctOrEmpty m'.key).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 := by
    intro m' hm
    simp only [List.mem_singleton] at hm
    subst hm
    simp only [Chain.acctOrEmpty, emptyChain]
    decide
  have hSpecs : txAccSpecs emptyChain [m] [] =
      [{ key := acctKey, dataLen := UInt64.ofNat 0 }] := by
    simp only [txAccSpecs, txAccSpecsAux, findKeyIdx, List.reverse_nil, Chain.acctOrEmpty,
      emptyChain, List.contains_nil, Bool.false_eq_true, ↓reduceIte, metaIsWritable,
      List.any_cons, List.any_nil, Bool.or_false, beq_self_eq_true, Bool.true_and, m]
    rfl
  have hNW : ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs emptyChain [m] []) + 8 +
      ByteArray.empty.size + 32 < 2 ^ 64 := by
    rw [hSpecs]
    simp only [totalAccsBytes, accOffsetNat, List.length_singleton, SerializedAccSpec.stride,
      Bool.false_eq_true, ↓reduceIte, ByteArray.size_empty]
    decide
  have hOut := RuntimeInputContract.of_serializeTxWithRodata 8 witnessRodata emptyChain [m] []
    ByteArray.empty progId defaultCpiHandler STACK_MEM_HI priv
    (show (8 : UInt64).toNat + witnessRodata.size ≤ STACK_MEM_LO.toNat from by decide)
    (by simp) hSmall hNW hPrivAcc
  have hBase := serializeTxWithCpiSp_valid_input emptyChain [m] [] ByteArray.empty progId
    defaultCpiHandler STACK_MEM_HI (by simp) hSmall hNW
  have hNum : s.readU64 ACC_MEM_LO = 1 := by
    dsimp only [s, serializeTxWithRodata]
    rw [readU64_overlay_acc _ _ rfl, hBase.numAccsEq, hSpecs]
    rfl
  exact ⟨hOut.1, hOut.2, hNum⟩

/-! ## Direct-ABI `FullReplayCertificate` (Spill + Syscall + `.rodata`) -/

/-- Direct-ABI entrypoint (`stackAllocBytes = 0`): reads `numAccounts` (spilled to `.stack (-8)`)
    and logs it via 5-arg `sol_log_64_`. -/
def directSpillLogEntry : Entrypoint := fun input => do
  let n ← Input.numAccounts input
  log64 n n n n n
  pure ()

def dirCode4 : MonoCode := .ret 4
def dirCode3 : MonoCode := .letBind 4 (.ctor 0 [.erased, .erased]) dirCode4
def dirCode2 : MonoCode :=
  .letBind 3 (.externCall "sol_log_64_" [.var 2, .var 2, .var 2, .var 2, .var 2]) dirCode3
def dirCode1 : MonoCode := .letBind 2 (.proj 0 1) dirCode2
def dirCode0 : MonoCode := .letBind 1 (.app `LeanSVM.rawLoadU64 [.var 0, .erased]) dirCode1

def dirMono : MonoProgram := ⟨`entry, [⟨`entry, [0], dirCode0⟩]⟩

theorem dir_sourceCorr :
    SourceCorrespondenceOn RuntimeInputContract directSpillLogEntry dirMono [] := by
  intro x s hi _ rc post hr
  have hLoad : s.readU64 x.ptr = loadBytes x.initMem x.ptr .b8 :=
    readU64_eq_loadBytes x.initMem s x.ptr hi.1
  let n : UInt64 := loadBytes x.initMem x.ptr .b8
  dsimp only [SolanaM.runEntry, directSpillLogEntry, Input.numAccounts, rawLoadU64, log64,
    sysLog64, Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure] at hr
  rw [hLoad] at hr
  cases hr
  let host1 : CompileProofs.SvmMeta :=
    { x.hostState with logs := x.hostState.logs ++ [s!"{n} {n} {n} {n} {n}"] }
  have hSteps : MonoStepStar dirMono [] (MonoState.init dirMono x) (.halted ⟨0, x.initMem, host1⟩) :=
    .step (.letVal rfl)
      (.step (.letVal rfl)
        (.step (.letVal rfl)
          (.step (.letVal rfl)
            (.step (.retTop rfl) (.refl _)))))
  have hMeta : host1 = ({ s with logs := s.logs ++ [s!"{n} {n} {n} {n} {n}"] }).toMeta := by
    dsimp only [host1]
    rw [hi.2]
    rfl
  exact ⟨⟨0, x.initMem, host1⟩, hSteps, OutputRep.of_exact rfl hMeta hi.1⟩

def dirBlock : Block :=
  { id := 0, params := #[],
    stmts := #[
      .load .b8 1 0 0,
      .syscall none "sol_log_64_" #[1, 1, 1, 1, 1],
      .constImm 2 0 ],
    term := .ret 2 }

def dirFunc : Func :=
  { name := "entry", labelPrefix := "entry", isEntry := true, params := #[0],
    nextVReg := 3, stackAllocBytes := 0, blocks := #[dirBlock] }

def dirProg : Program :=
  { entry := dirFunc, helpers := #[], rodata := witnessRodata }

def dirLowerCert : LowerCertificate.LowerCert :=
  ⟨#[⟨0, dirCode0, ⟨none, 0, 0⟩, [(0, .reg 0)], [], some 0, .mem, [1], .direct none⟩,
     ⟨1, dirCode1, ⟨none, 0, 1⟩, [(1, .ctorTag 0 [.reg 1, .erased])], [], some 0,
      .layout, [2], .direct none⟩,
     ⟨2, dirCode2, ⟨none, 0, 1⟩, [(2, .reg 1)], [], some 0, .syscall, [3], .direct none⟩,
     ⟨3, dirCode3, ⟨none, 0, 2⟩, [], [], some 0, .layout, [4], .direct none⟩,
     ⟨4, dirCode4, ⟨none, 0, 2⟩, [(4, .ctorTag 0 [.erased, .erased])], [], some 0, .ret, [],
      .direct none⟩], 0, #[]⟩

def dirLowerReplay : LowerProgramReplay .direct :=
  ⟨dirMono, [], dirProg, dirLowerCert,
   CheckedRegFacts.ofParts dirProg (LowerRegFacts.computeRegFacts dirProg)
     (by decide) (by decide) [] rfl,
   CheckedNarrowFacts.ofParts dirProg (LowerNarrowMask.computeNarrowFacts dirProg)
     (by decide) (by decide) [] rfl,
   by decide, by decide, by decide, by decide, by decide, by decide, by decide,
   ⟨none, by decide⟩, [], rfl, by decide⟩

def dirOptReplay : OptProgramReplay :=
  ⟨dirProg, dirProg, ⟨[], #[], []⟩, FunctionOptReplay.refl dirFunc, [],
   rfl, rfl, rfl, rfl, rfl, rfl, checkPrunedHelpers_of_eq rfl, rfl⟩

/-- `dirFuncCert` genuinely spills VReg `1` (`n`) to `.stack (-8)` (`spillCount = 1`,
    `totalStackBytes = 8`, `stackAllocBytes = 0`). -/
def dirFuncCert : FuncCert :=
  let locs : Std.HashMap VReg Loc :=
    (((({} : Std.HashMap VReg Loc).insert 0 (.reg .r1)).insert 1 (.stack (-8))).insert 2 (.imm 0))
  ⟨dirFunc, ⟨locs, #[dirBlock], 8, 1, false⟩, [(0, [])], [(0, [])]⟩

def dirInsns : Array Insn :=
  #[.label "entrypoint", .ldx .b8 .r0 .r1 0, .stx .b8 .r10 .r0 (-8),
    .ldx .b8 .r1 .r10 (-8), .ldx .b8 .r2 .r10 (-8), .ldx .b8 .r3 .r10 (-8),
    .ldx .b8 .r4 .r10 (-8), .ldx .b8 .r5 .r10 (-8), .callSyscall "sol_log_64_",
    .alu64Imm .mov .r0 0, .exit]

def dirMachReplay : MachineReplay :=
  let br : BlockReplay := ⟨dirProg, ⟨dirInsns, dirFuncCert, 0, dirBlock, 0,
    Nat.zero_le _, by cbv, by cbv, by cbv⟩, by cbv, by cbv⟩
  ⟨dirProg, dirInsns,
   ⟨dirProg, dirInsns, dirFunc, dirFuncCert, 0, rfl, rfl, rfl,
    by cbv, rfl, by cbv, by cbv, by cbv, by cbv, by cbv, by cbv, [br],
    fun _ hbr => by
      cases List.mem_singleton.mp hbr
      exact ⟨rfl, rfl, rfl, rfl⟩,
    fun b hb => by
      change b ∈ [dirBlock] ++ [dirBlock] at hb
      simp only [List.mem_append, or_self, List.mem_singleton] at hb
      exact ⟨br, List.mem_cons_self .., hb.symm⟩⟩,
   [], by cbv, rfl, rfl, rfl, rfl, rfl, rfl, trivial, by cbv⟩

def dirLabels : LabelTableWitness := ⟨dirInsns.toList, [], 0, [("entrypoint", 0)], 10, rfl⟩

def dirText : TextChunkWitness dirLabels.finalLabels 8 8 :=
  ⟨dirInsns.toList, 0, 10,
   match encodeSegment [("entrypoint", 0)] 8 8 0 dirInsns.toList with
   | .ok (b, _) => b | .error _ => ByteArray.empty, rfl⟩

def dirElf : ByteArray :=
  ElfReplay.elfHeaderPrefix witnessRodata dirText.bytes.size ++ dirText.bytes ++
    ElfReplay.elfSectionSuffix witnessRodata dirText.bytes.size

def dirElfReplay : ElfReplay dirInsns witnessRodata dirElf :=
  ⟨dirLabels, dirText, rfl, rfl, rfl, rfl, rfl, rfl⟩

def dirShaChunk : SHA256Chunk :=
  ⟨Verify.sha256Pad dirElf.data.toList, (dirElf.data.toList.length + 72) / 64,
   Verify.sha256InitState,
   Verify.sha256CompressBlocks _ (Verify.sha256Pad dirElf.data.toList) Verify.sha256InitState,
   sha256Pad_length _, rfl⟩

def dirFrameCert : FrameLayoutCert :=
  { maxDepth := 0, maxFrameBytes := 64, entryRank := 0, helperRanks := [] }

/-- Complete kernel-checked direct-ABI `FullReplayCertificate` with active backend spill
    (`spillCount = 1`), real 5-arg syscall (`sol_log_64_`), and non-empty `.rodata` (`size = 8`). -/
def directSpillLogCert : FullReplayCertificate :=
  let dig := ByteArray.mk (Verify.sha256StateToBytes dirShaChunk.finalState).toArray
  { lowerReplay := dirLowerReplay, hNoAlloc := by decide,
    hRegFacts := rfl, hNarrowFacts := Or.inr rfl, optReplay := dirOptReplay, hOptLink := rfl,
    machineReplay := dirMachReplay, hMachLink := rfl, elfBytes := dirElf,
    elfReplay := dirElfReplay,
    hReadback := dirElfReplay.readback_universal (by decide) (by decide) (by decide),
    elfSha256 := dig, shaTrace := ⟨dirShaChunk, rfl, rfl, rfl⟩, expectedSize := dirElf.size,
    expectedSha256Hex := CertificateSHA256.toHex dig, hSize := rfl, hHex := rfl,
    frameCert := dirFrameCert, hFrameLayout := by decide, hCertFrames := by decide,
    spillCert := ⟨0x200000000,
      { blocks := [(0, { entries := [(0, .inputPtr 0 0)] })],
        summary := ⟨#[0], { entries := [(0, .inputPtr 0 0)] }, .const 0, [], [], false, false, .unknown, .unknown⟩ },
      [], false, none⟩,
    hSpillProgFrame := by decide, entryParam := 0, hSpillEntryParams := rfl,
    hSpillEntryEnv := rfl,
    syscallPreservesRodata := fun _ _ _ _ _ => syscallPreservesRodata_of_pureSyscalls (by decide),
    hostSafe := fun _ _ _ _ _ _ => hostSafePriv_of_pureLogSyscalls (by decide) }

theorem direct_spill_rodata_nonvacuous :
    directSpillLogCert.machineReplay.entryReplay.fc.alloc.spillCount = 1 ∧
    directSpillLogCert.optReplay.optProg.rodata.size = 8 ∧
    ∃ a, directSpillPriv dirProg dirFrameCert dirMachReplay sbpfInitStackSp a := by
  refine ⟨rfl, rfl, sbpfInitStackSp + Proofs.signExt16 (-8), ?_⟩
  refine ⟨0, dirFuncCert, 0, ⟨by decide, by decide, by
      simp [nodeCerts]
      rfl⟩,
    -8, 0, by decide, by decide, by decide, ?_⟩
  change sbpfInitStackSp + Proofs.signExt16 (-8) =
    (sbpfInitStackSp + 4096 * UInt64.ofNat 0) + Proofs.signExt16 (-8) + UInt64.ofNat 0
  decide

/-- Zero-premise compiler-discharged `ChainRefines` for direct-ABI `directSpillLogEntry`
    (with active spill, `sol_log_64_`, and non-empty `.rodata`) via
    `FullReplayCertificate.toChainRefines`. -/
theorem directSpillLog_chainRefines :
    LeanSVM.Svm.ChainRefines dirElf dirText.bytes witnessRodata 8
      (fun cpi => cpi = defaultCpiHandler) directSpillLogEntry :=
  FullReplayCertificate.toChainRefines directSpillLogCert directSpillLogEntry
    (fun cpi => cpi = defaultCpiHandler)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun cpi hEq => hEq ▸ defaultCpiHandler_respects_private _)
    dir_sourceCorr
    (fun _ _ _ _ => Or.inl (by decide))
    (fun _ s _ _ _ hErr => by
      dsimp only [directSpillLogEntry, Input.numAccounts, rawLoadU64, log64, sysLog64,
        Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure] at hErr
      cases hErr)

/-- Concrete 1-account Agave-serialized execution for direct-ABI `directSpillLogCert`:
    proves `MachineHalts`, `retCode = 0`, exact `z.finalHost = post.toMeta` with
    `post.logs = ["1 1 1 1 1"]`, and fault freedom. -/
theorem directSpillLog_concrete_tx_halts (progId acctKey : Pubkey) :
    let emptyChain : Chain := { accts := fun _ => none }
    let m : TxAccMeta := { key := acctKey, isWritable := false }
    let s := serializeTxWithRodata 8 witnessRodata emptyChain [m] [] ByteArray.empty progId
      defaultCpiHandler STACK_MEM_HI
    let priv := directSpillPriv dirProg dirFrameCert dirMachReplay sbpfInitStackSp
    let x := Input.ofSvmState ACC_MEM_LO s sbpfInitStackSp 8 priv
    let post : SvmState := { s with logs := s.logs ++ ["1 1 1 1 1"] }
    ∃ z : Output,
      MachineHalts dirInsns witnessRodata x z ∧
      z.retCode = 0 ∧
      z.finalHost = post.toMeta ∧
      post.logs = ["1 1 1 1 1"] ∧
      (∀ addr, ACC_MEM_LO.toNat ≤ addr.toNat → z.finalMem addr = post.mem addr) ∧
      (∀ n, (machineRun dirInsns witnessRodata n (initState x)).status ≠ .trapped) := by
  intro emptyChain m s priv x post
  obtain ⟨hRic, hMir, hNum⟩ := oneAcctTx_setup progId acctKey priv
    (FullReplayCertificate.directSpillPriv_below_acc directSpillLogCert)
  have hRun : SolanaM.runEntry (directSpillLogEntry x.ptr) s = (0, post) := by
    dsimp only [SolanaM.runEntry, directSpillLogEntry, Input.numAccounts, rawLoadU64, log64,
      sysLog64, Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, x, Input.ofSvmState]
    rw [hNum]
    rfl
  obtain ⟨z, hHalts, hRc, hHost, hMem, hNoTrap, _⟩ :=
    FullReplayCertificate.machineHalts_of_runEntry (fun _ _ h => h)
      (fun _ _ h => runtimeInputContract_abiObservation h) directSpillLogCert
      directSpillLogEntry dir_sourceCorr hRic rfl rfl hMir
      (show (8 : UInt64).toNat + witnessRodata.size ≤ STACK_MEM_LO.toNat from by decide)
      (defaultCpiHandler_respects_private _) (Or.inl (by decide)) hRun
  exact ⟨z, hHalts, hRc, hHost, rfl, hMem, hNoTrap⟩

end LeanSVM.Svm.FullReplayWitnessTest

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Svm.FullReplayWitnessTest."
