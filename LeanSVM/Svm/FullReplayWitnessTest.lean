/-
  LeanSVM.Svm.FullReplayWitnessTest (`lean-svm#110` H2b):
  Non-vacuous, kernel-verified end-to-end replay certificates closing ALL `#110` axes
  simultaneously (strictly `[propext, Classical.choice, Quot.sound]`):

  1. `cursorSpillLogCert : FullCursorReplayCertificate` (`cursorSpillLogEntry`):
     - `.cursorScratch` lowering with `rawStackAlloc 8` + `rawStoreU64` + `rawLoadU64`
       (stack-buffer read discharged via `allowedStackLoadNodes` & `liveStackAlloc_outside_lowerPrivate`)
     - Real active backend spill (`spillCount = 1`, `buf` VReg spilled via `stx [r10-24]` /
       reloaded via `ldx [r10-24]`, provably non-empty `cursorSpillPriv`)
     - Real 5-arg syscall (`sol_log_64_`) discharged via `hostSafePriv_of_pureLogSyscalls`
       (ZERO `noSyscalls_*` shortcuts)
     - Non-empty `.rodata` (`size = 8`, `rodataBase = 8`) discharged via
       `syscallPreservesRodata_of_pureSyscalls` and `ElfReplay.readback_universal`
     - Compiler-validator-free `LeanSVM.Svm.ChainRefines` + concrete 1-account Agave tx
       execution proving `MachineHalts`, `retCode = 0`, and observed `sol_log_64_` log `"1 1 1 1 1"`.

  2. `directSpillLogCert : FullReplayCertificate` (`directSpillLogEntry`):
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

private theorem step_star_eq {m ro s₀ s₁ st} (hd : MonoStep m ro s₀ s₁)
    (h : MonoStepStar m ro s₀ st) : st = s₀ ∨ MonoStepStar m ro s₁ st := by
  cases h with
  | refl => exact Or.inl rfl
  | step h1 hr => exact Or.inr (monoStep_deterministic h1 hd ▸ hr)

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
      defaultCpiHandler sbpfInitStackSp
    let x := Input.ofSvmState ACC_MEM_LO s s.stackSp 8 priv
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
    ByteArray.empty progId defaultCpiHandler sbpfInitStackSp priv
    (show (8 : UInt64).toNat + witnessRodata.size ≤ STACK_MEM_LO.toNat from by decide)
    sbpfInitStackSp_geometry (by simp) hSmall hNW hPrivAcc
  have hBase := serializeTxWithCpiSp_valid_input emptyChain [m] [] ByteArray.empty progId
    defaultCpiHandler sbpfInitStackSp (by simp) hSmall hNW
  have hNum : s.readU64 ACC_MEM_LO = 1 := by
    dsimp only [s, serializeTxWithRodata]
    rw [readU64_overlay_acc _ _ rfl, hBase.numAccsEq, hSpecs]
    rfl
  exact ⟨hOut.1, hOut.2, hNum⟩

/-! ## 1. Witness 1: `FullCursorReplayCertificate` (Spill + Stack-Buf Load + Syscall + `.rodata`) -/

/-- Cursor-ABI entrypoint: allocates an 8B stack buffer, loads `numAccounts`, stores it into
    the stack buffer, reloads it from the stack buffer, and logs it via 5-arg `sol_log_64_`. -/
def cursorSpillLogEntry : Entrypoint := fun input => do
  let buf ← rawStackAlloc 8
  let n ← Input.numAccounts input
  rawStoreU64 buf n
  let v ← rawLoadU64 buf
  log64 v v v v v
  pure ()

def curCode8 : MonoCode := .ret 8
def curCode7 : MonoCode := .letBind 8 (.ctor 0 [.erased, .erased]) curCode8
def curCode6 : MonoCode :=
  .letBind 7 (.externCall "sol_log_64_" [.var 6, .var 6, .var 6, .var 6, .var 6]) curCode7
def curCode5 : MonoCode := .letBind 6 (.proj 0 5) curCode6
def curCode4 : MonoCode := .letBind 5 (.app `LeanSVM.rawLoadU64 [.var 2, .erased]) curCode5
def curCode3 : MonoCode := .letBind 4 (.app `LeanSVM.rawStoreU64 [.var 2, .var 3, .erased]) curCode4
def curCode2 : MonoCode := .letBind 3 (.proj 0 21) curCode3
def curCode1b : MonoCode := .letBind 21 (.app `LeanSVM.rawLoadU64 [.var 0, .erased]) curCode2
def curCode1 : MonoCode := .letBind 2 (.proj 0 1) curCode1b
def curCode0 : MonoCode := .letBind 1 (.app `LeanSVM.rawStackAlloc [.lit (.uint64 8), .erased]) curCode1

def curMono : MonoProgram := ⟨`entry, [⟨`entry, [0], curCode0⟩]⟩

private theorem cursorSpillLogEntry_eval (ptr : Ptr) (s : SvmState) :
    let s1 : SvmState := { s with stackSp := s.stackSp - sourceAlign8 8 }
    let s2 : SvmState := s1.writeU64 s1.stackSp (s1.readU64 ptr)
    let v : UInt64 := s2.readU64 s1.stackSp
    SolanaM.runEntry (cursorSpillLogEntry ptr) s =
      (0, { s2 with logs := s2.logs ++ [s!"{v} {v} {v} {v} {v}"] }) := rfl

theorem cur_sourceCorr :
    SourceCorrespondenceOn RuntimeInputContract cursorSpillLogEntry curMono [] := by
  intro x s hi _ rc post hr
  have hMemEq : x.initMem = s.mem := hi.1
  have hSpEq : x.initStackSp = s.stackSp := hi.2.1
  have hHostEq : x.hostState = s.toMeta := hi.2.2
  rw [cursorSpillLogEntry_eval] at hr
  dsimp only at hr
  let sp1 : UInt64 := x.hostState.stackSp - sourceAlign8 8
  let s1 : SvmState := { s with stackSp := s.stackSp - sourceAlign8 8 }
  have hLoadN : s1.readU64 x.ptr = loadBytes x.initMem x.ptr .b8 :=
    readU64_eq_loadBytes x.initMem s1 x.ptr hMemEq
  let n : UInt64 := loadBytes x.initMem x.ptr .b8
  let s2 : SvmState := s1.writeU64 s1.stackSp n
  have hBufEq : s1.stackSp = sp1 := by
    dsimp only [s1, sp1]
    rw [hHostEq]
    rfl
  have hMem2 : s2.mem = storeBytes x.initMem sp1 .b8 n := by
    dsimp only [s2]
    rw [hBufEq, CompileProofs.svmState_writeU64_eq_storeBytes]
    simp only [s1, hMemEq]
  have hLoadV : s2.readU64 s1.stackSp = loadBytes (storeBytes x.initMem sp1 .b8 n) sp1 .b8 := by
    rw [hBufEq]
    exact readU64_eq_loadBytes _ s2 sp1 hMem2.symm
  let v : UInt64 := loadBytes (storeBytes x.initMem sp1 .b8 n) sp1 .b8
  have hEqPost : (0, { s2 with logs := s2.logs ++ [s!"{v} {v} {v} {v} {v}"] }) = (rc, post) := by
    simpa only [s1, s2, n, v, hLoadN, hLoadV] using hr
  cases hEqPost
  let mem2 := storeBytes x.initMem sp1 .b8 n
  let host1 : CompileProofs.SvmMeta := { x.hostState with stackSp := sp1 }
  let host2 : CompileProofs.SvmMeta := { host1 with logs := host1.logs ++ [s!"{v} {v} {v} {v} {v}"] }
  have hSteps : MonoStepStar curMono [] (MonoState.init curMono x) (.halted ⟨0, mem2, host2⟩) :=
    .step (.letVal rfl)
      (.step (.letVal rfl)
        (.step (.letVal rfl)
          (.step (.letVal rfl)
            (.step (.letVal rfl)
              (.step (.letVal rfl)
                (.step (.letVal rfl)
                  (.step (.letVal rfl)
                    (.step (.letVal rfl)
                      (.step (.retTop rfl) (.refl _))))))))))
  have hMetaEq : host2 = ({ s2 with logs := s2.logs ++ [s!"{v} {v} {v} {v} {v}"] }).toMeta := by
    dsimp only [host2, host1, s2, s1, sp1]
    rw [hHostEq]
    rfl
  exact ⟨⟨0, mem2, host2⟩, hSteps, OutputRep.of_exact rfl hMetaEq hMem2.symm⟩

def curBlock : Block :=
  { id := 0, params := #[],
    stmts := #[
      .stackAddr 1 (-8),
      .load .b8 2 0 0,
      .store .b8 1 0 2,
      .load .b8 3 1 0,
      .syscall none "sol_log_64_" #[3, 3, 3, 3, 3],
      .constImm 4 0 ],
    term := .ret 4 }

def curFunc : Func :=
  { name := "entry", labelPrefix := "entry", isEntry := true, params := #[0],
    nextVReg := 5, stackAllocBytes := 16, blocks := #[curBlock] }

def curProg : Program :=
  { entry := curFunc, helpers := #[], rodata := witnessRodata }

def curLowerCert : LowerCertificate.LowerCert :=
  ⟨#[⟨0, curCode0, ⟨none, 0, 0⟩, [(0, .reg 0)], [], some 0, .mem, [1], .direct none⟩,
     ⟨1, curCode1, ⟨none, 0, 1⟩, [(0, .reg 0), (1, .ctorTag 0 [.reg 1, .erased])], [], some 0,
      .layout, [2], .direct none⟩,
     ⟨2, curCode1b, ⟨none, 0, 1⟩, [(0, .reg 0), (2, .reg 1)], [], some 0, .mem, [3], .direct none⟩,
     ⟨3, curCode2, ⟨none, 0, 2⟩, [(2, .reg 1), (21, .ctorTag 0 [.reg 2, .erased])], [], some 0,
      .layout, [4], .direct none⟩,
     ⟨4, curCode3, ⟨none, 0, 2⟩, [(2, .reg 1), (3, .reg 2)], [], some 0, .mem, [5], .direct none⟩,
     ⟨5, curCode4, ⟨none, 0, 3⟩, [(2, .reg 1), (4, .ctorTag 0 [.erased, .erased])], [], some 0,
      .mem, [6], .direct none⟩,
     ⟨6, curCode5, ⟨none, 0, 4⟩, [(5, .ctorTag 0 [.reg 3, .erased])], [], some 0,
      .layout, [7], .direct none⟩,
     ⟨7, curCode6, ⟨none, 0, 4⟩, [(6, .reg 3)], [], some 0, .syscall, [8], .direct none⟩,
     ⟨8, curCode7, ⟨none, 0, 5⟩, [], [], some 0, .layout, [9], .direct none⟩,
     ⟨9, curCode8, ⟨none, 0, 5⟩, [(8, .ctorTag 0 [.erased, .erased])], [], some 0, .ret, [],
      .direct none⟩], 0, #[]⟩

def curLowerReplay : LowerProgramReplay .cursorScratch :=
  ⟨curMono, [], curProg, curLowerCert,
   CheckedRegFacts.ofParts curProg (LowerRegFacts.computeRegFacts curProg)
     (by decide) (by decide) [] rfl,
   CheckedNarrowFacts.ofParts curProg (LowerNarrowMask.computeNarrowFacts curProg)
     (by decide) (by decide) [] rfl,
   by decide, by decide, by decide, by decide, by decide, by decide, by decide,
   ⟨none, by decide⟩, [], rfl, by decide⟩

def curOptReplay : OptProgramReplay :=
  ⟨curProg, curProg, ⟨[], #[], []⟩, FunctionOptReplay.refl curFunc, [],
   rfl, rfl, rfl, rfl, rfl, rfl, checkPrunedHelpers_of_eq rfl, rfl⟩

/-- `curFuncCert` genuinely spills VReg `1` (`buf`) to `.stack (-24)` (`spillCount = 1`,
    `totalStackBytes = 24`, `stackAllocBytes = 16`). -/
def curFuncCert : FuncCert :=
  let locs : Std.HashMap VReg Loc :=
    (((((({} : Std.HashMap VReg Loc).insert 0 (.reg .r1)).insert 1 (.stack (-24))).insert 2
      (.reg .r2)).insert 3 (.reg .r3)).insert 4 (.imm 0))
  ⟨curFunc, ⟨locs, #[curBlock], 24, 1, false⟩, [(0, [])], [(0, [])]⟩

def curInsns : Array Insn :=
  #[.label "entrypoint", .alu64Reg .mov .r0 .r10, .alu64Imm .add .r0 (-8),
    .stx .b8 .r10 .r0 (-24), .ldx .b8 .r2 .r1 0, .ldx .b8 .r0 .r10 (-24),
    .stx .b8 .r0 .r2 0, .ldx .b8 .r3 .r10 (-24), .ldx .b8 .r3 .r3 0,
    .alu64Reg .mov .r1 .r3, .alu64Reg .mov .r2 .r3, .alu64Reg .mov .r4 .r3,
    .alu64Reg .mov .r5 .r3, .callSyscall "sol_log_64_", .alu64Imm .mov .r0 0, .exit]

def curMachReplay : MachineReplay :=
  let br : BlockReplay := ⟨curProg, ⟨curInsns, curFuncCert, 0, curBlock, 0,
    Nat.zero_le _, by cbv, by cbv, by cbv⟩, by cbv, by cbv⟩
  ⟨curProg, curInsns,
   ⟨curProg, curInsns, curFunc, curFuncCert, 0, rfl, rfl, rfl,
    by cbv, rfl, by cbv, by cbv, by cbv, by cbv, by cbv, by cbv, [br],
    fun _ hbr => by
      cases List.mem_singleton.mp hbr
      exact ⟨rfl, rfl, rfl, rfl⟩,
    fun b hb => by
      change b ∈ [curBlock] ++ [curBlock] at hb
      simp only [List.mem_append, or_self, List.mem_singleton] at hb
      exact ⟨br, List.mem_cons_self .., hb.symm⟩⟩,
   [], by cbv, rfl, rfl, rfl, rfl, rfl, rfl, trivial, by cbv⟩

def curLabels : LabelTableWitness := ⟨curInsns.toList, [], 0, [("entrypoint", 0)], 15, rfl⟩

def curText : TextChunkWitness curLabels.finalLabels 8 8 :=
  ⟨curInsns.toList, 0, 15,
   match encodeSegment [("entrypoint", 0)] 8 8 0 curInsns.toList with
   | .ok (b, _) => b | .error _ => ByteArray.empty, rfl⟩

def curElf : ByteArray :=
  ElfReplay.elfHeaderPrefix witnessRodata curText.bytes.size ++ curText.bytes ++
    ElfReplay.elfSectionSuffix witnessRodata curText.bytes.size

def curElfReplay : ElfReplay curInsns witnessRodata curElf :=
  ⟨curLabels, curText, rfl, rfl, rfl, rfl, rfl, rfl⟩

def curShaChunk : SHA256Chunk :=
  ⟨Verify.sha256Pad curElf.data.toList, (curElf.data.toList.length + 72) / 64,
   Verify.sha256InitState,
   Verify.sha256CompressBlocks _ (Verify.sha256Pad curElf.data.toList) Verify.sha256InitState,
   sha256Pad_length _, rfl⟩

def curBundle : CursorReplayBundle :=
  ⟨⟨0, 128, 0, []⟩,
   ⟨#[⟨0, none⟩, ⟨-8, none⟩, ⟨-8, none⟩, ⟨-8, none⟩, ⟨-8, none⟩, ⟨-8, none⟩, ⟨-8, none⟩,
      ⟨-8, none⟩, ⟨-8, none⟩, ⟨-8, none⟩], []⟩,
   ⟨-56, -96, 40, 112⟩,
   ⟨[2], [], [], [5], []⟩⟩

/-- Complete kernel-checked `FullCursorReplayCertificate` with active backend spill
    (`spillCount = 1`), stack-buffer store+load (`allowedStackLoadNodes = [5]`),
    real 5-arg syscall (`sol_log_64_`), and non-empty `.rodata` (`size = 8`). -/
def cursorSpillLogCert : FullCursorReplayCertificate :=
  let dig := ByteArray.mk (Verify.sha256StateToBytes curShaChunk.finalState).toArray
  ⟨curLowerReplay, curOptReplay, rfl, curMachReplay, rfl,
   curElf, curElfReplay,
   curElfReplay.readback_universal (by decide) (by decide) (by decide),
   dig, ⟨curShaChunk, rfl, rfl, rfl⟩, curElf.size, CertificateSHA256.toHex dig, rfl, rfl,
   curBundle, by decide +kernel, by decide, by decide,
   ⟨0x200000000,
    { blocks := [(0, { entries := [(0, .inputPtr 0 0)] })],
      summary := ⟨#[0], { entries := [(0, .inputPtr 0 0)] }, .const 0, [], [], false, false, .unknown, .unknown⟩ },
    [], false, none⟩,
   by decide, 0, rfl, rfl,
   fun _ _ _ _ _ => HostSafeCert.syscallPreservesRodata_of_checkHostSafePure (by decide),
   fun _ _ _ _ _ _ => HostSafeCert.hostSafe_of_checkHostSafePure (by decide)⟩

theorem cursor_spill_rodata_nonvacuous :
    cursorSpillLogCert.machineReplay.entryReplay.fc.alloc.spillCount = 1 ∧
    cursorSpillLogCert.optReplay.optProg.rodata.size = 8 ∧
    ∃ a, cursorSpillPriv curProg curBundle.frame curMachReplay sbpfInitStackSp a := by
  refine ⟨rfl, rfl, sbpfInitStackSp + Proofs.signExt16 (-24), ?_⟩
  refine ⟨0, curFuncCert, 0, ⟨by decide, by decide, by
      simp [nodeCerts]
      rfl⟩,
    -24, 0, by decide, by decide, by decide, ?_⟩
  change sbpfInitStackSp + Proofs.signExt16 (-24) =
    (sbpfInitStackSp + 4096 * UInt64.ofNat 0) + Proofs.signExt16 (-24) + UInt64.ofNat 0
  decide

private theorem curNode_id5_of_code4 {nd : LowerNode}
    (hMem : nd ∈ curLowerCert.nodes.toList) (hCode : nd.srcCode = curCode4) :
    nd.id = 5 := by
  have hAll :
      (curLowerCert.nodes.toList.all fun n => !(n.srcCode == curCode4) || n.id == 5) = true := by
    decide
  have h := List.all_eq_true.mp hAll nd hMem
  simp only [hCode, beq_self_eq_true, Bool.not_true, Bool.false_or, beq_iff_eq] at h
  exact h

private theorem evalRhs_cur_load (e : MonoEnv) (mc : MonoMach)
    (v : MonoVar) (ptr : Ptr) (hV : e.vars v = some (.scalar ptr)) :
    evalRhs curMono [] e mc (.app `LeanSVM.rawLoadU64 [.var v, .erased]) =
      .val (okVal (.scalar (loadBytes mc.mem ptr .b8))) mc := by
  simp only [evalRhs, evalAtoms, evalAtom, hV, Bind.bind, Option.bind, Pure.pure,
    findDecl, curMono, List.find?, evalPrim, evalMemPrim, loadOps, List.lookup, rtArgs,
    List.length_cons, List.length_nil]
  rfl

private theorem evalRhs_cur_store (e : MonoEnv) (mc : MonoMach)
    (vp vv : MonoVar) (ptr val : UInt64)
    (hP : e.vars vp = some (.scalar ptr)) (hV : e.vars vv = some (.scalar val)) :
    evalRhs curMono [] e mc (.app `LeanSVM.rawStoreU64 [.var vp, .var vv, .erased]) =
      .val (okVal .erased) { mc with mem := storeBytes mc.mem ptr .b8 val } := by
  simp only [evalRhs, evalAtoms, evalAtom, hP, hV, Bind.bind, Option.bind, Pure.pure,
    findDecl, curMono, List.find?, evalPrim, evalMemPrim, loadOps, storeOps, List.lookup, rtArgs,
    List.length_cons, List.length_nil]
  rfl

private theorem evalRhs_cur_log64 (e : MonoEnv) (mc : MonoMach)
    (vv : MonoVar) (val : UInt64) (hV : e.vars vv = some (.scalar val)) :
    evalRhs curMono [] e mc
        (.externCall "sol_log_64_" [.var vv, .var vv, .var vv, .var vv, .var vv]) =
      .val (.scalar 0)
        { mc with host :=
            { mc.host with logs := mc.host.logs ++ [s!"{val} {val} {val} {val} {val}"] } } := by
  simp only [evalRhs, evalAtoms, evalAtom, hV, Bind.bind, Option.bind, Pure.pure,
    sysArgs, ProgramCallRefinement.log64_call]

private theorem cur_srcObs (x : Input) (s : SvmState)
    (hRic : RuntimeInputContract x s) (hSp : x.initStackSp = sbpfInitStackSp) :
    CursorSourceObligations curBundle curLowerReplay.ctx x := by
  let sp1 : UInt64 := sbpfInitStackSp - sourceAlign8 8
  obtain ⟨n, hn⟩ : ∃ n : UInt64, loadBytes x.initMem x.ptr .b8 = n := ⟨_, rfl⟩
  obtain ⟨mem2, hmem2⟩ : ∃ m : UInt64 → UInt8, storeBytes x.initMem sp1 .b8 n = m := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : UInt64, loadBytes mem2 sp1 .b8 = v := ⟨_, rfl⟩
  let host1 : CompileProofs.SvmMeta := { x.hostState with stackSp := sp1 }
  let host2 : CompileProofs.SvmMeta := { host1 with logs := host1.logs ++ [s!"{v} {v} {v} {v} {v}"] }
  have hH : x.hostState.stackSp = sbpfInitStackSp := hRic.inputRep.host_stackSp.trans hSp
  let mc0 : MonoMach := ⟨x.initMem, x.hostState⟩
  let mc1 : MonoMach := ⟨x.initMem, host1⟩
  let mc2 : MonoMach := ⟨mem2, host1⟩
  let mc3 : MonoMach := ⟨mem2, host2⟩
  let e0 := MonoEnv.empty.bind 0 (.scalar x.ptr)
  let e1 := e0.bind 1 (okVal (.scalar sp1))
  let e2 := e1.bind 2 (.scalar sp1)
  let e3 := e2.bind 21 (okVal (.scalar n))
  let e4 := e3.bind 3 (.scalar n)
  let e5 := e4.bind 4 (okVal .erased)
  let e6 := e5.bind 5 (okVal (.scalar v))
  let e7 := e6.bind 6 (.scalar v)
  let e8 := e7.bind 7 (.scalar 0)
  let e9 := e8.bind 8 (.ctor 0 [.erased, .erased])
  let st0 : MonoState := .running curCode0 e0 [] mc0
  let st1 : MonoState := .running curCode1 e1 [] mc1
  let st2 : MonoState := .running curCode1b e2 [] mc1
  let st3 : MonoState := .running curCode2 e3 [] mc1
  let st4 : MonoState := .running curCode3 e4 [] mc1
  let st5 : MonoState := .running curCode4 e5 [] mc2
  let st6 : MonoState := .running curCode5 e6 [] mc2
  let st7 : MonoState := .running curCode6 e7 [] mc2
  let st8 : MonoState := .running curCode7 e8 [] mc3
  let st9 : MonoState := .running curCode8 e9 [] mc3
  let stH : MonoState := .halted ⟨0, mem2, host2⟩
  have hInit : MonoState.init curMono x = st0 := by
    rfl
  have h01 : MonoStep curMono [] st0 st1 := .letVal (by
    show RhsOut.val (okVal (.scalar (x.hostState.stackSp - sourceAlign8 8)))
      ⟨x.initMem, { x.hostState with stackSp := x.hostState.stackSp - sourceAlign8 8 }⟩ = _
    rw [hH])
  have h12 : MonoStep curMono [] st1 st2 := .letVal rfl
  have h23 : MonoStep curMono [] st2 st3 := .letVal (by
    rw [evalRhs_cur_load e2 mc1 0 x.ptr rfl, hn])
  have h34 : MonoStep curMono [] st3 st4 := .letVal rfl
  have h45 : MonoStep curMono [] st4 st5 := .letVal (by
    rw [evalRhs_cur_store e4 mc1 2 3 sp1 n rfl rfl, hmem2])
  have h56 : MonoStep curMono [] st5 st6 := .letVal (by
    rw [evalRhs_cur_load e5 mc2 2 sp1 rfl, hv])
  have h67 : MonoStep curMono [] st6 st7 := .letVal rfl
  have h78 : MonoStep curMono [] st7 st8 := .letVal (by
    rw [evalRhs_cur_log64 e7 mc2 6 v rfl])
  have h89 : MonoStep curMono [] st8 st9 := .letVal rfl
  have h9h : MonoStep curMono [] st9 stH := .retTop rfl
  have hReach : ∀ st, MonoStepStar curMono [] (MonoState.init curMono x) st →
      st = st0 ∨ st = st1 ∨ st = st2 ∨ st = st3 ∨ st = st4 ∨ st = st5 ∨
      st = st6 ∨ st = st7 ∨ st = st8 ∨ st = st9 ∨ st = stH := fun st hst =>
    (step_star_eq h01 (hInit ▸ hst)).imp id fun h =>
    (step_star_eq h12 h).imp id fun h =>
    (step_star_eq h23 h).imp id fun h =>
    (step_star_eq h34 h).imp id fun h =>
    (step_star_eq h45 h).imp id fun h =>
    (step_star_eq h56 h).imp id fun h =>
    (step_star_eq h67 h).imp id fun h =>
    (step_star_eq h78 h).imp id fun h =>
    (step_star_eq h89 h).imp id fun h =>
    (step_star_eq h9h h).imp id fun h => by
      cases h with
      | refl => rfl
      | step hX _ =>
        dsimp only [stH] at hX
        cases hX
  have hr0 : ReachableAllocNode curLowerReplay.ctx x 0 [] st0 := .init hInit rfl rfl hRic.inputRep.host_stackSp
  have hr1 : ReachableAllocNode curLowerReplay.ctx x 1 [] st1 :=
    .stepLocal hr0 h01 rfl List.mem_cons_self rfl rfl
  have hr2 : ReachableAllocNode curLowerReplay.ctx x 2 [] st2 :=
    .stepLocal hr1 h12 rfl List.mem_cons_self rfl rfl
  have hr3 : ReachableAllocNode curLowerReplay.ctx x 3 [] st3 :=
    .stepLocal hr2 h23 rfl List.mem_cons_self rfl rfl
  have hr4 : ReachableAllocNode curLowerReplay.ctx x 4 [] st4 :=
    .stepLocal hr3 h34 rfl List.mem_cons_self rfl rfl
  have hr5 : ReachableAllocNode curLowerReplay.ctx x 5 [] st5 :=
    .stepLocal hr4 h45 rfl List.mem_cons_self rfl rfl
  have hr6 : ReachableAllocNode curLowerReplay.ctx x 6 [] st6 :=
    .stepLocal hr5 h56 rfl List.mem_cons_self rfl rfl
  have hr7 : ReachableAllocNode curLowerReplay.ctx x 7 [] st7 :=
    .stepLocal hr6 h67 rfl List.mem_cons_self rfl rfl
  have hr8 : ReachableAllocNode curLowerReplay.ctx x 8 [] st8 :=
    .stepLocal hr7 h78 rfl List.mem_cons_self rfl rfl
  have hr9 : ReachableAllocNode curLowerReplay.ctx x 9 [] st9 :=
    .stepLocal hr8 h89 rfl List.mem_cons_self rfl rfl
  have hSp0 : sbpfInitStackSp.toNat - 40 ≤ sbpfInitStackSp.toNat ∧
      sbpfInitStackSp.toNat ≤ sbpfInitStackSp.toNat ∧ sbpfInitStackSp.toNat % 8 = 0 := by decide
  have hSp1 : sbpfInitStackSp.toNat - 40 ≤ sp1.toNat ∧
      sp1.toNat ≤ sbpfInitStackSp.toNat ∧ sp1.toNat % 8 = 0 := by decide
  refine ⟨fun _ _ _ _ hs => ?_, fun st hst _ _ _ _ hm => ?_, fun st hst => ?_,
    fun _ _ => extraSyscallSafe_nil rfl _ _⟩
  · rcases hReach _ hs with h | h | h | h | h | h | h | h | h | h | h
    · exact ⟨0, [], h ▸ hr0⟩
    · exact ⟨1, [], h ▸ hr1⟩
    · exact ⟨2, [], h ▸ hr2⟩
    · exact ⟨3, [], h ▸ hr3⟩
    · exact ⟨4, [], h ▸ hr4⟩
    · exact ⟨5, [], h ▸ hr5⟩
    · exact ⟨6, [], h ▸ hr6⟩
    · exact ⟨7, [], h ▸ hr7⟩
    · exact ⟨8, [], h ▸ hr8⟩
    · exact ⟨9, [], h ▸ hr9⟩
    · exact absurd h (by simp [stH])
  · rcases hReach st hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨_, _, _, rfl⟩ := MonoState.running.inj hm
      rw [show x.hostState.stackSp = sbpfInitStackSp from hH, hSp]
      exact hSp0
    · obtain ⟨_, _, _, rfl⟩ := MonoState.running.inj hm
      rw [hSp]
      exact hSp1
    · obtain ⟨_, _, _, rfl⟩ := MonoState.running.inj hm
      rw [hSp]
      exact hSp1
    · obtain ⟨_, _, _, rfl⟩ := MonoState.running.inj hm
      rw [hSp]
      exact hSp1
    · obtain ⟨_, _, _, rfl⟩ := MonoState.running.inj hm
      rw [hSp]
      exact hSp1
    · obtain ⟨_, _, _, rfl⟩ := MonoState.running.inj hm
      rw [hSp]
      exact hSp1
    · obtain ⟨_, _, _, rfl⟩ := MonoState.running.inj hm
      rw [hSp]
      exact hSp1
    · obtain ⟨_, _, _, rfl⟩ := MonoState.running.inj hm
      rw [hSp]
      exact hSp1
    · obtain ⟨_, _, _, rfl⟩ := MonoState.running.inj hm
      rw [hSp]
      exact hSp1
    · obtain ⟨_, _, _, rfl⟩ := MonoState.running.inj hm
      rw [hSp]
      exact hSp1
    · exact absurd hm (by simp [stH])
  · refine ⟨fun nd hNd dst fn args body e ks mc w addr hm hC hLk hArg => ?_,
            fun _ _ _ _ _ _ _ _ _ _ _ hm hC _ => ?_⟩
    · rcases hReach st hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · cases (MonoState.running.inj hm).1.trans hC
        rw [show loadOps.lookup `LeanSVM.rawStackAlloc = none from by decide] at hLk
        cases hLk
      · cases (MonoState.running.inj hm).1.trans hC
      · obtain ⟨hCode, hEnv, _, _⟩ := MonoState.running.inj hm
        cases hCode.trans hC
        have hw : w = .b8 := Option.some.inj (hLk.symm.trans (by decide))
        subst hw
        subst hEnv
        have hEv : ([MonoAtom.var 0, .erased].head?.bind (evalAtom e2)) = some (.scalar x.ptr) :=
          rfl
        cases hEv.symm.trans hArg
        rw [hRic.ptrEq]
        exact Or.inl ⟨by decide, by decide⟩
      · cases (MonoState.running.inj hm).1.trans hC
      · cases (MonoState.running.inj hm).1.trans hC
        rw [show loadOps.lookup `LeanSVM.rawStoreU64 = none from by decide] at hLk
        cases hLk
      · obtain ⟨hCode, hEnv, _, _⟩ := MonoState.running.inj hm
        have hId5 : nd.id = 5 := curNode_id5_of_code4 hNd hCode.symm
        cases hCode.trans hC
        have hw : w = .b8 := Option.some.inj (hLk.symm.trans (by decide))
        subst hw
        subst hEnv
        have hEv : ([MonoAtom.var 2, .erased].head?.bind (evalAtom e5)) = some (.scalar sp1) :=
          rfl
        cases hEv.symm.trans hArg
        refine Or.inr ⟨by rw [hId5]
                          decide, ?_⟩
        exact ⟨0, curLowerCert.nodes[0], 1, .lit (.uint64 8), 8, [.erased], curCode1, e0, [], mc0,
          st1, rfl, rfl, rfl, by decide, by
            change MonoStepStar curMono [] (MonoState.init curMono x) st0
            rw [hInit]
            exact .refl _, h01,
          .step h12 (.step h23 (.step h34 (.step h45 (.refl _)))),
          show (sourceAlign8 8).toNat ≤ x.hostState.stackSp.toNat from hH ▸ by decide,
          show (x.hostState.stackSp - sourceAlign8 8).toNat ≤ sp1.toNat from hH ▸ Nat.le_refl _,
          show sp1.toNat + 8 ≤ x.hostState.stackSp.toNat from hH ▸ by decide⟩
      · cases (MonoState.running.inj hm).1.trans hC
      · cases (MonoState.running.inj hm).1.trans hC
      · cases (MonoState.running.inj hm).1.trans hC
      · cases (MonoState.running.inj hm).1.trans hC
      · exact absurd hm (by simp [stH])
    · rcases hReach st hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · cases (MonoState.running.inj hm).1.trans hC
      · cases (MonoState.running.inj hm).1.trans hC
      · cases (MonoState.running.inj hm).1.trans hC
      · cases (MonoState.running.inj hm).1.trans hC
      · cases (MonoState.running.inj hm).1.trans hC
      · cases (MonoState.running.inj hm).1.trans hC
      · cases (MonoState.running.inj hm).1.trans hC
      · have hEq := (MonoState.running.inj hm).1.trans hC
        injection hEq with _ hRhs _
        injection hRhs with hSym _
        exact absurd hSym (by decide)
      · cases (MonoState.running.inj hm).1.trans hC
      · cases (MonoState.running.inj hm).1.trans hC
      · exact absurd hm (by simp [stH])

/-- Zero-premise compiler-discharged `ChainRefines` for `cursorSpillLogEntry`
    (with active spill, stack-buffer load, `sol_log_64_`, and non-empty `.rodata`). -/
theorem cursorSpillLog_chainRefines :
    LeanSVM.Svm.ChainRefines curElf curText.bytes witnessRodata 8
      (fun cpi => cpi = defaultCpiHandler) cursorSpillLogEntry :=
  cursorSpillLogCert.toChainRefines cursorSpillLogEntry (fun cpi => cpi = defaultCpiHandler)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun cpi hEq => hEq ▸ defaultCpiHandler_respects_private _)
    cur_sourceCorr
    (fun x s hRic hSp => cur_srcObs x s hRic hSp)
    (fun _ s _ _ _ hErr => by
      dsimp only [cursorSpillLogEntry, Input.numAccounts, rawStackAlloc, rawLoadU64, rawStoreU64,
        log64, sysLog64, Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure] at hErr
      cases hErr)

private theorem writeU64_logs (s : SvmState) (addr val : UInt64) :
    (s.writeU64 addr val).logs = s.logs := by
  simp only [SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8]

private theorem cursorSpillLogEntry_of_readU64 {s : SvmState} {ptr sp0 n : UInt64}
    (hSp : s.stackSp = sp0) (hNum : s.readU64 ptr = n) :
    let sp1 := sp0 - sourceAlign8 8
    SolanaM.runEntry (cursorSpillLogEntry ptr) s =
      (0, { ({ s with stackSp := sp1 }).writeU64 sp1 n with
            logs := s.logs ++ [s!"{n} {n} {n} {n} {n}"] }) := by
  intro sp1
  let s1 : SvmState := { s with stackSp := sp1 }
  let s2 : SvmState := s1.writeU64 sp1 n
  have hRd : s2.readU64 sp1 = n := SvmState.readU64_writeU64_same s1 sp1 n
  have hLg : s2.logs = s.logs := writeU64_logs s1 sp1 n
  have hA : cursorSpillLogEntry ptr s =
      (do
        let v ← rawLoadU64 sp1
        log64 v v v v v
        pure ()) s2 := by
    have hN : s1.readU64 ptr = n := hNum
    unfold cursorSpillLogEntry Input.numAccounts rawStackAlloc rawStoreU64
    simp only [Bind.bind, SolanaM.bind]
    rw [hSp]
    change (do
      let v ← rawLoadU64 sp1
      log64 v v v v v
      pure ()) (s1.writeU64 sp1 (s1.readU64 ptr)) = _
    rw [hN]
    rfl
  unfold SolanaM.runEntry
  rw [hA]
  dsimp only [rawLoadU64, Bind.bind, SolanaM.bind]
  rw [hRd]
  dsimp only [log64, sysLog64, Pure.pure, SolanaM.pure]
  rw [hLg]

/-- Concrete 1-account Agave-serialized execution for `cursorSpillLogCert`:
    proves `MachineHalts`, `retCode = 0`, exact `observeHost` with observed `sol_log_64_`
    output `"1 1 1 1 1"`, and fault freedom. -/
theorem cursorSpillLog_concrete_tx_halts (progId acctKey : Pubkey) :
    let emptyChain : Chain := { accts := fun _ => none }
    let m : TxAccMeta := { key := acctKey, isWritable := false }
    let s := serializeTxWithRodata 8 witnessRodata emptyChain [m] [] ByteArray.empty progId
      defaultCpiHandler sbpfInitStackSp
    let priv := cursorSpillPriv curProg curBundle.frame curMachReplay sbpfInitStackSp
    let x := Input.ofSvmState ACC_MEM_LO s s.stackSp 8 priv
    let sp1 := sbpfInitStackSp - sourceAlign8 8
    let post : SvmState :=
      { ({ s with stackSp := sp1 }).writeU64 sp1 1 with
        logs := s.logs ++ ["1 1 1 1 1"] }
    ∃ z : Output,
      MachineHalts curInsns witnessRodata x z ∧
      z.retCode = 0 ∧
      observeHost z.finalHost = observeHost post.toMeta ∧
      post.logs = ["1 1 1 1 1"] ∧
      (∀ addr, ACC_MEM_LO.toNat ≤ addr.toNat → z.finalMem addr = post.mem addr) ∧
      (∀ n, (machineRun curInsns witnessRodata n (initState x)).status ≠ .trapped) := by
  intro emptyChain m s priv x sp1 post
  obtain ⟨hRic, hMir, hNum⟩ := oneAcctTx_setup progId acctKey priv
    cursorSpillLogCert.cursorSpillPriv_below_acc
  have hRun : SolanaM.runEntry (cursorSpillLogEntry x.ptr) s = (0, post) :=
    cursorSpillLogEntry_of_readU64 rfl hNum
  obtain ⟨z, hHalts, hRc, hHost, hMem, hNoTrap, _⟩ :=
    cursorSpillLogCert.machineHalts_of_runEntry (fun _ _ h => h)
      (fun _ _ h => runtimeInputContract_abiObservation h) cursorSpillLogEntry cur_sourceCorr
      hRic ⟨rfl, rfl, hMir,
        show (8 : UInt64).toNat + witnessRodata.size ≤ STACK_MEM_LO.toNat from by decide,
        defaultCpiHandler_respects_private _⟩
      (cur_srcObs (abiObservationInput x) s (runtimeInputContract_abiObservation hRic) rfl) hRun
  exact ⟨z, hHalts, hRc, hHost, rfl, hMem, hNoTrap⟩

/-! ## 2. Witness 2: Direct-ABI `FullReplayCertificate` (Spill + Syscall + `.rodata`) -/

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
    rw [hi.2.2]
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
      defaultCpiHandler sbpfInitStackSp
    let priv := directSpillPriv dirProg dirFrameCert dirMachReplay sbpfInitStackSp
    let x := Input.ofSvmState ACC_MEM_LO s s.stackSp 8 priv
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
