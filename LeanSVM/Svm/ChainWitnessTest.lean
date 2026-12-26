/-
  LeanSVM.Svm.ChainWitnessTest (`lean-svm#129`):
  Non-vacuity witness instantiating `FullCursorReplayCertificate.toChainRefines` for an
  input-reading program (`readInputEntry`, which loads `Input.numAccounts input` via `rawLoadU64 input`, and
  succeeds iff `numAccounts == 0` else fails with error code 1).

  Also formally proves `readInput_old_hSrcObs_unsatisfiable` (showing that quantifying
  `CursorSourceObligations` over unconstrained `x : Input` with free `x.ptr` was provably false)
  and exercises both `ChainRefines.okRefines` (0 accounts -> `retCode = 0`) and
  `ChainRefines.errRefines` (1 account -> `retCode = 1`) on real Agave-serialized transactions.
-/
import LeanSVM.Compiler.StrictElfDischargeCursor
import LeanSVM.Verify.Hygiene

set_option autoImplicit false

namespace LeanSVM.Svm.ChainWitnessTest

open LeanSVM SBPF Verify Compiler Proofs LowerObservation LowerSource LowerSemantics
open EntrypointSemantics LowerProofs LowerCertificate LowerScratchObs LowerABIEndToEnd
open LowerCursorDisplaced LowerStackAlloc ProgramRefinement ProgramMachine ProgramEndToEnd
open ProgramBlockRefinement ProgramCallRefinement CertifiedElf CertifiedEmission
open CertifiedAdmissibility CertificateSHA256 CertificateSHA256Chunks ExecutionContract
open RuntimeFrameSafety SpillReachability RuntimeHostSafety RuntimeHostHandlers
open LowerSyscallFraming LowerProgramReplay LowerFactsReplay OptimizeReplay MachineReplay
open ElfReplay LowerReachSafety LowerReachAlloc LowerReachClock LowerReachEndToEnd
open StrictElfDischarge StrictElfDischargeCursor CheckedProgramAuto LeanSVM.Svm

/-! ## 1. Input-Reading Entrypoint & `MonoProgram` -/

/-- Input-reading entrypoint: reads `Input.numAccounts input` (`rawLoadU64 input`), and returns `pure ()` iff
    `numAccounts == 0` (otherwise fails with error code `1`). -/
def readInputEntry : Entrypoint := fun input => do
  let n ← Input.numAccounts input
  if n == 0 then pure () else SolanaM.fail 1

def readInputCodeOk : MonoCode :=
  .letBind 4 (.ctor 0 [.erased, .erased]) (.ret 4)

def readInputCodeErr : MonoCode :=
  .letBind 5 (.atom (.lit (.uint64 1))) (.ret 5)

def readInputCode2 : MonoCode :=
  .cases 3 [(0, [], readInputCodeOk)] (some readInputCodeErr)

def readInputCode1 : MonoCode :=
  .letBind 3 (.proj 0 2) readInputCode2

def readInputCode0 : MonoCode :=
  .letBind 2 (.app `LeanSVM.rawLoadU64 [.var 0, .erased]) readInputCode1

def readInputMono : MonoProgram :=
  ⟨`entry, [⟨`entry, [0], readInputCode0⟩]⟩

private theorem readU64_eq_loadBytes (mem : UInt64 → UInt8) (s : SvmState) (ptr : Ptr)
    (hMem : mem = s.mem) :
    s.readU64 ptr = loadBytes mem ptr .b8 := by
  subst hMem
  exact CompileProofs.svmState_readU64_eq_loadBytes s ptr

private theorem casesTarget_zero (e : MonoEnv) (v : UInt64) (hv : v = 0)
    (hVar : e.vars 3 = some (.scalar v)) :
    casesTarget e 3 [(0, [], readInputCodeOk)] (some readInputCodeErr) =
      some (e, readInputCodeOk) := by
  simp only [casesTarget, hVar, hv]
  rfl

private theorem casesTarget_nonzero (e : MonoEnv) (v : UInt64) (hv : v ≠ 0)
    (hVar : e.vars 3 = some (.scalar v)) :
    casesTarget e 3 [(0, [], readInputCodeOk)] (some readInputCodeErr) =
      some (e, readInputCodeErr) := by
  have hNe : v.toNat ≠ 0 := fun h0 => hv (UInt64.toNat_inj.mp h0)
  have hNz : (0 == v.toNat) = false := beq_false_of_ne hNe.symm
  simp only [casesTarget, selectAlt, hVar, List.find?, hNz, Option.map]

/-- `SourceCorrespondenceOn RuntimeInputContract` for `readInputEntry`. -/
theorem readInput_sourceCorr_on (P : Input → SvmState → Prop) :
    SourceCorrespondenceOn P readInputEntry readInputMono [] := by
  intro x s hi _ rc post hr
  have hLoad : s.readU64 x.ptr = loadBytes x.initMem x.ptr .b8 :=
    readU64_eq_loadBytes x.initMem s x.ptr hi.1
  dsimp only [SolanaM.runEntry, readInputEntry, Input.numAccounts, rawLoadU64,
    SolanaM.fail, Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure] at hr
  let mc : MonoMach := ⟨x.initMem, x.hostState⟩
  let e1 := MonoEnv.empty.bind 0 (.scalar x.ptr)
  let v : UInt64 := loadBytes x.initMem x.ptr .b8
  let e2 := e1.bind 2 (okVal (.scalar v))
  let e3 := e2.bind 3 (.scalar v)
  have hStep12 : MonoStep readInputMono [] (MonoState.init readInputMono x)
      (.running readInputCode1 e2 [] mc) := .letVal rfl
  have hStep23 : MonoStep readInputMono []
      (.running readInputCode1 e2 [] mc)
      (.running readInputCode2 e3 [] mc) := .letVal rfl
  have hRead : s.readU64 x.ptr = v := hLoad
  rw [hRead] at hr
  by_cases hv : v = 0
  · have hEq0 : (v == 0) = true := by
      rw [hv]
      rfl
    simp only [hEq0, ↓reduceIte, SolanaM.pure] at hr
    cases hr
    have hCases : MonoStep readInputMono []
        (.running readInputCode2 e3 [] mc)
        (.running readInputCodeOk e3 [] mc) :=
      .casesTake (casesTarget_zero e3 v hv rfl)
    refine ⟨⟨0, x.initMem, x.hostState⟩,
      .step hStep12 (.step hStep23 (.step hCases (.step (.letVal rfl) (.step (.retTop rfl) (.refl _))))),
      OutputRep.of_exact rfl hi.2 hi.1⟩
  · have hNe0 : (v == 0) = false := beq_false_of_ne hv
    simp only [hNe0, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at hr
    have h1Ne0 : ((1 : UInt64) == 0) = false := by decide
    simp only [h1Ne0, Bool.false_eq_true, ↓reduceIte] at hr
    cases hr
    have hCases : MonoStep readInputMono []
        (.running readInputCode2 e3 [] mc)
        (.running readInputCodeErr e3 [] mc) :=
      .casesTake (casesTarget_nonzero e3 v hv rfl)
    refine ⟨⟨1, x.initMem, x.hostState⟩,
      .step hStep12 (.step hStep23 (.step hCases (.step (.letVal rfl) (.step (.retTop rfl) (.refl _))))),
      OutputRep.of_exact rfl hi.2 hi.1⟩

theorem readInput_sourceCorr :
    SourceCorrespondenceOn RuntimeInputContract readInputEntry readInputMono [] :=
  readInput_sourceCorr_on _

/-! ## 2. IR, Replay Certificates & `FullCursorReplayCertificate` -/

def readInputBlock0 : Block :=
  ⟨0, #[], #[.load .b8 2 0 0], .brCmpImm .eq 2 0 1 #[] 2 #[]⟩

def readInputBlock1 : Block :=
  ⟨1, #[], #[.constImm 3 0], .ret 3⟩

def readInputBlock2 : Block :=
  ⟨2, #[], #[.constImm 4 1], .ret 4⟩

def readInputFunc : Func :=
  { name := "entry", labelPrefix := "entry_", isEntry := true, params := #[0],
    nextVReg := 5, stackAllocBytes := 0,
    blocks := #[readInputBlock0, readInputBlock1, readInputBlock2] }

def readInputProg : Program :=
  { entry := readInputFunc, helpers := #[], rodata := ByteArray.empty }

def readInputLowerCert : LowerCertificate.LowerCert :=
  ⟨#[⟨0, readInputCode0, ⟨none, 0, 0⟩, [(0, .reg 0)], [], some 0, .mem, [1], .direct none⟩,
     ⟨1, readInputCode1, ⟨none, 0, 1⟩, [(2, .ctorTag 0 [.reg 2, .erased])], [], some 0,
       .layout, [2], .direct none⟩,
     ⟨2, readInputCode2, ⟨none, 0, 1⟩, [(3, .reg 2)], [], some 0, .control, [3, 5], .direct none⟩,
     ⟨3, readInputCodeOk, ⟨none, 1, 0⟩, [], [], some 0, .layout, [4], .direct none⟩,
     ⟨4, .ret 4, ⟨none, 1, 0⟩, [(4, .ctorTag 0 [.erased, .erased])], [], some 0, .ret, [],
       .direct none⟩,
     ⟨5, readInputCodeErr, ⟨none, 2, 0⟩, [], [], some 0, .val, [6], .direct none⟩,
     ⟨6, .ret 5, ⟨none, 2, 1⟩, [(5, .reg 4)], [], some 0, .ret, [], .direct none⟩], 0, #[]⟩

def readInputLowerReplay : LowerProgramReplay .cursorScratch :=
  ⟨readInputMono, [], readInputProg, readInputLowerCert,
   CheckedRegFacts.ofParts readInputProg (LowerRegFacts.computeRegFacts readInputProg)
     (by decide) (by decide) [] rfl,
   CheckedNarrowFacts.ofParts readInputProg (LowerNarrowMask.computeNarrowFacts readInputProg)
     (by decide) (by decide) [] rfl,
   by decide, by decide, by decide, by decide, by decide, by decide, by decide,
   ⟨none, by decide⟩, [], rfl, by decide⟩

def readInputOptReplay : OptProgramReplay :=
  ⟨readInputProg, readInputProg, ⟨[], #[], []⟩, FunctionOptReplay.refl readInputFunc, [],
   rfl, rfl, rfl, rfl, rfl, rfl, checkPrunedHelpers_of_eq rfl, rfl⟩

def readInputFuncCert : FuncCert :=
  let locMap : Std.HashMap VReg Loc :=
    (((({} : Std.HashMap VReg Loc).insert 0 (.reg .r1)).insert 2 (.reg .r3))
      |>.insert 3 (.imm 0)).insert 4 (.imm 1)
  ⟨readInputFunc, ⟨locMap, #[readInputBlock0, readInputBlock1, readInputBlock2], 0, 0, false⟩,
   [(0, [0]), (1, []), (2, [])],
   [(0, [2]), (1, []), (2, [])]⟩

def readInputInsns : Array Insn :=
  #[.label "entrypoint",
    .ldx .b8 .r3 .r1 0,
    .jccImm .ne .r3 0 "entry_bb2",
    .label "entry_bb1",
    .alu64Imm .mov .r0 0,
    .exit,
    .label "entry_bb2",
    .alu64Imm .mov .r0 1,
    .exit]

private def readInputBr0 : BlockReplay :=
  ⟨readInputProg, ⟨readInputInsns, readInputFuncCert, 0, readInputBlock0,
    0, Nat.zero_le _, by cbv, by cbv, by cbv⟩, by cbv, by cbv⟩

private def readInputBr1 : BlockReplay :=
  ⟨readInputProg, ⟨readInputInsns, readInputFuncCert, 0, readInputBlock1,
    3, by cbv, by cbv, by cbv, by cbv⟩, by cbv, by cbv⟩

private def readInputBr2 : BlockReplay :=
  ⟨readInputProg, ⟨readInputInsns, readInputFuncCert, 0, readInputBlock2,
    6, by cbv, by cbv, by cbv, by cbv⟩, by cbv, by cbv⟩

def readInputMachReplay : MachineReplay :=
  ⟨readInputProg, readInputInsns,
   ⟨readInputProg, readInputInsns, readInputFunc, readInputFuncCert, 0, rfl, rfl, rfl,
    by cbv, rfl, by cbv, by cbv, by cbv, by cbv, by cbv, by cbv,
    [readInputBr0, readInputBr1, readInputBr2],
    fun br hbr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hbr
      rcases hbr with rfl | rfl | rfl
      · exact ⟨rfl, rfl, rfl, rfl⟩
      · exact ⟨rfl, rfl, rfl, rfl⟩
      · exact ⟨rfl, rfl, rfl, rfl⟩,
    fun b hb => by
      change b ∈ [readInputBlock0, readInputBlock1, readInputBlock2] ++
        [readInputBlock0, readInputBlock1, readInputBlock2] at hb
      simp only [List.mem_append, or_self, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl
      · exact ⟨readInputBr0, List.mem_cons_self .., rfl⟩
      · exact ⟨readInputBr1, List.mem_cons_of_mem _ (List.mem_cons_self ..), rfl⟩
      · exact ⟨readInputBr2, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
          rfl⟩⟩,
   [], by cbv, rfl, rfl, rfl, rfl, rfl, rfl, trivial, by cbv⟩

def readInputLabels : LabelTableWitness :=
  ⟨readInputInsns.toList, [], 0, [("entry_bb2", 4), ("entry_bb1", 2), ("entrypoint", 0)], 6, rfl⟩

def readInputText : TextChunkWitness readInputLabels.finalLabels 0 0 :=
  ⟨readInputInsns.toList, 0, 6,
    match encodeSegment [("entry_bb2", 4), ("entry_bb1", 2), ("entrypoint", 0)] 0 0 0
        readInputInsns.toList with
    | .ok (b, _) => b
    | .error _ => ByteArray.empty, rfl⟩

def readInputElf : ByteArray :=
  ElfReplay.elfHeaderPrefix ByteArray.empty readInputText.bytes.size ++ readInputText.bytes ++
    ElfReplay.elfSectionSuffix ByteArray.empty readInputText.bytes.size

private theorem readInput_readback :
    verifyCertifiedElfBytes readInputElf readInputText.bytes ByteArray.empty = .ok () := by
  have h : (verifyCertifiedElfBytes readInputElf readInputText.bytes ByteArray.empty).isOk = true := by
    decide +kernel
  cases hr : verifyCertifiedElfBytes readInputElf readInputText.bytes ByteArray.empty with
  | ok u =>
    cases u
    rfl
  | error _ => exact Bool.noConfusion (hr ▸ h)

def readInputShaChunk : SHA256Chunk :=
  ⟨Verify.sha256Pad readInputElf.data.toList, (readInputElf.data.toList.length + 72) / 64,
    Verify.sha256InitState,
    Verify.sha256CompressBlocks _ (Verify.sha256Pad readInputElf.data.toList) Verify.sha256InitState,
    sha256Pad_length _, rfl⟩

def readInputBundle : CursorReplayBundle :=
  ⟨⟨0, 128, 0, []⟩,
   ⟨#[⟨0, none⟩, ⟨0, none⟩, ⟨0, none⟩, ⟨0, none⟩, ⟨0, none⟩, ⟨0, none⟩, ⟨0, none⟩], []⟩,
   ⟨-56, -96, 40, 112⟩,
   ⟨[0], [], [], [], []⟩⟩

/-- Complete kernel-checked `FullCursorReplayCertificate` for `readInputEntry`
    (`Input.numAccounts input` + branch on `n == 0`). -/
def readInputFullCursorCert : FullCursorReplayCertificate :=
  let dig := ByteArray.mk (Verify.sha256StateToBytes readInputShaChunk.finalState).toArray
  ⟨readInputLowerReplay, readInputOptReplay, rfl, readInputMachReplay, rfl,
   readInputElf, ⟨readInputLabels, readInputText, rfl, rfl, rfl, rfl, rfl, rfl⟩,
   readInput_readback, dig, ⟨readInputShaChunk, rfl, rfl, rfl⟩, readInputElf.size,
   CertificateSHA256.toHex dig, rfl, rfl, readInputBundle, by decide +kernel, by decide +kernel, by decide,
   by decide,
   ⟨0x200000000,
    { blocks :=
        [(0, { entries := [(0, .inputPtr 0 0)] }),
         (1, { entries := [] }),
         (2, { entries := [] })],
      summary := ⟨#[0], { entries := [(0, .inputPtr 0 0)] }, .unknown, [], [], false, false, .unknown, .unknown⟩ },
    [], false, none⟩,
   by decide, 0, rfl, rfl,
   fun _ _ _ _ _ => HostSafeCert.syscallPreservesRodata_of_checkHostSafePure (by decide),
   fun _ _ _ _ _ _ => HostSafeCert.hostSafe_of_checkHostSafePure (by decide)⟩

/-! ## 3. Proof That Old Unconstrained `hSrcObs` Was Provably Unsatisfiable -/

/-- Formal witness of `#129`: quantifying `CursorSourceObligations` over all `x : Input`
    (with `x.ptr` unconstrained) is provably false for any program that loads from `x.ptr`,
    because `x.ptr = 0` violates `BoundaryAddrsInAccountMem` at node 1 (`rawLoadU64`). -/
theorem readInput_old_hSrcObs_unsatisfiable :
    ¬ (∀ x : Input, x.initStackSp = sbpfInitStackSp →
      CursorSourceObligations readInputBundle readInputLowerReplay.ctx x) := by
  intro hAll
  let s0 : SvmState := { mem := fun _ => 0, stackSp := sbpfInitStackSp }
  let xBad : Input := Input.ofSvmState 0 s0 sbpfInitStackSp 0 (fun _ => False)
  have hObs := hAll xBad rfl
  let e1 := MonoEnv.empty.bind 0 (.scalar (0 : UInt64))
  have hAcc := (hObs.acc _ (.refl (MonoState.init readInputMono xBad))).1
  have hNode : readInputLowerCert.nodes[0] ∈ readInputLowerReplay.ctx.cert.nodes.toList :=
    Array.getElem_mem_toList (by decide)
  have hBound := hAcc readInputLowerCert.nodes[0] hNode 2 `LeanSVM.rawLoadU64
    [.var 0, .erased] readInputCode1 e1 [] ⟨xBad.initMem, xBad.hostState⟩ .b8 0 rfl rfl (by decide) rfl
  rcases hBound with hInAcc | ⟨hAllowed, _⟩
  · have hLo : ACC_MEM_LO.toNat ≤ (0 : UInt64).toNat := hInAcc.1
    exact absurd hLo (by decide)
  · exact Bool.noConfusion hAllowed

/-! ## 4. `RuntimeInputContract`-Guarded `CursorSourceObligations` & Zero-Premise `ChainRefines` -/

private theorem step_star_eq {m ro s₀ s₁ st} (hd : MonoStep m ro s₀ s₁)
    (h : MonoStepStar m ro s₀ st) :
    st = s₀ ∨ MonoStepStar m ro s₁ st := by
  cases h with
  | refl => exact Or.inl rfl
  | step h1 hr => exact Or.inr (monoStep_deterministic h1 hd ▸ hr)

/-- Under `x.ptr = ACC_MEM_LO` (pinned by both the top-level and CPI-callee input contracts),
    `readInputEntry` discharges ALL `CursorSourceObligations`, including `BoundaryAddrsInAccountMem` at node 0
    (`rawLoadU64 input`). -/
theorem readInput_cursor_srcObs_of_ptr (x : Input) (hPtr : x.ptr = ACC_MEM_LO) :
    CursorSourceObligations readInputBundle readInputLowerReplay.ctx x := by
  let mc : MonoMach := ⟨x.initMem, x.hostState⟩
  let e1 := MonoEnv.empty.bind 0 (.scalar x.ptr)
  let v : UInt64 := loadBytes x.initMem x.ptr .b8
  let e2 := e1.bind 2 (okVal (.scalar v))
  let e3 := e2.bind 3 (.scalar v)
  let st0 : MonoState := .running readInputCode0 e1 [] mc
  let st1 : MonoState := .running readInputCode1 e2 [] mc
  let st2 : MonoState := .running readInputCode2 e3 [] mc
  let st3 : MonoState := .running readInputCodeOk e3 [] mc
  let st4 : MonoState := .running (.ret 4) (e3.bind 4 (.ctor 0 [.erased, .erased])) [] mc
  let stH0 : MonoState := .halted ⟨0, x.initMem, x.hostState⟩
  let st5 : MonoState := .running readInputCodeErr e3 [] mc
  let st6 : MonoState := .running (.ret 5) (e3.bind 5 (.scalar 1)) [] mc
  let stH1 : MonoState := .halted ⟨1, x.initMem, x.hostState⟩
  have hInit : MonoState.init readInputMono x = st0 := by
    rfl
  have h01 : MonoStep readInputMono [] st0 st1 := .letVal rfl
  have h12 : MonoStep readInputMono [] st1 st2 := .letVal rfl
  have hReach : ∀ st, MonoStepStar readInputMono [] (MonoState.init readInputMono x) st →
      st = st0 ∨ st = st1 ∨ st = st2 ∨ st = st3 ∨ st = st4 ∨ st = stH0 ∨ st = st5 ∨ st = st6 ∨ st = stH1 := by
    intro st hst
    rcases step_star_eq h01 (hInit ▸ hst) with rfl | h1
    · exact Or.inl rfl
    rcases step_star_eq h12 h1 with rfl | h2
    · exact Or.inr (Or.inl rfl)
    by_cases hv : v = 0
    · have h23 : MonoStep readInputMono [] st2 st3 := .casesTake (casesTarget_zero e3 v hv rfl)
      have h34 : MonoStep readInputMono [] st3 st4 := .letVal rfl
      have h4h : MonoStep readInputMono [] st4 stH0 := .retTop rfl
      rcases step_star_eq h23 h2 with rfl | h3
      · exact Or.inr (Or.inr (Or.inl rfl))
      rcases step_star_eq h34 h3 with rfl | h4
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      rcases step_star_eq h4h h4 with rfl | hh
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      cases hh with
      | refl => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      | step hbad _ =>
        dsimp only [stH0] at hbad
        cases hbad
    · have h25 : MonoStep readInputMono [] st2 st5 := .casesTake (casesTarget_nonzero e3 v hv rfl)
      have h56 : MonoStep readInputMono [] st5 st6 := .letVal rfl
      have h6h : MonoStep readInputMono [] st6 stH1 := .retTop rfl
      rcases step_star_eq h25 h2 with rfl | h5
      · exact Or.inr (Or.inr (Or.inl rfl))
      rcases step_star_eq h56 h5 with rfl | h6
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      rcases step_star_eq h6h h6 with rfl | hh
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      cases hh with
      | refl => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
      | step hbad _ =>
        dsimp only [stH1] at hbad
        cases hbad
  refine ⟨fun st hst => ?_, fun _ _ => extraSyscallSafe_nil rfl _ _⟩
  refine ⟨?_, ?_⟩
  · intro n _ dst fn args body env k mc w addr hm hC hLk hArg
    rcases hReach st hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨hCode, hEnv, _, _⟩ := MonoState.running.inj hm
      cases hCode.trans hC
      have hw : w = .b8 := Option.some.inj (hLk.symm.trans (by decide))
      subst hw
      subst hEnv
      have hEv : ([MonoAtom.var 0, .erased].head?.bind (evalAtom e1)) = some (.scalar x.ptr) :=
        rfl
      cases hEv.symm.trans hArg
      rw [hPtr]
      exact Or.inl ⟨by decide, by decide⟩
    · cases (MonoState.running.inj hm).1.trans hC
    · cases (MonoState.running.inj hm).1.trans hC
    · cases (MonoState.running.inj hm).1.trans hC
    · cases (MonoState.running.inj hm).1.trans hC
    · exact absurd hm (by simp [stH0])
    · cases (MonoState.running.inj hm).1.trans hC
    · cases (MonoState.running.inj hm).1.trans hC
    · exact absurd hm (by simp [stH1])
  · intro n _ dst args body env k mc p cnt out hm hC _
    rcases hReach st hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try cases (MonoState.running.inj hm).1.trans hC
    · exact absurd hm (by simp [stH0])
    · exact absurd hm (by simp [stH1])

theorem readInput_cursor_srcObs (x : Input) (s : SvmState)
    (hRic : RuntimeInputContract x s) (_ : x.initStackSp = sbpfInitStackSp) :
    CursorSourceObligations readInputBundle readInputLowerReplay.ctx x :=
  readInput_cursor_srcObs_of_ptr x hRic.ptrEq

/-- **ZERO-PREMISE NON-VACUITY WITNESS (`#129`)**: instantiates
    `FullCursorReplayCertificate.toChainRefines` for the input-reading program `readInputEntry`
    (`Input.numAccounts input` + branch), discharging EVERY premise including
    `RuntimeInputContract`-guarded `hSrcObs` with ZERO extra assumptions. -/
theorem witness_readInput_chainRefines :
    LeanSVM.Svm.ChainRefines readInputElf readInputText.bytes ByteArray.empty 0
      (fun cpi => cpi = defaultCpiHandler) readInputEntry :=
  readInputFullCursorCert.toChainRefines readInputEntry (fun cpi => cpi = defaultCpiHandler)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun cpi hEq => hEq ▸ defaultCpiHandler_respects_private _)
    readInput_sourceCorr
    readInput_cursor_srcObs
    (fun _ s errCode post _ hErr => by
      dsimp only [readInputEntry, Input.numAccounts, rawLoadU64, SolanaM.fail,
        Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure] at hErr
      split at hErr
      · cases hErr
      · injection hErr with hCode _
        rw [← hCode]
        decide)

/-! ## 5. Concrete Serialized-Transaction Witness Exercising Both `okRefines` and `errRefines` -/

theorem readInputEntry_ok_of_numZero {s : SvmState} (h : s.readU64 ACC_MEM_LO = 0) :
    readInputEntry ACC_MEM_LO s = .ok () s := by
  dsimp only [readInputEntry, Input.numAccounts, rawLoadU64, Bind.bind, Pure.pure, SolanaM.bind]
  rw [h]
  rfl

theorem readInputEntry_err_of_numOne {s : SvmState} (h : s.readU64 ACC_MEM_LO = 1) :
    readInputEntry ACC_MEM_LO s = .err 1 s := by
  dsimp only [readInputEntry, Input.numAccounts, rawLoadU64, Bind.bind, Pure.pure, SolanaM.bind]
  rw [h]
  rfl

private theorem overlayRodata_empty (mem : UInt64 → UInt8) :
    overlayRodata 0 ByteArray.empty mem = mem := by
  funext addr
  unfold overlayRodata
  have h : ¬ ((0 : UInt64).toNat ≤ addr.toNat ∧
      addr.toNat < (0 : UInt64).toNat + ByteArray.empty.size) := by
    simp only [ByteArray.size_empty]
    omega
  simp only [h, ↓reduceIte]

private theorem readU64_serializeTxWithRodata_numAccs (c : Chain) (metas : List TxAccMeta)
    (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hMax : metas.length ≤ 255)
    (hSmall : ∀ m ∈ metas,
      (c.acctOrEmpty m.key).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64)
    (hNW : ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas signers) + 8 + ix.size + 32 <
      2 ^ 64) :
    (serializeTxWithRodata 0 ByteArray.empty c metas signers ix progId defaultCpiHandler
      STACK_MEM_HI).readU64 ACC_MEM_LO = UInt64.ofNat (txAccSpecs c metas signers).length := by
  have hBase := serializeTxWithCpiSp_valid_input c metas signers ix progId
    defaultCpiHandler STACK_MEM_HI hMax hSmall hNW
  have hEq : serializeTxWithRodata 0 ByteArray.empty c metas signers ix progId defaultCpiHandler
      STACK_MEM_HI =
      serializeTxWithCpiSp c metas signers ix progId defaultCpiHandler STACK_MEM_HI := by
    unfold serializeTxWithRodata
    dsimp only
    rw [overlayRodata_empty]
  rw [hEq]
  exact hBase.numAccsEq

/-- Concrete end-to-end execution witness through `witness_readInput_chainRefines`:
    - On a 0-account serialized transaction (`numAccounts = 0`), `readInputEntry` succeeds and
      `RawMachineHalts` halts with `retCode = 0` (`okRefines`).
    - On a 1-account serialized transaction (`numAccounts = 1`), `readInputEntry` returns `.err 1`
      and `RawMachineHalts` halts with `retCode = 1` (`errRefines`). -/
theorem witness_readInput_concrete_ok_and_err (progId acctKey : Pubkey) :
    let emptyChain : Chain := { accts := fun _ => none }
    let priv : UInt64 → Prop := fun addr => addr = sbpfInitStackSp
    let s0 := serializeTxWithRodata 0 ByteArray.empty emptyChain [] [] ByteArray.empty progId
      defaultCpiHandler STACK_MEM_HI
    let x0 := Input.ofSvmState ACC_MEM_LO s0 sbpfInitStackSp 0 priv
    let post0 := s0
    let meta1 : TxAccMeta := { key := acctKey, isWritable := false }
    let s1 := serializeTxWithRodata 0 ByteArray.empty emptyChain [meta1] [] ByteArray.empty progId
      defaultCpiHandler STACK_MEM_HI
    let x1 := Input.ofSvmState ACC_MEM_LO s1 sbpfInitStackSp 0 priv
    let post1 := s1
    readInputEntry ACC_MEM_LO s0 = .ok () post0 ∧
    RawOutcome readInputText.bytes ByteArray.empty x0 0 post0 ∧
    readInputEntry ACC_MEM_LO s1 = .err 1 post1 ∧
    RawOutcome readInputText.bytes ByteArray.empty x1 1 post1 := by
  intro emptyChain priv s0 x0 post0 meta1 s1 x1 post1
  have hPriv : ∀ addr : UInt64, priv addr → addr.toNat < ACC_MEM_LO.toNat := fun addr hP => by
    rw [hP]
    decide
  have h0 := RuntimeInputContract.of_serializeTxWithRodata 0 ByteArray.empty emptyChain [] []
    ByteArray.empty progId defaultCpiHandler STACK_MEM_HI priv (by decide)
    (by decide) (fun _ hm => nomatch hm) (by decide) hPriv
  have hExec0 : ChainExecSpec ByteArray.empty 0 (fun cpi => cpi = defaultCpiHandler) s0 x0 :=
    ⟨emptyChain, progId, [], [], ByteArray.empty, defaultCpiHandler, rfl, h0.1, rfl, rfl, h0.2, rfl⟩
  have hNum0 : s0.readU64 ACC_MEM_LO = 0 :=
    readU64_serializeTxWithRodata_numAccs emptyChain [] [] ByteArray.empty progId
      (by decide) (fun _ hm => nomatch hm) (by decide)
  have hDisp0 : readInputEntry ACC_MEM_LO s0 = .ok () post0 :=
    readInputEntry_ok_of_numZero hNum0
  have hLen1 : [meta1].length ≤ 255 := by simp
  have hSmall1 : ∀ m ∈ [meta1],
      (emptyChain.acctOrEmpty m.key).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 := by
    intro m hm
    simp only [List.mem_singleton] at hm
    subst hm
    simp only [Chain.acctOrEmpty, emptyChain]
    decide
  have hSpecs1 : txAccSpecs emptyChain [meta1] [] =
      [{ key := acctKey, dataLen := UInt64.ofNat 0 }] := by
    simp only [txAccSpecs, txAccSpecsAux, findKeyIdx, List.reverse_nil, Chain.acctOrEmpty,
      emptyChain, List.contains_nil, Bool.false_eq_true, ↓reduceIte, metaIsWritable,
      List.any_cons, List.any_nil, Bool.or_false, Bool.and_false, meta1, ByteArray.size_empty]
  have hNoWrap1 : ACC_MEM_LO.toNat + 8 +
      totalAccsBytes (txAccSpecs emptyChain [meta1] []) + 8 + ByteArray.empty.size + 32 < 2 ^ 64 := by
    rw [hSpecs1]
    simp only [totalAccsBytes, accOffsetNat, List.length_singleton, SerializedAccSpec.stride,
      Bool.false_eq_true, ↓reduceIte, ByteArray.size_empty]
    decide
  have h1 := RuntimeInputContract.of_serializeTxWithRodata 0 ByteArray.empty emptyChain [meta1] []
    ByteArray.empty progId defaultCpiHandler STACK_MEM_HI priv (by decide)
    hLen1 hSmall1 hNoWrap1 hPriv
  have hExec1 : ChainExecSpec ByteArray.empty 0 (fun cpi => cpi = defaultCpiHandler) s1 x1 :=
    ⟨emptyChain, progId, [meta1], [], ByteArray.empty, defaultCpiHandler,
      rfl, h1.1, rfl, rfl, h1.2, rfl⟩
  have hNum1 : s1.readU64 ACC_MEM_LO = 1 := by
    have h := readU64_serializeTxWithRodata_numAccs emptyChain [meta1] [] ByteArray.empty progId
      hLen1 hSmall1 hNoWrap1
    rw [hSpecs1] at h
    exact h
  have hDisp1 : readInputEntry ACC_MEM_LO s1 = .err 1 post1 :=
    readInputEntry_err_of_numOne hNum1
  exact ⟨hDisp0, witness_readInput_chainRefines.okRefines s0 x0 post0 hExec0 hDisp0,
    hDisp1, witness_readInput_chainRefines.errRefines s1 x1 1 post1 hExec1 hDisp1⟩

end LeanSVM.Svm.ChainWitnessTest

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Svm.ChainWitnessTest."
