import LeanSVM.Compiler.EntrypointSemantics
import LeanSVM.Compiler.CertifiedElf
import LeanSVM.Compiler.ProgramEndToEnd
import LeanSVM.Compiler.LowerIRBridge
import LeanSVM.Verify.Hygiene

/-!
Step 31: certified optimized-IR refinement for Solana entrypoints.
Composes source correspondence and lowering refinement with optimizer
soundness, machine-program soundness, and the certified-image checker.
No new execution semantics is introduced.
-/

namespace LeanSVM.Compiler.CertifiedIR

open LeanSVM
open LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.LowerSemantics
open LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.ProgramRefinement
open LeanSVM.Compiler.ProgramMachine
open LeanSVM.Compiler.EntrypointSemantics
open LeanSVM.Compiler.OptimizeProofs
open LeanSVM.Compiler.ProgramEndToEnd
open LeanSVM.Compiler.CertifiedElf
open LeanSVM.Compiler.CertifiedEmission
open LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.LowerProofs
open LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.LowerIRBridge

/-- Bridge a raw halting run across a validated optimization. The first
    component of `validateOptProgram_solana_sound` transports the exact
    evaluator result, so the optimized output is the same `Output`. -/
theorem IRHalts.opt_of_raw {rawProg optProg : Program} {optCert : OptProgramCert}
    (hopt : validateOptProgram rawProg optProg optCert = true)
    {x : Input} {z : Output} (hraw : IRHalts rawProg x z) :
    IRHalts optProg x z ∧ ObsEq x z z := by
  have hEquiv := validateOptProgram_solana_sound rawProg optProg optCert hopt
  obtain ⟨fuel, hf⟩ := hraw
  obtain ⟨fuel', hf'⟩ :=
    hEquiv.1 fuel x.ptr x.initMem x.initStackSp x.rodataBase x.hostState
      z.retCode z.finalMem z.finalHost hf
  exact ⟨⟨fuel', hf'⟩, ObsEq.refl x z⟩

/-- Source-to-optimized-IR generic refinement.

    An executable entrypoint run, represented by `InputRep`, has a matching
    Mono run by `SourceCorrespondence`, a matching raw IR run by
    `LowerRefines`, and a matching optimized IR run by the optimizer
    transport above. The final `OutputRep` uses `OutputRep.transport` along
    the reflexive observational equality of the exact transported output. -/
theorem entrypoint_to_optIR_refines {f : Entrypoint} {monoProg : MonoProgram}
    {ro : MonoRodata} {rawProg optProg : Program} {optCert : OptProgramCert}
    (hs : SourceCorrespondence f monoProg ro)
    (hl : LowerRefines monoProg ro rawProg)
    (hopt : validateOptProgram rawProg optProg optCert = true)
    {x : Input} {s : SvmState} {code : UInt64} {s' : SvmState}
    (hi : InputRep x s)
    (hr : SolanaM.runEntry (f x.ptr) s = (code, s')) :
    ∃ y, IRHalts optProg x y ∧ OutputRep x y code s' := by
  obtain ⟨z, hraw, hrep⟩ := hs.refine_ir hl x s code s' hi hr
  obtain ⟨hoptHalts, hObs⟩ := IRHalts.opt_of_raw hopt hraw
  exact ⟨z, hoptHalts, hrep.transport hObs⟩

/-- Full semantic pipeline composition to a certified ELF image.

    The optimized-IR conclusion of `entrypoint_to_optIR_refines` feeds
    `validateMachineProgram_sound`, whose machine output is transported back
    to the runtime result with `OutputRep.transport`. Separately,
    `checkCertifiedImage_sound` gives the exact `CertifiedImage` for the
    fields of the certified compile result `r`. The three result-field
    hypotheses identify those fields with the standalone `elfBytes`,
    `optProg`, and `certifiedInsns optProg ec hs` used in the conclusion.
    Step 32 can supply the instruction identification from certified
    emission once `compileEntrypointCertified` is wired in. -/
theorem entrypoint_to_certifiedImage_refines {f : Entrypoint}
    {monoProg : MonoProgram} {ro : MonoRodata}
    {rawProg optProg : Program} {optCert : OptProgramCert}
    {ec : FuncCert} {hsCerts : List FuncCert}
    {r : CertifiedCompileResult} {elfBytes : ByteArray}
    (hs : SourceCorrespondence f monoProg ro)
    (hl : LowerRefines monoProg ro rawProg)
    (hopt : validateOptProgram rawProg optProg optCert = true)
    (hmac : validateMachineProgram optProg ec hsCerts = true)
    (himg : checkCertifiedImage r = true)
    (hprog : r.optProg = optProg)
    (hinsns : r.insns = certifiedInsns optProg ec hsCerts)
    (helf : r.elfBytes = elfBytes)
    {x : Input} {s : SvmState} {code : UInt64} {s' : SvmState}
    (hadm : MachineAdmissible optProg ec hsCerts x)
    (hi : InputRep x s)
    (hr : SolanaM.runEntry (f x.ptr) s = (code, s')) :
    CertifiedImage elfBytes (certifiedInsns optProg ec hsCerts) optProg.rodata ∧
      ∃ z, MachineHalts (certifiedInsns optProg ec hsCerts) optProg.rodata x z ∧
        OutputRep x z code s' := by
  obtain ⟨y, hoptHalts, hrep⟩ :=
    entrypoint_to_optIR_refines hs hl hopt hi hr
  obtain ⟨z, hmach, hObs⟩ :=
    validateMachineProgram_sound optProg ec hsCerts x y hmac hadm hoptHalts
  have himage := checkCertifiedImage_sound r himg
  rw [helf, hinsns, hprog] at himage
  exact ⟨himage, z, hmach, hrep.transport hObs⟩

/-! ## Concrete load-increment-store witness

The executable entrypoint loads the byte at its input pointer, increments it,
and stores it back. The Mono program performs the same three effects with
`rawLoadU8`, `UInt64.add`, and `rawStoreU8`, returning `SvmStep.ok ()`. The
raw IR program loads, adds one through a register, and stores. The optimizer
trace first folds the register addition to `binImm .add64 3 1 1`, a genuine
non-identity rewrite, and then removes the dead `constImm 2 1` by DCE. A
corrupted variant adding two instead is rejected by the same certificate.
-/

def counterMono : MonoProgram :=
  mkProg (.letBind 1 (.app `LeanSVM.rawLoadU8 [.var 0])
    (.cases 1 [(0, [2, 3],
      .letBind 4 (.app `UInt64.add [.var 2, .lit (.uint64 1)])
        (.letBind 5 (.app `LeanSVM.rawStoreU8 [.var 0, .var 4])
          (.letBind 6 (.ctor 0 [.erased]) (.ret 6))))] none))

theorem and_mask64 (a : UInt64) : a &&& 0xFFFFFFFFFFFFFFFF = a := by
  apply UInt64.toBitVec_inj.mp
  have hm : (0xFFFFFFFFFFFFFFFF : UInt64).toBitVec = BitVec.allOnes 64 := by decide
  simp only [UInt64.toBitVec_and, hm, BitVec.and_allOnes]

def counterMem (mem : UInt64 → UInt8) (ptr : Ptr) : UInt64 → UInt8 :=
  storeBytes mem ptr .b1 ((mem ptr).toUInt64 + 1)

theorem counterMono_halts_masked (x : Input) :
    MonoHalts counterMono [] x
      ⟨0, storeBytes x.initMem x.ptr .b1 (((x.initMem x.ptr).toUInt64 + 1) &&& 0xFFFFFFFFFFFFFFFF), x.hostState⟩ := by
  refine .step (.letVal rfl) ?_
  refine .step (.casesTake rfl) ?_
  refine .step (.letVal rfl) ?_
  refine .step (.letVal rfl) ?_
  refine .step (.letVal rfl) ?_
  exact .step (.retTop rfl) (.refl _)

theorem counterMono_halts (x : Input) :
    MonoHalts counterMono [] x ⟨0, counterMem x.initMem x.ptr, x.hostState⟩ := by
  have h := counterMono_halts_masked x
  have hm : (((x.initMem x.ptr).toUInt64 + 1) &&& 0xFFFFFFFFFFFFFFFF) = (x.initMem x.ptr).toUInt64 + 1 :=
    and_mask64 _
  rw [hm] at h
  exact h


open LeanSVM.Compiler.LowerIRBridge

def counterBlk0 : Block :=
  { id := 0, stmts := #[
      .load .b1 1 0 0,
      .constImm 2 1,
      .binOp .add64 3 1 2,
      .store .b1 0 0 3,
      .constImm 4 0
    ], term := .ret 4 }

def counterRawEntry : Func :=
  { name := "counter_entry"
    labelPrefix := "counter_entry"
    params := #[0]
    nextVReg := 5
    stackAllocBytes := 0
    blocks := #[counterBlk0] }

def counterRawProg : Program :=
  { entry := counterRawEntry, helpers := #[], rodata := ByteArray.empty }

def counterAfterFwd : Func :=
  { counterRawEntry with
    blocks := #[
      { id := 0, stmts := #[
          .load .b1 1 0 0,
          .constImm 2 1,
          .binImm .add64 3 1 1,
          .store .b1 0 0 3,
          .constImm 4 0
        ], term := .ret 4 }
    ] }

def counterOptEntry : Func :=
  { counterRawEntry with
    blocks := #[
      { id := 0, stmts := #[
          .load .b1 1 0 0,
          .binImm .add64 3 1 1,
          .store .b1 0 0 3,
          .constImm 4 0
        ], term := .ret 4 }
    ] }

def counterOptProg : Program :=
  { entry := counterOptEntry, helpers := #[], rodata := ByteArray.empty }

def counterOptCert : OptProgramCert :=
  { entryTrace := [
      ({ kind := .forwardOpt, before := counterRawEntry, after := counterAfterFwd },
       .forwardOpt [(0, [])] [0]),
      ({ kind := .dce, before := counterAfterFwd, after := counterOptEntry },
       .dce [0, 1, 3, 4])
    ]
    optHelpers := #[]
    helperTraces := [] }

theorem counter_validateOpt : validateOptProgram counterRawProg counterOptProg counterOptCert = true := by
  decide

theorem counter_raw_ne_opt : counterRawProg ≠ counterOptProg := by
  intro h
  have h2 := congrArg (fun p : Program => p.entry.blocks[0]!.stmts.size) h
  simp [counterRawProg, counterOptProg, counterRawEntry, counterOptEntry, counterBlk0] at h2

def counterC0 (x : Input) : IRCursor := initCursor counterRawProg x counterBlk0

def counterC1 (x : Input) : IRCursor :=
  { counterC0 x with
    stmts := [.constImm 2 1, .binOp .add64 3 1 2, .store .b1 0 0 3, .constImm 4 0]
    st := (counterC0 x).st.setVReg 1 (loadBytes x.initMem x.ptr .b1) }

def counterC2 (x : Input) : IRCursor :=
  { counterC1 x with
    stmts := [.binOp .add64 3 1 2, .store .b1 0 0 3, .constImm 4 0]
    st := (counterC1 x).st.setVReg 2 1 }

def counterC3 (x : Input) : IRCursor :=
  { counterC2 x with
    stmts := [.store .b1 0 0 3, .constImm 4 0]
    st := (counterC2 x).st.setVReg 3 ((x.initMem x.ptr).toUInt64 + 1) }

def counterC4 (x : Input) : IRCursor :=
  { counterC3 x with
    stmts := [.constImm 4 0]
    st := (counterC3 x).st.setMem (storeBytes x.initMem x.ptr .b1 ((x.initMem x.ptr).toUInt64 + 1)) }

def counterC5 (x : Input) : IRCursor :=
  { counterC4 x with
    stmts := []
    st := (counterC4 x).st.setVReg 4 0 }

theorem signExt16_zero : signExt16 (0 : Int16) = 0 := by decide

theorem counterC0_vregs0 (x : Input) : (counterC0 x).st.vregs 0 = x.ptr := by
  simp [counterC0, initCursor, initFuncIRState, counterRawProg, counterRawEntry, bindParallelVals]

theorem counterC0_mem (x : Input) : (counterC0 x).st.mem = x.initMem := by
  simp [counterC0, initCursor, initFuncIRState]

theorem counter_irRun (x : Input) :
    IRRun counterRawProg x ⟨0, counterMem x.initMem x.ptr, x.hostState⟩ := by
  have step1 : IRStep counterRawProg (counterC0 x) (counterC1 x) :=
    IRStep.plain rfl rfl (by
      simp [evalIRStmt, loadBytes, signExt16_zero, counterC0_vregs0, counterC0_mem])
  have step2 : IRStep counterRawProg (counterC1 x) (counterC2 x) :=
    IRStep.plain rfl rfl (by simp [evalIRStmt, counterC1])
  have step3 : IRStep counterRawProg (counterC2 x) (counterC3 x) :=
    IRStep.plain rfl rfl (by
      simp [evalIRStmt, evalBinOp, evalAlu64, BinOp.is32, BinOp.toAluOp,
        counterC1, counterC2, loadBytes])
  have step4 : IRStep counterRawProg (counterC3 x) (counterC4 x) :=
    IRStep.plain rfl rfl (by
      simp [evalIRStmt, counterC1, counterC2, counterC3, signExt16_zero,
        loadBytes, counterC0_mem, counterC0_vregs0])
  have step5 : IRStep counterRawProg (counterC4 x) (counterC5 x) :=
    IRStep.plain rfl rfl (by simp [evalIRStmt, counterC4])
  refine ⟨counterBlk0, rfl, counterC5 x, ?_, ?_⟩
  · refine IRSegs.step step1 ?_
    refine IRSegs.step step2 ?_
    refine IRSegs.step step3 ?_
    refine IRSegs.step step4 ?_
    exact IRSegs.step step5 (IRSegs.refl _)
  · refine ⟨rfl, counterBlk0, rfl, ?_, ?_, ?_⟩
    · simp [counterBlk0, evalIRTerm, counterC5, counterC4]
    · simp [counterC5, counterC4, counterMem]
    · simp [counterC5, counterC4, counterC3, counterC2, counterC1, counterC0, initCursor]

theorem counter_irHalts (x : Input) :
    IRHalts counterRawProg x ⟨0, counterMem x.initMem x.ptr, x.hostState⟩ :=
  (irRun_iff_evalIRProg counterRawProg x _).mp (counter_irRun x)

def counterEntry : Entrypoint := fun ptr => do
  let v ← loadU8 ptr 0
  storeU8 ptr 0 (v + 1)

theorem counterEntry_run (ptr : Ptr) (s : SvmState) :
    SolanaM.runEntry (counterEntry ptr) s =
      (0, s.writeU8 ptr ((s.mem ptr) + 1)) := by
  simp [counterEntry, loadU8, storeU8, SolanaM.runEntry, Bind.bind, SolanaM.bind,
    rawLoadU8, rawStoreU8, SvmState.readU8]

theorem counter_correspondence : SourceCorrespondence counterEntry counterMono [] := by
  intro x s hInput code s' hRun
  rw [counterEntry_run] at hRun
  have hPair := Prod.mk.inj hRun
  rcases hPair with ⟨hCode, hState⟩
  subst code
  subst s'
  refine ⟨⟨0, counterMem x.initMem x.ptr, x.hostState⟩, counterMono_halts x, ?_⟩
  have hMemStore : (s.writeU8 x.ptr ((s.mem x.ptr) + 1)).mem =
      storeBytes s.mem x.ptr .b1 (((s.mem x.ptr) + 1).toUInt64) :=
    svmState_writeU8_eq_storeBytes s x.ptr _
  have hByte : (((s.mem x.ptr) + 1).toUInt64).toUInt8 =
      ((s.mem x.ptr).toUInt64 + 1).toUInt8 := by
    apply UInt8.toNat_inj.mp
    simp
  refine OutputRep.of_exact rfl ?_ ?_
  · have hMeta : (s.writeU8 x.ptr ((s.mem x.ptr) + 1)).toMeta = s.toMeta := rfl
    rw [hMeta]
    exact hInput.2.2
  · rw [hMemStore, hInput.1]
    unfold counterMem storeBytes writeByte
    rw [hByte]

theorem counter_lowerRefines : LowerRefines counterMono [] counterRawProg := by
  intro x y hy
  have hyEq : y = ⟨0, counterMem x.initMem x.ptr, x.hostState⟩ :=
    monoHalts_deterministic hy (counterMono_halts x)
  subst hyEq
  exact ⟨_, counter_irHalts x, ObsEq.refl x _⟩

theorem counter_optIR_witness {x : Input} {s : SvmState} {code : UInt64} {s' : SvmState}
    (hi : InputRep x s)
    (hr : SolanaM.runEntry (counterEntry x.ptr) s = (code, s')) :
    ∃ y, IRHalts counterOptProg x y ∧ OutputRep x y code s' :=
  entrypoint_to_optIR_refines counter_correspondence counter_lowerRefines
    counter_validateOpt hi hr

def counterCorruptProg : Program :=
  { counterOptProg with
    entry := { counterOptEntry with
      blocks := #[
        { id := 0, stmts := #[
            .load .b1 1 0 0,
            .binImm .add64 3 1 2,
            .store .b1 0 0 3,
            .constImm 4 0
          ], term := .ret 4 }
      ] } }

theorem counter_corrupt_rejected :
    validateOptProgram counterRawProg counterCorruptProg counterOptCert = false := by
  decide


end LeanSVM.Compiler.CertifiedIR

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.CertifiedIR."
