/-
  LeanSVM.Svm.RealBytesChainTest (`lean-svm#127`):
  Real, closed, non-trivial end-to-end compiler-to-ELF-bytes witness for the Solana-ABI
  `miniMatcherEntry` (35 real sBPF v3 instructions, 280-byte `.text`, 616-byte ELF, SHA-256
  `79fe04667222d9ee84513a42b9c00cc2161019fd01d2caad78a279e59117e2ab`).

  Uses `SourceSimKit` (reusable source-simulation & allocation-free `NamedFrontendTcb` toolkit)
  to discharge EVERY certificate, dataflow fact (facts-as-data, ZERO `computeRegFacts` /
  `computeNarrowFacts`), host-safety (`HostSafeCert.checkHostSafePure`), ELF readback
  (`ElfReplay.readback_universal`), SHA-256 (`SHA256Trace`), and `NamedFrontendTcb` obligation
  strictly under `[propext, Classical.choice, Quot.sound]`, AND instantiates `ChainRefines` on:
  1. A **SUCCEEDING** 1-account Agave serialized transaction (`okRefines`), executing the
     compiled multi-leg loop on Account 0 data `[op = 0, arg = 3, out = 0]` and mutating
     `ACC_MEM_LO + 112` from `0` to `30` on the literal 616-byte ELF `.text` bytes.
  2. A **REJECTING** 0-account Agave serialized transaction (`errRefines`, `retCode = 1`).
-/
import LeanSVM.Svm.RealBytesChainCertData
import LeanSVM.Compiler.SourceSimKit
import LeanSVM.Svm.ChainExt
import LeanSVM.Verify.Hygiene

set_option autoImplicit false

namespace LeanSVM.Svm.RealBytesChainTest

open LeanSVM SBPF Verify Compiler LowerSource LowerSemantics LowerCertificate LowerProgramReplay
open LowerFactsReplay OptimizeReplay CertifiedEmission MachineReplay MachineReplayFast ElfReplay
open CertificateSHA256 CertificateSHA256Chunks LowerReachEndToEnd SpillReachability
open LowerObservation ExecutionContract ProgramRefinement Proofs EntrypointSemantics
open StrictElfDischargeCursor HostSafeCert SourceSimKit LeanSVM.Svm.RealBytesChainProg
open LeanSVM.Svm.RealBytesChainData LeanSVM.Svm.RealBytesChainCertData

def checkedRegFacts : CheckedRegFacts rawProg :=
  CheckedRegFacts.ofParts rawProg regFactsCert (by decide +kernel) (by decide +kernel) [] rfl

def checkedNarrowFacts : CheckedNarrowFacts rawProg :=
  CheckedNarrowFacts.ofParts rawProg narrowFactsCert (by decide +kernel) (by decide +kernel) [] rfl

def lowerReplay : LowerProgramReplay .cursorScratch :=
  ⟨monoProg, monoRodata, rawProg, lowerCert, checkedRegFacts, checkedNarrowFacts,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel,
   ⟨none, by decide +kernel⟩, [], rfl, by decide +kernel⟩

def optReplay : OptProgramReplay :=
  ⟨rawProg, optProg, optCert,
   FunctionOptReplay.ofTrace rawProg.entry optProg.entry optCert.entryTrace
     (by decide +kernel) (by decide +kernel),
   [], rfl, rfl, rfl, rfl, rfl, rfl, by decide +kernel, rfl⟩

def machReplay : MachineReplay :=
  ⟨optProg, wholeInsns,
   entryCertSpec.toFunctionReplay optProg wholeInsns optProg.entry 0 (by decide +kernel),
   [], by decide +kernel, rfl, rfl, rfl, rfl, rfl, rfl, trivial,
   by simp only [certifiedInsns, FuncCertSpec.toFunctionReplay, MachineReplayFast.mkFunctionReplayOfFast,
        show optProg.entry = entryCertSpec.toFuncCert.func from rfl, entryCertSpec.code_eq_codeL]
      decide +kernel⟩

def elfReplay : ElfReplay wholeInsns optProg.rodata elfBytes :=
  ⟨labelWitness, textWitness, rfl, rfl, rfl, rfl, rfl, rfl⟩

def shaChunk : SHA256Chunk :=
  ⟨Verify.sha256Pad elfBytes.data.toList, (elfBytes.data.toList.length + 72) / 64,
   Verify.sha256InitState,
   Verify.sha256CompressBlocks _ (Verify.sha256Pad elfBytes.data.toList) Verify.sha256InitState,
   sha256Pad_length _, rfl⟩

def fullCert : FullCursorReplayCertificate :=
  let dig := ByteArray.mk (Verify.sha256StateToBytes shaChunk.finalState).toArray
  { lowerReplay := lowerReplay,
    optReplay := optReplay,
    hOptLink := rfl,
    machineReplay := machReplay,
    hMachLink := rfl,
    elfBytes := elfBytes,
    elfReplay := elfReplay,
    hReadback := elfReplay.readback_universal (by decide +kernel) (by decide +kernel) (by decide +kernel),
    elfSha256 := dig,
    shaTrace := ⟨shaChunk, rfl, rfl, rfl⟩,
    expectedSize := 616,
    expectedSha256Hex := "79fe04667222d9ee84513a42b9c00cc2161019fd01d2caad78a279e59117e2ab",
    hSize := by decide +kernel,
    hHex := by decide +kernel,
    cursorBundle := cursorBundle,
    hCursorBundle := by decide +kernel,
    hFrameLayout := by decide +kernel,
    hCertFrames := by decide +kernel,
    spillCert := spillCert,
    hSpillProgFrame := by decide +kernel,
    entryParam := 0,
    hSpillEntryParams := rfl,
    hSpillEntryEnv := rfl,
    syscallPreservesRodata :=
      fun _ _ _ _ _ => HostSafeCert.syscallPreservesRodata_of_checkHostSafePure (by decide),
    hostSafe :=
      fun _ _ _ _ _ _ => HostSafeCert.hostSafe_of_checkHostSafePure (by decide) }

/-- Auditor-facing `ChainRefines` theorem parameterized ONLY by `NamedFrontendTcb`. -/
theorem chainRefines_of_tcb (hTcb : NamedFrontendTcb fullCert miniMatcherEntry)
    (never : ∀ (x : LeanSVM.Compiler.LowerObservation.Input) (s : LeanSVM.SvmState),
      LeanSVM.Compiler.ExecutionContract.RuntimeInputContract x s → x.initStackSp = LeanSVM.Compiler.ExecutionContract.sbpfInitStackSp →
      ¬ LeanSVM.Compiler.LowerSemantics.SourceRefuses fullCert.lowerReplay.monoProg fullCert.lowerReplay.rodata x) :
    LeanSVM.Svm.ChainRefines fullCert.elfBytes fullCert.elfReplay.textChunk.bytes
      fullCert.optReplay.optProg.rodata 0 (fun cpi => cpi = defaultCpiHandler) miniMatcherEntry :=
  fullCert.toChainRefines_defaultCpi miniMatcherEntry (by decide +kernel) hTcb never

/-! ## Closed `NamedFrontendTcb` Discharge via `SourceSimKit` -/

private def accumBody : MonoCode :=
  .letBind 2 (.atom (.lit (.uint64 0))) (.letBind 3 (.app `UInt64.decEq [.var 0, .var 2]) (.cases 3 [(0,
  [], .letBind 4 (.atom (.lit (.uint64 1))) (.letBind 5 (.app `UInt64.sub [.var 0,
  .var 4]) (.letBind 6 (.atom (.lit (.uint64 10))) (.letBind 7 (.app `UInt64.add [.var 1,
  .var 6]) (.letBind 8 (.app `LeanSVM.Svm.RealBytesChainProg.accumLegs [.var 5, .var 7]) (.ret 8)))))), (1, [],
  .ret 1)] none))

private theorem accumLegs_safePath_aux (n : Nat) :
    ∀ (rem acc : UInt64) (dst : MonoVar) (body : MonoCode)
      (e0 : MonoEnv) (k : List MonoFrame) (mc : MonoMach), rem.toNat = n →
    SafePath monoProg monoRodata
      (.running accumBody ((MonoEnv.empty.bind 0 (.scalar rem)).bind 1 (.scalar acc))
        (.call dst body e0 :: k) mc)
      (.running body (e0.bind dst (.scalar (accumLegs rem acc))) k mc) := by
  refine Nat.strongRecOn n ?_
  intro m ih rem acc dst body e0 k mc hN
  let ea := (MonoEnv.empty.bind 0 (.scalar rem)).bind 1 (.scalar acc)
  let e2 := ea.bind 2 (.scalar 0)
  refine .cons (safe_not_load rfl) (.letVal rfl)
    (.cons (safe_not_load rfl) (.letVal (evalRhs_u64_decEq e2 mc 0 2 rem 0 rfl rfl rfl)) ?_)
  by_cases h0 : rem = 0
  · subst h0
    have hRes : accumLegs 0 acc = acc := by
      unfold accumLegs
      simp
    rw [hRes]
    exact .cons (safe_not_load rfl) (.casesTake rfl)
      (.cons (safe_not_load rfl) (.retFrame rfl) (.refl _))
  · rw [beq_false_of_ne h0]
    let e4 := ((e2.bind 3 (.scalar (boolW false))).bind 4 (.scalar 1))
    let e6 := ((e4.bind 5 (.scalar (rem - 1))).bind 6 (.scalar 10))
    let e7 := e6.bind 7 (.scalar (acc + 10))
    have hCall : evalRhs monoProg monoRodata e7 mc
        (.app `LeanSVM.Svm.RealBytesChainProg.accumLegs [.var 5, .var 7]) =
        .call accumBody ((MonoEnv.empty.bind 0 (.scalar (rem - 1))).bind 1 (.scalar (acc + 10))) := by
      simp only [evalRhs, evalAtoms, evalAtom, Bind.bind, Option.bind, Pure.pure,
        findDecl, monoProg, List.find?, accumBody]
      rfl
    have hLt : (rem - 1).toNat < m := by
      have hNe : rem.toNat ≠ 0 := fun hz => h0 (UInt64.toNat_inj.mp hz)
      have hPos : 0 < rem.toNat := Nat.pos_of_ne_zero hNe
      have h1 : (1 : UInt64).toNat = 1 := rfl
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hN]
      omega
    have hRec := ih (rem - 1).toNat hLt (rem - 1) (acc + 10) 8 (.ret 8) e7 (.call dst body e0 :: k) mc rfl
    rw [show accumLegs rem acc = accumLegs (rem - 1) (acc + 10) from by
      rw [accumLegs, dite_eq_right (fun h => absurd h h0)]]
    refine .cons (safe_not_load rfl) (.casesTake rfl)
      (.cons (safe_not_load rfl) (.letVal rfl)
      (.cons (safe_not_load rfl) (.letVal (evalRhs_u64_sub e4 mc 0 4 rem 1 rfl rfl rfl))
      (.cons (safe_not_load rfl) (.letVal rfl)
      (.cons (safe_not_load rfl) (.letVal (evalRhs_u64_add e6 mc 1 6 acc 10 rfl rfl rfl))
      (.cons (safe_not_load rfl) (.letCall hCall)
      (hRec.trans (.cons (safe_not_load rfl) (.retFrame rfl) (.refl _))))))))

private def expectedOutcome (mem : UInt64 → UInt8) (host : CompileProofs.SvmMeta) : Output :=
  let n := loadBytes mem ACC_MEM_LO .b8
  if n = 0 then ⟨1, mem, host⟩
  else
    let dlen := loadBytes mem (ACC_MEM_LO + 88) .b8
    if dlen < 24 then ⟨2, mem, host⟩
    else
      let op := loadBytes mem (ACC_MEM_LO + 96) .b8
      let arg := loadBytes mem (ACC_MEM_LO + 104) .b8
      if op = 0 then
        let clamped := if arg ≤ 4 then arg else 4
        ⟨0, storeBytes mem (ACC_MEM_LO + 112) .b8 (accumLegs clamped 0), host⟩
      else if op = 1 then
        let clamped := if arg ≤ 100 then arg else 100
        ⟨0, storeBytes mem (ACC_MEM_LO + 112) .b8 clamped, host⟩
      else ⟨3, mem, host⟩

private theorem expectedOutcome_finalHost (mem : UInt64 → UInt8) (host : CompileProofs.SvmMeta) :
    (expectedOutcome mem host).finalHost = host := by
  unfold expectedOutcome
  by_cases hn : loadBytes mem ACC_MEM_LO .b8 = 0
  · simp [hn]
  · by_cases hd : loadBytes mem (ACC_MEM_LO + 88) .b8 < 24
    · simp [hn, hd]
    · by_cases hop0 : loadBytes mem (ACC_MEM_LO + 96) .b8 = 0
      · simp [hn, hd, hop0]
      · by_cases hop1 : loadBytes mem (ACC_MEM_LO + 96) .b8 = 1
        · simp [hn, hd, hop1]
        · simp [hn, hd, hop0, hop1]

private theorem miniMatcher_safePath (x : Input) (hPtr : x.ptr = ACC_MEM_LO) :
    SafePath monoProg monoRodata (MonoState.init monoProg x)
      (.halted (expectedOutcome x.initMem x.hostState)) := by
  let mc0 : MonoMach := ⟨x.initMem, x.hostState, x.initStackSp⟩
  have hInit : MonoState.init monoProg x =
      .running (monoProg.decls.head (by decide)).body (MonoEnv.empty.bind 0 (.scalar ACC_MEM_LO)) [] mc0 := by
    unfold MonoState.init monoProg
    rw [hPtr]
    rfl
  rw [hInit]
  let n := loadBytes x.initMem ACC_MEM_LO .b8
  let dlen := loadBytes x.initMem (ACC_MEM_LO + 88) .b8
  let op := loadBytes x.initMem (ACC_MEM_LO + 96) .b8
  let arg := loadBytes x.initMem (ACC_MEM_LO + 104) .b8
  let e1 := (MonoEnv.empty.bind 0 (.scalar ACC_MEM_LO)).bind 1 .erased
  let e5 := (((e1.bind 2 (okVal (.scalar n))).bind 3 (.scalar n)).bind 4 .erased).bind 5 (.scalar 0)
  refine .cons (safe_not_load rfl) (.letVal rfl)
    (.cons (safe_load8 rfl ⟨by decide, by decide⟩) (.letVal (evalRhs_rawLoadU64 e1 mc0 0 1 ACC_MEM_LO rfl rfl rfl))
    (.cons (safe_not_load rfl) (.casesTake rfl)
    (.cons (safe_not_load rfl) (.letVal rfl)
    (.cons (safe_not_load rfl) (.letVal (evalRhs_u64_decEq e5 mc0 3 5 n 0 rfl rfl rfl)) ?_))))
  by_cases hn : n = 0
  · simp only [expectedOutcome, n, hn, ↓reduceIte, beq_self_eq_true]
    exact .cons (safe_not_load rfl) (.casesTake rfl)
      (.cons (safe_not_load rfl) (.letVal rfl)
      (.cons (safe_not_load rfl) (.letVal rfl)
      (.cons (safe_not_load rfl) (.retTop rfl) (.refl _))))
  · rw [beq_false_of_ne hn]
    let e7 := (e5.bind 6 (.scalar (boolW false))).bind 7 (.scalar 88)
    let e8 := e7.bind 8 (.scalar (ACC_MEM_LO + 88))
    let e12 := (((e8.bind 9 (okVal (.scalar dlen))).bind 10 (.scalar dlen)).bind 11 .erased).bind 12 (.scalar 24)
    refine .cons (safe_not_load rfl) (.casesTake rfl)
      (.cons (safe_not_load rfl) (.letVal rfl)
      (.cons (safe_not_load rfl) (.letVal (evalRhs_u64_add e7 mc0 0 7 ACC_MEM_LO 88 rfl rfl rfl))
      (.cons (safe_load8 rfl ⟨by decide, by decide⟩)
        (.letVal (evalRhs_rawLoadU64 e8 mc0 8 4 (ACC_MEM_LO + 88) rfl rfl rfl))
      (.cons (safe_not_load rfl) (.casesTake rfl)
      (.cons (safe_not_load rfl) (.letVal rfl)
      (.cons (safe_not_load rfl) (.letVal (evalRhs_u64_decLt e12 mc0 10 12 dlen 24 rfl rfl rfl)) ?_))))))
    by_cases hd : dlen < 24
    · simp only [expectedOutcome, n, dlen, hn, hd, decide_true, ↓reduceIte]
      exact .cons (safe_not_load rfl) (.casesTake rfl)
        (.cons (safe_not_load rfl) (.letVal rfl)
        (.cons (safe_not_load rfl) (.letVal rfl)
        (.cons (safe_not_load rfl) (.retTop rfl) (.refl _))))
    · simp only [hd, decide_false]
      let e14 := (e12.bind 13 (.scalar (boolW false))).bind 14 (.scalar 96)
      let e15 := e14.bind 15 (.scalar (ACC_MEM_LO + 96))
      let e19 := (((e15.bind 16 (okVal (.scalar op))).bind 17 (.scalar op)).bind 18 .erased).bind 19 (.scalar 104)
      let e20 := e19.bind 20 (.scalar (ACC_MEM_LO + 104))
      let e23 := ((e20.bind 21 (okVal (.scalar arg))).bind 22 (.scalar arg)).bind 23 .erased
      let jp24 := MonoCode.letBind 26 (.app `LeanSVM.Svm.RealBytesChainProg.accumLegs [.var 25, .var 5])
        (.letBind 27 (.atom (.lit (.uint64 112))) (.letBind 28 (.app `UInt64.add [.var 0, .var 27])
        (.letBind 29 (.app `LeanSVM.rawStoreU64 [.var 28, .var 26, .var 23]) (.cases 29 [(0, [30, 31],
        .letBind 32 (.ctor 0 []) (.letBind 33 (.ctor 0 [.var 32, .var 31]) (.ret 33))), (1, [30, 31],
        .unreach)] none))))
      let jp26 := MonoCode.letBind 28 (.atom (.lit (.uint64 112))) (.letBind 29 (.app `UInt64.add [.var 0,
        .var 28]) (.letBind 30 (.app `LeanSVM.rawStoreU64 [.var 29, .var 27, .var 23]) (.cases 30 [(0, [31, 32],
        .letBind 33 (.ctor 0 []) (.letBind 34 (.ctor 0 [.var 33, .var 32]) (.ret 34))), (1, [31, 32],
        .unreach)] none)))
      let eJp := (e23.bindJp 24 [25] jp24).bindJp 26 [27] jp26
      refine .cons (safe_not_load rfl) (.casesTake rfl)
        (.cons (safe_not_load rfl) (.letVal rfl)
        (.cons (safe_not_load rfl) (.letVal (evalRhs_u64_add e14 mc0 0 14 ACC_MEM_LO 96 rfl rfl rfl))
        (.cons (safe_load8 rfl ⟨by decide, by decide⟩)
          (.letVal (evalRhs_rawLoadU64 e15 mc0 15 11 (ACC_MEM_LO + 96) rfl rfl rfl))
        (.cons (safe_not_load rfl) (.casesTake rfl)
        (.cons (safe_not_load rfl) (.letVal rfl)
        (.cons (safe_not_load rfl) (.letVal (evalRhs_u64_add e19 mc0 0 19 ACC_MEM_LO 104 rfl rfl rfl))
        (.cons (safe_load8 rfl ⟨by decide, by decide⟩)
          (.letVal (evalRhs_rawLoadU64 e20 mc0 20 18 (ACC_MEM_LO + 104) rfl rfl rfl))
        (.cons (safe_not_load rfl) (.casesTake rfl)
        (.cons (safe_not_load rfl) .jpDef
        (.cons (safe_not_load rfl) .jpDef
        (.cons (safe_not_load rfl) (.letVal (evalRhs_u64_decEq eJp mc0 17 5 op 0 rfl rfl rfl)) ?_)))))))))))
      have finishJp24 : ∀ (c : UInt64),
          SafePath monoProg monoRodata (.running jp24 (e23.bind 25 (.scalar c)) [] mc0)
            (.halted ⟨0, storeBytes x.initMem (ACC_MEM_LO + 112) .b8 (accumLegs c 0), x.hostState⟩) := by
        intro c
        let ej := e23.bind 25 (.scalar c)
        have hCall : evalRhs monoProg monoRodata ej mc0
            (.app `LeanSVM.Svm.RealBytesChainProg.accumLegs [.var 25, .var 5]) =
            .call accumBody ((MonoEnv.empty.bind 0 (.scalar c)).bind 1 (.scalar 0)) := by
          simp only [evalRhs, evalAtoms, evalAtom, Bind.bind, Option.bind, Pure.pure,
            findDecl, monoProg, List.find?, accumBody]
          rfl
        let ej2 := (ej.bind 26 (.scalar (accumLegs c 0))).bind 27 (.scalar 112)
        let ej3 := ej2.bind 28 (.scalar (ACC_MEM_LO + 112))
        refine .cons (safe_not_load rfl) (.letCall hCall)
          ((accumLegs_safePath_aux c.toNat c 0 26 _ ej [] mc0 rfl).trans
          (.cons (safe_not_load rfl) (.letVal rfl)
          (.cons (safe_not_load rfl) (.letVal (evalRhs_u64_add ej2 mc0 0 27 ACC_MEM_LO 112 rfl rfl rfl))
          (.cons (safe_not_load rfl)
            (.letVal (evalRhs_rawStoreU64 ej3 mc0 28 26 23 (ACC_MEM_LO + 112) (accumLegs c 0) rfl rfl rfl rfl))
          (.cons (safe_not_load rfl) (.casesTake rfl)
          (.cons (safe_not_load rfl) (.letVal rfl)
          (.cons (safe_not_load rfl) (.letVal rfl)
          (.cons (safe_not_load rfl) (.retTop rfl) (.refl _)))))))))
      have finishJp26 : ∀ (c : UInt64),
          SafePath monoProg monoRodata (.running jp26 ((e23.bindJp 24 [25] jp24).bind 27 (.scalar c)) [] mc0)
            (.halted ⟨0, storeBytes x.initMem (ACC_MEM_LO + 112) .b8 c, x.hostState⟩) := by
        intro c
        let ej1 := ((e23.bindJp 24 [25] jp24).bind 27 (.scalar c)).bind 28 (.scalar 112)
        let ej2 := ej1.bind 29 (.scalar (ACC_MEM_LO + 112))
        exact .cons (safe_not_load rfl) (.letVal rfl)
          (.cons (safe_not_load rfl) (.letVal (evalRhs_u64_add ej1 mc0 0 28 ACC_MEM_LO 112 rfl rfl rfl))
          (.cons (safe_not_load rfl)
            (.letVal (evalRhs_rawStoreU64 ej2 mc0 29 27 23 (ACC_MEM_LO + 112) c rfl rfl rfl rfl))
          (.cons (safe_not_load rfl) (.casesTake rfl)
          (.cons (safe_not_load rfl) (.letVal rfl)
          (.cons (safe_not_load rfl) (.letVal rfl)
          (.cons (safe_not_load rfl) (.retTop rfl) (.refl _)))))))
      by_cases hop0 : op = 0
      · simp only [expectedOutcome, n, dlen, op, hn, hd, hop0, ↓reduceIte, beq_self_eq_true]
        let e29 := (eJp.bind 28 (.scalar (boolW true))).bind 29 (.scalar 4)
        refine .cons (safe_not_load rfl) (.casesTake rfl)
          (.cons (safe_not_load rfl) (.letVal rfl)
          (.cons (safe_not_load rfl) (.letVal (evalRhs_u64_decLe e29 mc0 22 29 arg 4 rfl rfl rfl)) ?_))
        by_cases hle : arg ≤ 4
        · have hle' : loadBytes x.initMem (ACC_MEM_LO + 104) .b8 ≤ 4 := hle
          simp only [hle, hle', decide_true, ↓reduceIte]
          exact .cons (safe_not_load rfl) (.casesTake rfl)
            (.cons (safe_not_load rfl) (.jmp (e' := e23.bind 25 (.scalar arg)) (b := jp24) rfl)
              (finishJp24 arg))
        · have hle' : ¬ loadBytes x.initMem (ACC_MEM_LO + 104) .b8 ≤ 4 := hle
          simp only [hle, hle', decide_false, ↓reduceIte]
          exact .cons (safe_not_load rfl) (.casesTake rfl)
            (.cons (safe_not_load rfl) (.jmp (e' := e23.bind 25 (.scalar 4)) (b := jp24) rfl)
              (finishJp24 4))
      · rw [beq_false_of_ne hop0]
        let e29 := (eJp.bind 28 (.scalar (boolW false))).bind 29 (.scalar 1)
        refine .cons (safe_not_load rfl) (.casesTake rfl)
          (.cons (safe_not_load rfl) (.letVal rfl)
          (.cons (safe_not_load rfl) (.letVal (evalRhs_u64_decEq e29 mc0 17 29 op 1 rfl rfl rfl)) ?_))
        by_cases hop1 : op = 1
        · simp only [expectedOutcome, n, dlen, op, hn, hd, hop1, ↓reduceIte, beq_self_eq_true,
            show (1 : UInt64) ≠ 0 from by decide]
          let e31 := (e29.bind 30 (.scalar (boolW true))).bind 31 (.scalar 100)
          refine .cons (safe_not_load rfl) (.casesTake rfl)
            (.cons (safe_not_load rfl) (.letVal rfl)
            (.cons (safe_not_load rfl) (.letVal (evalRhs_u64_decLe e31 mc0 22 31 arg 100 rfl rfl rfl)) ?_))
          by_cases hle : arg ≤ 100
          · have hle' : loadBytes x.initMem (ACC_MEM_LO + 104) .b8 ≤ 100 := hle
            simp only [hle, hle', decide_true, ↓reduceIte]
            exact .cons (safe_not_load rfl) (.casesTake rfl)
              (.cons (safe_not_load rfl)
                (.jmp (e' := (e23.bindJp 24 [25] jp24).bind 27 (.scalar arg)) (b := jp26) rfl)
                (finishJp26 arg))
          · have hle' : ¬ loadBytes x.initMem (ACC_MEM_LO + 104) .b8 ≤ 100 := hle
            simp only [hle, hle', decide_false, ↓reduceIte]
            exact .cons (safe_not_load rfl) (.casesTake rfl)
              (.cons (safe_not_load rfl)
                (.jmp (e' := (e23.bindJp 24 [25] jp24).bind 27 (.scalar 100)) (b := jp26) rfl)
                (finishJp26 100))
        · simp only [expectedOutcome, n, dlen, op, hn, hd, hop0, hop1, beq_false_of_ne hop1, ↓reduceIte]
          exact .cons (safe_not_load rfl) (.casesTake rfl)
            (.cons (safe_not_load rfl) (.letVal rfl)
            (.cons (safe_not_load rfl) (.letVal rfl)
            (.cons (safe_not_load rfl) (.retTop rfl) (.refl _))))

private theorem miniMatcher_run_eq (s : SvmState) :
    let out := expectedOutcome s.mem s.toMeta
    SolanaM.runEntry (miniMatcherEntry ACC_MEM_LO) s =
      (out.retCode, { s with mem := out.finalMem }) := by
  have hR0 := CompileProofs.svmState_readU64_eq_loadBytes s ACC_MEM_LO
  have hR88 := CompileProofs.svmState_readU64_eq_loadBytes s (ACC_MEM_LO + 88)
  have hR96 := CompileProofs.svmState_readU64_eq_loadBytes s (ACC_MEM_LO + 96)
  have hR104 := CompileProofs.svmState_readU64_eq_loadBytes s (ACC_MEM_LO + 104)
  dsimp only [SolanaM.runEntry, miniMatcherEntry, rawLoadU64, Bind.bind, SolanaM.bind, expectedOutcome]
  rw [hR0]
  by_cases hn : loadBytes s.mem ACC_MEM_LO .b8 = 0
  · simp only [hn, beq_self_eq_true, ↓reduceIte, SolanaM.fail]
    rfl
  · simp only [hn, beq_false_of_ne hn, Bool.false_eq_true, ↓reduceIte, rawLoadU64, SolanaM.bind]
    rw [hR88]
    by_cases hd : loadBytes s.mem (ACC_MEM_LO + 88) .b8 < 24
    · simp only [hd, ↓reduceIte, SolanaM.fail]
      rfl
    · simp only [hd, ↓reduceIte, rawLoadU64, SolanaM.bind]
      rw [hR96, hR104]
      by_cases hop0 : loadBytes s.mem (ACC_MEM_LO + 96) .b8 = 0
      · simp only [hop0, beq_self_eq_true, ↓reduceIte, rawStoreU64, SolanaM.bind, SolanaM.pure,
          Pure.pure, writeU64_eq_with_mem]
      · simp only [hop0, beq_false_of_ne hop0, Bool.false_eq_true, ↓reduceIte]
        by_cases hop1 : loadBytes s.mem (ACC_MEM_LO + 96) .b8 = 1
        · simp only [hop1, beq_self_eq_true, ↓reduceIte, rawStoreU64, SolanaM.bind, SolanaM.pure,
            Pure.pure, writeU64_eq_with_mem]
        · simp only [hop1, beq_false_of_ne hop1, Bool.false_eq_true, ↓reduceIte, SolanaM.fail]
          rfl

/-- Fully closed `NamedFrontendTcb` for `miniMatcherEntry` via `SourceSimKit`. -/
theorem miniMatcher_frontendTcb : NamedFrontendTcb fullCert miniMatcherEntry :=
  namedFrontendTcb_of_allocFree_noExtern fullCert miniMatcherEntry
    (by decide +kernel) (by decide) rfl (by decide +kernel)
    expectedOutcome expectedOutcome_finalHost miniMatcher_safePath miniMatcher_run_eq
    (fun _ s errCode post _ hErr => by
      dsimp only [miniMatcherEntry, rawLoadU64, Bind.bind, SolanaM.bind] at hErr
      cases hn : (s.readU64 ACC_MEM_LO == 0)
      · simp only [hn, Bool.false_eq_true, ↓reduceIte, rawLoadU64, SolanaM.bind] at hErr
        by_cases hd : s.readU64 (ACC_MEM_LO + 88) < 24
        · simp only [hd, ↓reduceIte, SolanaM.fail] at hErr
          cases hErr
          decide
        · simp only [hd, ↓reduceIte, rawLoadU64, SolanaM.bind] at hErr
          cases hop0 : (s.readU64 (ACC_MEM_LO + 96) == 0)
          · simp only [hop0, Bool.false_eq_true, ↓reduceIte] at hErr
            cases hop1 : (s.readU64 (ACC_MEM_LO + 96) == 1)
            · simp only [hop1, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at hErr
              cases hErr
              decide
            · simp only [hop1, ↓reduceIte, rawStoreU64, SolanaM.bind] at hErr
              cases hErr
          · simp only [hop0, ↓reduceIte, rawStoreU64, SolanaM.bind] at hErr
            cases hErr
      · simp only [hn, ↓reduceIte, SolanaM.fail] at hErr
        cases hErr
        decide)

/-- **ZERO-PREMISE END-TO-END `ChainRefines` THEOREM (`lean-svm#127`):**
    Closes the entire compiler-to-ELF-bytes chain for the real 616-byte Solana-ABI compiled
    `miniMatcherEntry` ELF (`SHA-256 = 79fe04667222d9ee84513a42b9c00cc2161019fd01d2caad78a279e59117e2ab`)
    with ZERO undischarged cert/facts/hostSafe/frontend hypotheses and ZERO `computeRegFacts`. -/
theorem realBytesChain_chainRefines :
    LeanSVM.Svm.ChainRefines fullCert.elfBytes fullCert.elfReplay.textChunk.bytes
      fullCert.optReplay.optProg.rodata 0 (fun cpi => cpi = defaultCpiHandler) miniMatcherEntry :=
  chainRefines_of_tcb miniMatcher_frontendTcb fun x s h hs =>
    (sourceCorrespondence_of_path fullCert miniMatcherEntry expectedOutcome
      expectedOutcome_finalHost miniMatcher_safePath miniMatcher_run_eq).never_refuses
        x s h.inputRep ⟨h, hs⟩

/-! ## Concrete Agave Serialized Transaction Witnesses (Succeeding `okRefines` + Rejecting `errRefines`) -/

theorem serializeTxWithRodata_empty_eq (c : Chain) (metas : List TxAccMeta)
    (progId : Pubkey) :
    serializeTxWithRodata 0 ByteArray.empty c metas [] ByteArray.empty progId
      defaultCpiHandler sbpfInitStackSp =
    serializeTxWithCpiSp c metas [] ByteArray.empty progId defaultCpiHandler sbpfInitStackSp := by
  have hMem : overlayRodata 0 ByteArray.empty
      (serializeTxWithCpiSp c metas [] ByteArray.empty progId defaultCpiHandler sbpfInitStackSp).mem =
      (serializeTxWithCpiSp c metas [] ByteArray.empty progId defaultCpiHandler sbpfInitStackSp).mem :=
    funext fun a => by simp [overlayRodata]
  dsimp only [serializeTxWithRodata]
  rw [hMem]

/-- Concrete 24-byte Account 0 buffer encoding `(op = 0, arg = 3, out = 0)` in little-endian. -/
def op0Arg3Data : ByteArray :=
  ByteArray.mk #[0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private theorem accumLegs_3_0 : accumLegs 3 0 = 30 := by
  rw [accumLegs, dite_eq_right (fun h => by cases h)]
  rw [accumLegs, dite_eq_right (fun h => by cases h)]
  rw [accumLegs, dite_eq_right (fun h => by cases h)]
  rw [accumLegs]
  simp only [show (3 - 1 - 1 - 1 : UInt64) = 0 from by decide, ↓reduceDIte]
  decide

/-- **SUCCEEDING** concrete 1-account Agave serialized transaction executing directly on the
    literal 616-byte ELF `.text` bytes via `realBytesChain_chainRefines.okRefines`:
    reads Account 0 `dataLen = 24`, `op = 0`, `arg = 3`, runs the compiled 3-iteration
    `accumLegs` loop, and proves observable Account 0 data mutation `0 → 30` at `ACC_MEM_LO + 112`. -/
theorem realBytesChain_one_acct_op0_raw_ok (progId acctKey : Pubkey) :
    let acct : ChainAcct := { key := acctKey, owner := progId, lamports := 1, data := op0Arg3Data }
    let chain : Chain := {
      accts := fun k => if k == acctKey then some acct else none,
      keysConsistent := fun k a h => by
        by_cases hk : k == acctKey
        · simp only [hk, ↓reduceIte, Option.some.injEq] at h
          subst h
          exact (beq_iff_eq.mp hk).symm
        · simp only [hk, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at h }
    let m : TxAccMeta := { key := acctKey, isWritable := true }
    let s := serializeTxWithRodata 0 ByteArray.empty chain [m] [] ByteArray.empty progId
      defaultCpiHandler sbpfInitStackSp
    let x := Input.ofSvmState ACC_MEM_LO s s.stackSp 0 (fun _ => False)
    let post := s.writeU64 (ACC_MEM_LO + 112) 30
    LeanSVM.Svm.RawOutcome fullCert.elfReplay.textChunk.bytes ByteArray.empty x 0 post ∧
      s.readU64 (ACC_MEM_LO + 112) = 0 ∧ post.readU64 (ACC_MEM_LO + 112) = 30 := by
  intro acct chain m s x post
  have hAcctEq : chain.acctOrEmpty acctKey = acct := by
    simp only [Chain.acctOrEmpty, chain, beq_self_eq_true, ↓reduceIte]
  have hSmall : ∀ m' ∈ [m],
      (chain.acctOrEmpty m'.key).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 := by
    intro m' hm
    simp only [List.mem_singleton] at hm
    subst hm
    rw [show m.key = acctKey from rfl, hAcctEq]
    show op0Arg3Data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64
    decide
  have hSpecs : txAccSpecs chain [m] [] =
      [{ isWritable := 1, key := acctKey, owner := progId, lamports := 1, dataLen := 24 }] := by
    simp only [txAccSpecs, txAccSpecsAux, findKeyIdx, List.reverse_nil, hAcctEq,
      List.contains_nil, Bool.false_eq_true, ↓reduceIte, metaIsWritable,
      List.any_cons, List.any_nil, Bool.or_false, beq_self_eq_true, Bool.true_and, m]
    rfl
  have hNW : ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs chain [m] []) + 8 +
      ByteArray.empty.size + 32 < 2 ^ 64 := by
    rw [hSpecs]
    simp only [totalAccsBytes, accOffsetNat, List.length_singleton, SerializedAccSpec.stride,
      Bool.false_eq_true, ↓reduceIte, ByteArray.size_empty]
    decide
  have hOut := RuntimeInputContract.of_serializeTxWithRodata 0 ByteArray.empty chain [m] []
    ByteArray.empty progId defaultCpiHandler sbpfInitStackSp (fun _ => False)
    (by decide) sbpfInitStackSp_geometry (by simp) hSmall hNW (fun _ h => h.elim)
  have hBase := serializeTxWithCpiSp_valid_input chain [m] [] ByteArray.empty progId
    defaultCpiHandler sbpfInitStackSp (by simp) hSmall hNW
  have hS : s = serializeTxWithCpiSp chain [m] [] ByteArray.empty progId
      defaultCpiHandler sbpfInitStackSp := serializeTxWithRodata_empty_eq chain [m] progId
  have hNum : s.readU64 ACC_MEM_LO = 1 := by
    rw [hS, hBase.numAccsEq, hSpecs]
    rfl
  have hDlen : s.readU64 (ACC_MEM_LO + 88) = 24 := by
    have hPos : 0 < (txAccSpecs chain [m] []).length := by
      rw [hSpecs]
      simp
    have hSlot := hBase.slotsValid 0 hPos
    have hSpec0 : (txAccSpecs chain [m] [])[0]'hPos =
        { isWritable := 1, key := acctKey, owner := progId, lamports := 1, dataLen := 24 } := by
      simp only [hSpecs, List.getElem_cons_zero]
    rw [hSpec0] at hSlot
    simp only [ValidAccSlot, Bool.false_eq_true, ↓reduceIte, accPtr] at hSlot
    have hAddr : (ACC_MEM_LO + 8 + UInt64.ofNat 0) + ABI.accDataLenOffset = ACC_MEM_LO + 88 := by decide
    rw [hS, ← hAddr]
    exact hSlot.2.2.2.2.2.2.2.1
  have hByte : ∀ i : Nat, i < 24 → s.mem (ACC_MEM_LO + 96 + UInt64.ofNat i) = byteArrayRead op0Arg3Data i := by
    intro i hi
    have hNonDup : ((txAccSpecs chain [m] [])[0]'(by rw [hSpecs]
                                                     simp)).isDup = false := by
      simp only [hSpecs, List.getElem_cons_zero]
    have hLtSz : i < (chain.acctOrEmpty ([m][0]'(by simp)).key).data.size := by
      simpa only [List.getElem_cons_zero, m, hAcctEq] using (show i < acct.data.size from hi)
    have hDb := serializeTx_data_byte chain [m] [] ByteArray.empty progId hSmall hNW
      (k := 0) (by simp) hNonDup (i := i) hLtSz
    have hAddr : AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs chain [m] []) 0) = ACC_MEM_LO + 96 := by
      simp only [hSpecs, AccountView.dataPtr, accPtr, accOffsetNat]
      decide
    rw [hAddr] at hDb
    simpa only [hS, serializeTxWithCpiSp, serializeTxWithCpi, List.getElem_cons_zero, m, hAcctEq] using hDb
  have hWord : ∀ (off : Nat), off + 8 ≤ 24 →
      ∀ i : Nat, i < 8 →
        s.mem (ACC_MEM_LO + 96 + UInt64.ofNat off + UInt64.ofNat i) = byteArrayRead op0Arg3Data (off + i) := by
    intro off hOff i hi
    rw [UInt64.add_assoc, ← UInt64.ofNat_add]
    exact hByte (off + i) (by omega)
  have hOp : s.readU64 (ACC_MEM_LO + 96) = 0 := by
    rw [readU64_of_mem_eq s (ACC_MEM_LO + 96) op0Arg3Data 0 (fun i hi => by
      have hw := hWord 0 (by decide) i hi
      rw [show ACC_MEM_LO + 96 + UInt64.ofNat 0 = ACC_MEM_LO + 96 from UInt64.add_zero _] at hw
      exact hw)]
    decide
  have hArg : s.readU64 (ACC_MEM_LO + 104) = 3 := by
    rw [readU64_of_mem_eq s (ACC_MEM_LO + 104) op0Arg3Data 8 (fun i hi => by
      rw [show ACC_MEM_LO + 104 = ACC_MEM_LO + 96 + UInt64.ofNat 8 from by decide]
      exact hWord 8 (by decide) i hi)]
    decide
  have hOutPre : s.readU64 (ACC_MEM_LO + 112) = 0 := by
    rw [readU64_of_mem_eq s (ACC_MEM_LO + 112) op0Arg3Data 16 (fun i hi => by
      rw [show ACC_MEM_LO + 112 = ACC_MEM_LO + 96 + UInt64.ofNat 16 from by decide]
      exact hWord 16 (by decide) i hi)]
    decide
  have hDisp : miniMatcherEntry ACC_MEM_LO s = .ok () post := by
    dsimp only [miniMatcherEntry, rawLoadU64, rawStoreU64, Bind.bind, Pure.pure,
      SolanaM.bind, SolanaM.pure]
    rw [hNum]
    simp only [show ((1 : UInt64) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
      rawLoadU64, SolanaM.bind]
    rw [hDlen]
    simp only [show ¬ ((24 : UInt64) < 24) from by decide, ↓reduceIte, rawLoadU64, SolanaM.bind]
    rw [hOp, hArg]
    simp only [beq_self_eq_true, ↓reduceIte, show (3 : UInt64) ≤ 4 from by decide,
      accumLegs_3_0, rawStoreU64, SolanaM.bind, SolanaM.pure]
    rfl
  exact ⟨realBytesChain_chainRefines.okRefines s x post
    ⟨chain, progId, [m], [], ByteArray.empty, defaultCpiHandler, rfl, hOut.1, rfl, rfl, hOut.2, rfl⟩
    hDisp, hOutPre, SvmState.readU64_writeU64_same s (ACC_MEM_LO + 112) 30⟩

/-- **REJECTING** concrete 0-account Agave serialized transaction executing directly on the
    literal 616-byte ELF `.text` bytes via `realBytesChain_chainRefines.errRefines` (`retCode = 1`). -/
theorem realBytesChain_zero_accts_raw_rejects (progId : Pubkey) :
    let emptyChain : Chain := { accts := fun _ => none }
    let s := serializeTxWithRodata 0 ByteArray.empty emptyChain [] [] ByteArray.empty progId
      defaultCpiHandler sbpfInitStackSp
    let x := Input.ofSvmState ACC_MEM_LO s s.stackSp 0 (fun _ => False)
    LeanSVM.Svm.RawOutcome fullCert.elfReplay.textChunk.bytes ByteArray.empty x 1 s := by
  intro emptyChain s x
  have hNW : ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs emptyChain [] []) + 8 +
      ByteArray.empty.size + 32 < 2 ^ 64 := by
    simp only [txAccSpecs, txAccSpecsAux, totalAccsBytes, accOffsetNat,
      List.length_nil, ByteArray.size_empty]
    decide
  have hOut := RuntimeInputContract.of_serializeTxWithRodata 0 ByteArray.empty emptyChain [] []
    ByteArray.empty progId defaultCpiHandler sbpfInitStackSp (fun _ => False)
    (by decide) sbpfInitStackSp_geometry (by simp) (by simp) hNW (fun _ h => h.elim)
  have hBase := serializeTxWithCpiSp_valid_input emptyChain [] [] ByteArray.empty progId
    defaultCpiHandler sbpfInitStackSp (by simp) (by simp) hNW
  have hNum : s.readU64 ACC_MEM_LO = 0 := by
    dsimp only [s]
    rw [serializeTxWithRodata_empty_eq emptyChain [] progId, hBase.numAccsEq]
    rfl
  have hDisp : miniMatcherEntry ACC_MEM_LO s = .err 1 s := by
    dsimp only [miniMatcherEntry, rawLoadU64, SolanaM.fail, Bind.bind, SolanaM.bind]
    rw [hNum]
    rfl
  exact realBytesChain_chainRefines.errRefines s x 1 s
    ⟨emptyChain, progId, [], [], ByteArray.empty, defaultCpiHandler, rfl, hOut.1, rfl, rfl, hOut.2, rfl⟩
    hDisp

/-! ## Read-Bounds Fact on the Same Real Bytes (`lean-svm#136`) -/

open LeanSVM.Compiler.DataLenBounds LeanSVM.Compiler.LowerIRBridge in
def readBoundsCert : DataLenBoundsCert :=
  (certifyReadBounds optProg).getD default

open LeanSVM.Compiler.DataLenBounds in
theorem readBoundsCert_checks :
    checkDataLenBounds readBoundsCert fullCert.optReplay.optProg = true := by
  decide +kernel

/-- `ChainRefines` for the 616-byte ELF, carrying the read-bounds fact for the optimized IR those
    bytes are compiled from. -/
theorem realBytesChain_chainRefinesReadSafe :
    LeanSVM.Svm.ChainRefinesReadSafe fullCert.elfBytes fullCert.elfReplay.textChunk.bytes
      fullCert.optReplay.optProg.rodata 0 (fun cpi => cpi = defaultCpiHandler) miniMatcherEntry
      readBoundsCert fullCert.optReplay.optProg :=
  fullCert.toChainRefinesReadSafe realBytesChain_chainRefines readBoundsCert_checks
    (by decide +kernel)

open LeanSVM.Compiler.DataLenBounds LeanSVM.Compiler.LowerIRBridge
  LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.LowerObservation in
/-- The premises of `readSafe` are satisfiable: on a 1-account Agave transaction with any account
    data below `2 ^ 20` bytes, every reachable access of the optimized IR is within `data_len`. -/
theorem realBytesChain_one_acct_reads_in_bounds (progId acctKey : Pubkey) (data : ByteArray)
    (hData : data.size < 2 ^ 20) :
    let acct : ChainAcct := { key := acctKey, owner := progId, lamports := 1, data := data }
    let chain : Chain := {
      accts := fun k => if k == acctKey then some acct else none,
      keysConsistent := fun k a h => by
        by_cases hk : k == acctKey
        · simp only [hk, ↓reduceIte, Option.some.injEq] at h
          subst h
          exact (beq_iff_eq.mp hk).symm
        · simp only [hk, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at h }
    let m : TxAccMeta := { key := acctKey, isWritable := true }
    let s := serializeTxWithRodata 0 ByteArray.empty chain [m] [] ByteArray.empty progId
      defaultCpiHandler sbpfInitStackSp
    let x := Input.ofSvmState ACC_MEM_LO s s.stackSp 0 (fun _ => False)
    ∃ (specs : List SerializedAccSpec) (hv : ValidSerializedInput s ACC_MEM_LO specs 0)
      (hP : LeanSVM.Svm.PlainAccounts specs 0), specs.length = 1 ∧
      ∀ (b0 : Block) (c : IRCursor),
        findBlock? fullCert.optReplay.optProg.entry.blocks.toList 0 = some b0 →
        IRReachWithCalls fullCert.optReplay.optProg
          (initCursor fullCert.optReplay.optProg x b0) c →
        ∀ (st : Stmt) (rest : List Stmt), c.stmts = st :: rest →
          StmtAccessInBounds ((LeanSVM.Svm.serializedLayout hv hP 0 (by decide)).liveRegions
            c.st.mem) c.st st := by
  intro acct chain m s x
  have hAcctEq : chain.acctOrEmpty acctKey = acct := by
    simp only [Chain.acctOrEmpty, chain, beq_self_eq_true, ↓reduceIte]
  have hSmall : ∀ m' ∈ [m],
      (chain.acctOrEmpty m'.key).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 := by
    intro m' hm
    simp only [List.mem_singleton] at hm
    subst hm
    rw [show m.key = acctKey from rfl, hAcctEq]
    show data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64
    have hR : ABI.accStrideRoundAdd.toNat = 10343 := rfl
    omega
  have hLen : (UInt64.ofNat data.size).toNat = data.size := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hSpecs : txAccSpecs chain [m] [] =
      [{ isWritable := 1, key := acctKey, owner := progId, lamports := 1,
         dataLen := UInt64.ofNat data.size }] := by
    simp only [txAccSpecs, txAccSpecsAux, findKeyIdx, List.reverse_nil, hAcctEq,
      List.contains_nil, Bool.false_eq_true, ↓reduceIte, metaIsWritable,
      List.any_cons, List.any_nil, Bool.or_false, beq_self_eq_true, Bool.true_and, m]
    rfl
  have hTot : totalAccsBytes (txAccSpecs chain [m] []) ≤ data.size + 10343 := by
    have hR : ABI.accStrideRoundAdd.toNat = 10343 := rfl
    have hB := accStride_bounds (UInt64.ofNat data.size) (by omega)
    rw [hSpecs]
    simp only [totalAccsBytes, accOffsetNat, List.length_singleton, SerializedAccSpec.stride,
      Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    exact Nat.le_trans hB.2 (by rw [hLen, hR]
                                exact Nat.le_refl _)
  have hNW : ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs chain [m] []) + 8 +
      ByteArray.empty.size + 32 < 2 ^ 64 := by
    have hA : ACC_MEM_LO.toNat = 0x400000000 := rfl
    simp only [ByteArray.size_empty]
    omega
  have hOut := RuntimeInputContract.of_serializeTxWithRodata 0 ByteArray.empty chain [m] []
    ByteArray.empty progId defaultCpiHandler sbpfInitStackSp (fun _ => False)
    (by decide) sbpfInitStackSp_geometry (by simp) hSmall hNW (fun _ h => h.elim)
  have hBase := serializeTxWithCpiSp_valid_input chain [m] [] ByteArray.empty progId
    defaultCpiHandler sbpfInitStackSp (by simp) hSmall hNW
  have hS : s = serializeTxWithCpiSp chain [m] [] ByteArray.empty progId
      defaultCpiHandler sbpfInitStackSp := serializeTxWithRodata_empty_eq chain [m] progId
  have hv : ValidSerializedInput s ACC_MEM_LO (txAccSpecs chain [m] []) 0 := by
    rw [hS]
    exact hBase
  have hP : LeanSVM.Svm.PlainAccounts (txAccSpecs chain [m] []) 0 :=
    { noDup := fun a ha => by
        rw [hSpecs, List.mem_singleton] at ha
        subst ha
        rfl
      small := by
        have h0 : (0 : UInt64).toNat = 0 := rfl
        omega }
  have hOne : (txAccSpecs chain [m] []).length = 1 := by
    rw [hSpecs]
    rfl
  refine ⟨_, hv, hP, hOne, fun b0 c hB0 hReach st rest hSt => ?_⟩
  refine realBytesChain_chainRefinesReadSafe.readSafe s x
    ⟨chain, progId, [m], [], ByteArray.empty, defaultCpiHandler, rfl, hOut.1, rfl, rfl, hOut.2, rfl⟩
    _ 0 hv hP (by decide) ?_ (Or.inl (by decide +kernel)) b0 c hB0 hReach st rest hSt
  rw [hOne, show readBoundsCert.minSlots = 1 by decide +kernel]
  exact Nat.le_refl 1

end LeanSVM.Svm.RealBytesChainTest

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Svm.RealBytesChainTest."
