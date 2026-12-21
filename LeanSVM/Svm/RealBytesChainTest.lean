/-
  LeanSVM.Svm.RealBytesChainTest (`lean-svm#127`):
  Real, closed, non-trivial end-to-end compiler-to-ELF-bytes witness for `miniMatcherEntry`
  (31 real sBPF v3 instructions, 584-byte ELF, SHA-256
  `444f54b4b788f31e884c67de217664ea72318e82503a60836e115d3e84cd57ce`, multi-opcode dispatch,
  account header check, multi-leg accumulation loop, arithmetic clamp, account writes, 0 syscalls).

  Discharges EVERY certificate, dataflow fact (pure facts-as-data, ZERO `computeRegFacts` /
  `computeNarrowFacts`), host-safety (`HostSafeCert.checkHostSafePure`), ELF readback
  (`ElfReplay.readback_universal`), SHA-256 (`SHA256Trace`), and `NamedFrontendTcb` obligation
  strictly under `[propext, Classical.choice, Quot.sound]`.
-/
import LeanSVM.Svm.RealBytesChainCertData
import LeanSVM.Verify.Hygiene

set_option autoImplicit false

namespace LeanSVM.Svm.RealBytesChainTest

open LeanSVM SBPF Verify Compiler LowerSource LowerSemantics LowerCertificate LowerProgramReplay
open LowerFactsReplay OptimizeReplay CertifiedEmission MachineReplay MachineReplayFast ElfReplay
open CertificateSHA256 CertificateSHA256Chunks LowerReachEndToEnd SpillReachability
open LowerObservation ExecutionContract ProgramRefinement Proofs EntrypointSemantics
open StrictElfDischargeCursor HostSafeCert LeanSVM.Svm.RealBytesChainProg
open LeanSVM.Svm.RealBytesChainData LeanSVM.Svm.RealBytesChainCertData

def checkedRegFacts : CheckedRegFacts rawProg :=
  CheckedRegFacts.ofParts rawProg regFactsCert (by decide +kernel) (by decide +kernel)
    [] rfl

def checkedNarrowFacts : CheckedNarrowFacts rawProg :=
  CheckedNarrowFacts.ofParts rawProg narrowFactsCert (by decide +kernel) (by decide +kernel)
    [] rfl

def lowerReplay : LowerProgramReplay .cursorScratch :=
  ⟨monoProg, monoRodata, rawProg, lowerCert, checkedRegFacts, checkedNarrowFacts,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel,
   ⟨none, by decide +kernel⟩,
   [], rfl, by decide +kernel⟩

def optReplay : OptProgramReplay :=
  ⟨rawProg, optProg, optCert,
   FunctionOptReplay.ofTrace rawProg.entry optProg.entry optCert.entryTrace
     (by decide +kernel) (by decide +kernel),
   [],
   rfl, rfl, rfl, rfl, rfl, rfl, by decide +kernel, rfl⟩

def machReplay : MachineReplay :=
  ⟨optProg, wholeInsns,
   entryCertSpec.toFunctionReplay optProg wholeInsns optProg.entry 0 (by decide +kernel),
   [],
   by decide +kernel, rfl, rfl, rfl, rfl, rfl, rfl, trivial,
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
    expectedSize := 584,
    expectedSha256Hex := "444f54b4b788f31e884c67de217664ea72318e82503a60836e115d3e84cd57ce",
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
theorem chainRefines_of_tcb (hTcb : NamedFrontendTcb fullCert LeanSVM.Svm.RealBytesChainProg.miniMatcherEntry) :
    LeanSVM.Svm.ChainRefines fullCert.elfBytes fullCert.elfReplay.textChunk.bytes
      fullCert.optReplay.optProg.rodata (if fullCert.optReplay.optProg.rodata.size > 0 then 8 else 0)
      (fun cpi => cpi = defaultCpiHandler) LeanSVM.Svm.RealBytesChainProg.miniMatcherEntry :=
  fullCert.toChainRefines_defaultCpi LeanSVM.Svm.RealBytesChainProg.miniMatcherEntry (by decide +kernel) hTcb

/-! ## Closed `NamedFrontendTcb` Discharge & Zero-Premise `ChainRefines` -/

private def SafeMonoState (s : MonoState) : Prop :=
  ∀ dst fn args body env k mc w addr,
    s = .running (.letBind dst (.app fn args) body) env k mc →
    loadOps.lookup fn = some w → args.head?.bind (evalAtom env) = some (.scalar addr) →
    BytesInAccountMem addr (memSizeNat w)

private def codeIsLoad : MonoCode → Bool
  | .letBind _ (.app fn _) _ => (loadOps.lookup fn).isSome
  | _ => false

private theorem safe_not_load {c : MonoCode} {e : MonoEnv} {k : List MonoFrame} {mc : MonoMach}
    (h : codeIsLoad c = false) : SafeMonoState (.running c e k mc) := by
  intro dst fn args body env k' mc' w addr hm hLk _
  cases (MonoState.running.inj hm).1
  simp only [codeIsLoad, hLk, Option.isSome_some, Bool.true_eq_false] at h

private theorem safe_load8 {dst : MonoVar} {vp vs : MonoVar} {body : MonoCode}
    {e : MonoEnv} {k : List MonoFrame} {mc : MonoMach} {addr : UInt64}
    (hP : e.vars vp = some (.scalar addr)) (hAcc : BytesInAccountMem addr 8) :
    SafeMonoState (.running (.letBind dst (.app `LeanSVM.rawLoadU64 [.var vp, .var vs]) body) e k mc) := by
  intro dst' fn args body' env k' mc' w addr' hm hLk hArg
  obtain ⟨hC, rfl, _, _⟩ := MonoState.running.inj hm
  cases hC
  rw [show loadOps.lookup `LeanSVM.rawLoadU64 = some .b8 from rfl] at hLk
  cases hLk
  simp only [List.head?_cons, Option.bind_some, evalAtom, hP, Option.some.injEq,
    MonoVal.scalar.injEq] at hArg
  exact hArg ▸ hAcc

private inductive SafePath : MonoState → MonoState → Prop where
  | refl (s) : SafePath s s
  | cons {a b c} : SafeMonoState a → MonoStep monoProg monoRodata a b → SafePath b c → SafePath a c

private theorem SafePath.trans {a b c : MonoState} (p : SafePath a b) (q : SafePath b c) :
    SafePath a c := by
  induction p with
  | refl => exact q
  | cons ha hab _ ih => exact .cons ha hab (ih q)

private theorem SafePath.toStar {a b : MonoState} (p : SafePath a b) :
    MonoStepStar monoProg monoRodata a b := by
  induction p with
  | refl s => exact .refl s
  | cons _ hab _ ih => exact .step hab ih

private theorem SafePath.all_safe {a b : MonoState} (p : SafePath a b)
    (hHalt : ∀ s', ¬ MonoStep monoProg monoRodata b s') (hb : SafeMonoState b) :
    ∀ st, MonoStepStar monoProg monoRodata a st → SafeMonoState st := by
  induction p with
  | refl s =>
    intro st hst
    cases hst with
    | refl => exact hb
    | step h _ => exact (hHalt _ h).elim
  | cons ha hab _ ih =>
    intro st hst
    cases hst with
    | refl => exact ha
    | step h1 h2 =>
      rw [← monoStep_deterministic hab h1] at h2
      exact ih hHalt hb st h2

private theorem u64_and_mask (a : UInt64) : a &&& 0xFFFFFFFFFFFFFFFF = a :=
  UInt64.eq_of_toBitVec_eq BitVec.and_allOnes

private theorem evalRhs_load64 (e : MonoEnv) (mc : MonoMach) (vp vs : MonoVar) (ptr : UInt64)
    (hP : e.vars vp = some (.scalar ptr)) (hS : e.vars vs = some .erased) :
    evalRhs monoProg monoRodata e mc (.app `LeanSVM.rawLoadU64 [.var vp, .var vs]) =
      .val (okVal (.scalar (loadBytes mc.mem ptr .b8))) mc := by
  simp only [evalRhs, evalAtoms, evalAtom, hP, hS, Bind.bind, Option.bind, Pure.pure,
    findDecl, monoProg, List.find?, evalPrim, evalMemPrim, loadOps, List.lookup, rtArgs]
  rfl

private theorem evalRhs_store64 (e : MonoEnv) (mc : MonoMach) (vp vv vs : MonoVar) (ptr val : UInt64)
    (hP : e.vars vp = some (.scalar ptr)) (hV : e.vars vv = some (.scalar val))
    (hS : e.vars vs = some .erased) :
    evalRhs monoProg monoRodata e mc (.app `LeanSVM.rawStoreU64 [.var vp, .var vv, .var vs]) =
      .val (okVal .erased) { mc with mem := storeBytes mc.mem ptr .b8 val } := by
  simp only [evalRhs, evalAtoms, evalAtom, hP, hV, hS, Bind.bind, Option.bind, Pure.pure,
    findDecl, monoProg, List.find?, evalPrim, evalMemPrim, loadOps, storeOps, List.lookup, rtArgs]
  rfl

private theorem evalRhs_bin (e : MonoEnv) (mc : MonoMach) (fn : Lean.Name) (va vb : MonoVar)
    (a b : UInt64) (f : UInt64 → UInt64 → UInt64)
    (hA : e.vars va = some (.scalar a)) (hB : e.vars vb = some (.scalar b))
    (hDecl : findDecl monoProg fn = none) (hLk : scalarBinOps.lookup fn = some f) :
    evalRhs monoProg monoRodata e mc (.app fn [.var va, .var vb]) = .val (.scalar (f a b)) mc := by
  simp only [evalRhs, evalAtoms, evalAtom, hA, hB, Bind.bind, Option.bind, Pure.pure,
    hDecl, evalPrim, hLk]

private theorem evalRhs_decEq (e : MonoEnv) (mc : MonoMach) (va vb : MonoVar) (a b : UInt64)
    (hA : e.vars va = some (.scalar a)) (hB : e.vars vb = some (.scalar b)) :
    evalRhs monoProg monoRodata e mc (.app `UInt64.decEq [.var va, .var vb]) =
      .val (.scalar (boolW (a == b))) mc := by
  simpa only [u64_and_mask] using evalRhs_bin e mc `UInt64.decEq va vb a b
    (fun x y => boolW ((x &&& 0xFFFFFFFFFFFFFFFF) == (y &&& 0xFFFFFFFFFFFFFFFF))) hA hB rfl rfl

private theorem evalRhs_decLe (e : MonoEnv) (mc : MonoMach) (va vb : MonoVar) (a b : UInt64)
    (hA : e.vars va = some (.scalar a)) (hB : e.vars vb = some (.scalar b)) :
    evalRhs monoProg monoRodata e mc (.app `UInt64.decLe [.var va, .var vb]) =
      .val (.scalar (boolW (decide (a ≤ b)))) mc := by
  simpa only [u64_and_mask] using evalRhs_bin e mc `UInt64.decLe va vb a b
    (fun x y => boolW (decide ((x &&& 0xFFFFFFFFFFFFFFFF) ≤ (y &&& 0xFFFFFFFFFFFFFFFF)))) hA hB rfl rfl

private theorem evalRhs_add (e : MonoEnv) (mc : MonoMach) (va vb : MonoVar) (a b : UInt64)
    (hA : e.vars va = some (.scalar a)) (hB : e.vars vb = some (.scalar b)) :
    evalRhs monoProg monoRodata e mc (.app `UInt64.add [.var va, .var vb]) =
      .val (.scalar (a + b)) mc := by
  simpa only [u64_and_mask] using evalRhs_bin e mc `UInt64.add va vb a b
    (fun x y => (x + y) &&& 0xFFFFFFFFFFFFFFFF) hA hB rfl rfl

private theorem evalRhs_sub (e : MonoEnv) (mc : MonoMach) (va vb : MonoVar) (a b : UInt64)
    (hA : e.vars va = some (.scalar a)) (hB : e.vars vb = some (.scalar b)) :
    evalRhs monoProg monoRodata e mc (.app `UInt64.sub [.var va, .var vb]) =
      .val (.scalar (a - b)) mc := by
  simpa only [u64_and_mask] using evalRhs_bin e mc `UInt64.sub va vb a b
    (fun x y => (x - y) &&& 0xFFFFFFFFFFFFFFFF) hA hB rfl rfl

private def accumBody : MonoCode :=
  .letBind 2 (.atom (.lit (.uint64 0))) (.letBind 3 (.app `UInt64.decEq [.var 0, .var 2]) (.cases 3 [(0,
  [], .letBind 4 (.atom (.lit (.uint64 1))) (.letBind 5 (.app `UInt64.sub [.var 0,
  .var 4]) (.letBind 6 (.atom (.lit (.uint64 10))) (.letBind 7 (.app `UInt64.add [.var 1,
  .var 6]) (.letBind 8 (.app `LeanSVM.Svm.RealBytesChainProg.accumLegs [.var 5, .var 7]) (.ret 8)))))), (1, [],
  .ret 1)] none))

private theorem accumLegs_safePath_aux (n : Nat) :
    ∀ (rem acc : UInt64) (dst : MonoVar) (body : MonoCode)
      (e0 : MonoEnv) (k : List MonoFrame) (mc : MonoMach), rem.toNat = n →
    SafePath
      (.running accumBody ((MonoEnv.empty.bind 0 (.scalar rem)).bind 1 (.scalar acc))
        (.call dst body e0 :: k) mc)
      (.running body (e0.bind dst (.scalar (accumLegs rem acc))) k mc) := by
  refine Nat.strongRecOn n ?_
  intro m ih rem acc dst body e0 k mc hN
  let ea := (MonoEnv.empty.bind 0 (.scalar rem)).bind 1 (.scalar acc)
  let e2 := ea.bind 2 (.scalar 0)
  refine .cons (safe_not_load rfl) (.letVal rfl)
    (.cons (safe_not_load rfl) (.letVal (evalRhs_decEq e2 mc 0 2 rem 0 rfl rfl)) ?_)
  by_cases h0 : rem = 0
  · subst h0
    have hRes : accumLegs 0 acc = acc := by
      unfold accumLegs
      simp
    rw [hRes]
    refine .cons (safe_not_load rfl) (.casesTake rfl)
      (.cons (safe_not_load rfl) (.retFrame rfl) (.refl _))
  · have hBeq : (rem == 0) = false := beq_false_of_ne h0
    rw [hBeq]
    let e3 := e2.bind 3 (.scalar (boolW false))
    let e4 := e3.bind 4 (.scalar 1)
    let e5 := e4.bind 5 (.scalar (rem - 1))
    let e6 := e5.bind 6 (.scalar 10)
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
    have hEq : accumLegs rem acc = accumLegs (rem - 1) (acc + 10) := by
      rw [accumLegs, dite_eq_right (fun h => absurd h h0)]
    rw [hEq]
    refine .cons (safe_not_load rfl) (.casesTake rfl)
      (.cons (safe_not_load rfl) (.letVal rfl)
      (.cons (safe_not_load rfl) (.letVal (evalRhs_sub e4 mc 0 4 rem 1 rfl rfl))
      (.cons (safe_not_load rfl) (.letVal rfl)
      (.cons (safe_not_load rfl) (.letVal (evalRhs_add e6 mc 1 6 acc 10 rfl rfl))
      (.cons (safe_not_load rfl) (.letCall hCall)
      (hRec.trans (.cons (safe_not_load rfl) (.retFrame rfl) (.refl _))))))))

private theorem accumLegs_safePath (rem acc : UInt64) (dst : MonoVar) (body : MonoCode)
    (e0 : MonoEnv) (k : List MonoFrame) (mc : MonoMach) :
    SafePath
      (.running accumBody ((MonoEnv.empty.bind 0 (.scalar rem)).bind 1 (.scalar acc))
        (.call dst body e0 :: k) mc)
      (.running body (e0.bind dst (.scalar (accumLegs rem acc))) k mc) :=
  accumLegs_safePath_aux rem.toNat rem acc dst body e0 k mc rfl

private def expectedOutcome (mem : UInt64 → UInt8) (host : CompileProofs.SvmMeta) : Output :=
  let n := loadBytes mem ACC_MEM_LO .b8
  if n = 0 then ⟨1, mem, host⟩
  else
    let op := loadBytes mem (ACC_MEM_LO + 8) .b8
    let arg := loadBytes mem (ACC_MEM_LO + 16) .b8
    if op = 0 then
      let clamped := if arg ≤ 4 then arg else 4
      ⟨0, storeBytes mem (ACC_MEM_LO + 16) .b8 (accumLegs clamped 0), host⟩
    else if op = 1 then
      let clamped := if arg ≤ 100 then arg else 100
      ⟨0, storeBytes mem (ACC_MEM_LO + 16) .b8 clamped, host⟩
    else ⟨2, mem, host⟩

private theorem miniMatcher_safePath (x : Input) (hPtr : x.ptr = ACC_MEM_LO) :
    SafePath (MonoState.init monoProg x) (.halted (expectedOutcome x.initMem x.hostState)) := by
  let mc0 : MonoMach := ⟨x.initMem, x.hostState, x.initStackSp⟩
  have hInit : MonoState.init monoProg x =
      .running (monoProg.decls.head (by decide)).body (MonoEnv.empty.bind 0 (.scalar ACC_MEM_LO)) [] mc0 := by
    unfold MonoState.init monoProg
    rw [hPtr]
    rfl
  rw [hInit]
  let n := loadBytes x.initMem ACC_MEM_LO .b8
  let op := loadBytes x.initMem (ACC_MEM_LO + 8) .b8
  let arg := loadBytes x.initMem (ACC_MEM_LO + 16) .b8
  let e0 := MonoEnv.empty.bind 0 (.scalar ACC_MEM_LO)
  let e1 := e0.bind 1 .erased
  let e2 := e1.bind 2 (okVal (.scalar n))
  let e4 := (e2.bind 3 (.scalar n)).bind 4 .erased
  let e5 := e4.bind 5 (.scalar 0)
  refine .cons (safe_not_load rfl) (.letVal rfl)
    (.cons (safe_load8 rfl ⟨by decide, by decide⟩) (.letVal (evalRhs_load64 e1 mc0 0 1 ACC_MEM_LO rfl rfl))
    (.cons (safe_not_load rfl) (.casesTake rfl)
    (.cons (safe_not_load rfl) (.letVal rfl)
    (.cons (safe_not_load rfl) (.letVal (evalRhs_decEq e5 mc0 3 5 n 0 rfl rfl)) ?_))))
  by_cases hn : n = 0
  · simp only [expectedOutcome, n, hn, ↓reduceIte, beq_self_eq_true]
    refine .cons (safe_not_load rfl) (.casesTake rfl)
      (.cons (safe_not_load rfl) (.letVal rfl)
      (.cons (safe_not_load rfl) (.letVal rfl)
      (.cons (safe_not_load rfl) (.retTop rfl) (.refl _))))
  · have hBeqN : (n == 0) = false := beq_false_of_ne hn
    rw [hBeqN]
    let e6 := e5.bind 6 (.scalar (boolW false))
    let e7 := e6.bind 7 (.scalar 8)
    let e8 := e7.bind 8 (.scalar (ACC_MEM_LO + 8))
    let e9 := e8.bind 9 (okVal (.scalar op))
    let e11 := (e9.bind 10 (.scalar op)).bind 11 .erased
    let e12 := e11.bind 12 (.scalar 16)
    let e13 := e12.bind 13 (.scalar (ACC_MEM_LO + 16))
    let e14 := e13.bind 14 (okVal (.scalar arg))
    let e16 := (e14.bind 15 (.scalar arg)).bind 16 .erased
    let jp17 := MonoCode.letBind 19 (.app `LeanSVM.Svm.RealBytesChainProg.accumLegs [.var 18, .var 5])
      (.letBind 20 (.app `LeanSVM.rawStoreU64 [.var 13, .var 19, .var 16]) (.cases 20 [(0, [21, 22],
      .letBind 23 (.ctor 0 []) (.letBind 24 (.ctor 0 [.var 23, .var 22]) (.ret 24))), (1, [21, 22],
      .unreach)] none))
    let jp19 := MonoCode.letBind 21 (.app `LeanSVM.rawStoreU64 [.var 13, .var 20, .var 16])
      (.cases 21 [(0, [22, 23], .letBind 24 (.ctor 0 []) (.letBind 25 (.ctor 0 [.var 24, .var 23])
      (.ret 25))), (1, [22, 23], .unreach)] none)
    let eJp := (e16.bindJp 17 [18] jp17).bindJp 19 [20] jp19
    refine .cons (safe_not_load rfl) (.casesTake rfl)
      (.cons (safe_not_load rfl) (.letVal rfl)
      (.cons (safe_not_load rfl) (.letVal (evalRhs_add e7 mc0 0 7 ACC_MEM_LO 8 rfl rfl))
      (.cons (safe_load8 rfl ⟨by decide, by decide⟩) (.letVal (evalRhs_load64 e8 mc0 8 4 (ACC_MEM_LO + 8) rfl rfl))
      (.cons (safe_not_load rfl) (.casesTake rfl)
      (.cons (safe_not_load rfl) (.letVal rfl)
      (.cons (safe_not_load rfl) (.letVal (evalRhs_add e12 mc0 0 12 ACC_MEM_LO 16 rfl rfl))
      (.cons (safe_load8 rfl ⟨by decide, by decide⟩) (.letVal (evalRhs_load64 e13 mc0 13 11 (ACC_MEM_LO + 16) rfl rfl))
      (.cons (safe_not_load rfl) (.casesTake rfl)
      (.cons (safe_not_load rfl) .jpDef
      (.cons (safe_not_load rfl) .jpDef
      (.cons (safe_not_load rfl) (.letVal (evalRhs_decEq eJp mc0 10 5 op 0 rfl rfl)) ?_)))))))))))
    have finishJp17 : ∀ (c : UInt64),
        SafePath (.running jp17 (e16.bind 18 (.scalar c)) [] mc0)
          (.halted ⟨0, storeBytes x.initMem (ACC_MEM_LO + 16) .b8 (accumLegs c 0), x.hostState⟩) := by
      intro c
      let ej := e16.bind 18 (.scalar c)
      have hCall : evalRhs monoProg monoRodata ej mc0
          (.app `LeanSVM.Svm.RealBytesChainProg.accumLegs [.var 18, .var 5]) =
          .call accumBody ((MonoEnv.empty.bind 0 (.scalar c)).bind 1 (.scalar 0)) := by
        simp only [evalRhs, evalAtoms, evalAtom, Bind.bind, Option.bind, Pure.pure,
          findDecl, monoProg, List.find?, accumBody]
        rfl
      let ej1 := ej.bind 19 (.scalar (accumLegs c 0))
      have hSt := evalRhs_store64 ej1 mc0 13 19 16 (ACC_MEM_LO + 16) (accumLegs c 0) rfl rfl rfl
      refine .cons (safe_not_load rfl) (.letCall hCall)
        ((accumLegs_safePath c 0 19 _ ej [] mc0).trans
        (.cons (safe_not_load rfl) (.letVal hSt)
        (.cons (safe_not_load rfl) (.casesTake rfl)
        (.cons (safe_not_load rfl) (.letVal rfl)
        (.cons (safe_not_load rfl) (.letVal rfl)
        (.cons (safe_not_load rfl) (.retTop rfl) (.refl _)))))))
    have finishJp19 : ∀ (c : UInt64),
        SafePath (.running jp19 ((e16.bindJp 17 [18] jp17).bind 20 (.scalar c)) [] mc0)
          (.halted ⟨0, storeBytes x.initMem (ACC_MEM_LO + 16) .b8 c, x.hostState⟩) := by
      intro c
      let ej := (e16.bindJp 17 [18] jp17).bind 20 (.scalar c)
      have hSt := evalRhs_store64 ej mc0 13 20 16 (ACC_MEM_LO + 16) c rfl rfl rfl
      refine .cons (safe_not_load rfl) (.letVal hSt)
        (.cons (safe_not_load rfl) (.casesTake rfl)
        (.cons (safe_not_load rfl) (.letVal rfl)
        (.cons (safe_not_load rfl) (.letVal rfl)
        (.cons (safe_not_load rfl) (.retTop rfl) (.refl _)))))
    by_cases hop0 : op = 0
    · simp only [expectedOutcome, n, op, hn, hop0, ↓reduceIte, beq_self_eq_true]
      let e22 := (eJp.bind 21 (.scalar (boolW true))).bind 22 (.scalar 4)
      refine .cons (safe_not_load rfl) (.casesTake rfl)
        (.cons (safe_not_load rfl) (.letVal rfl)
        (.cons (safe_not_load rfl) (.letVal (evalRhs_decLe e22 mc0 15 22 arg 4 rfl rfl)) ?_))
      by_cases hle : arg ≤ 4
      · have hle' : loadBytes x.initMem (ACC_MEM_LO + 16) .b8 ≤ 4 := hle
        simp only [hle, hle', decide_true, ↓reduceIte]
        exact .cons (safe_not_load rfl) (.casesTake rfl)
          (.cons (safe_not_load rfl) (.jmp (e' := e16.bind 18 (.scalar arg)) (b := jp17) rfl)
            (finishJp17 arg))
      · have hle' : ¬ loadBytes x.initMem (ACC_MEM_LO + 16) .b8 ≤ 4 := hle
        simp only [hle, hle', decide_false, ↓reduceIte]
        exact .cons (safe_not_load rfl) (.casesTake rfl)
          (.cons (safe_not_load rfl) (.jmp (e' := e16.bind 18 (.scalar 4)) (b := jp17) rfl)
            (finishJp17 4))
    · have hBeq0 : (op == 0) = false := beq_false_of_ne hop0
      rw [hBeq0]
      let e22 := (eJp.bind 21 (.scalar (boolW false))).bind 22 (.scalar 1)
      refine .cons (safe_not_load rfl) (.casesTake rfl)
        (.cons (safe_not_load rfl) (.letVal rfl)
        (.cons (safe_not_load rfl) (.letVal (evalRhs_decEq e22 mc0 10 22 op 1 rfl rfl)) ?_))
      by_cases hop1 : op = 1
      · simp only [expectedOutcome, n, op, hn, hop1, ↓reduceIte, beq_self_eq_true,
          show (1 : UInt64) ≠ 0 from by decide]
        let e24 := (e22.bind 23 (.scalar (boolW true))).bind 24 (.scalar 100)
        refine .cons (safe_not_load rfl) (.casesTake rfl)
          (.cons (safe_not_load rfl) (.letVal rfl)
          (.cons (safe_not_load rfl) (.letVal (evalRhs_decLe e24 mc0 15 24 arg 100 rfl rfl)) ?_))
        by_cases hle : arg ≤ 100
        · have hle' : loadBytes x.initMem (ACC_MEM_LO + 16) .b8 ≤ 100 := hle
          simp only [hle, hle', decide_true, ↓reduceIte]
          exact .cons (safe_not_load rfl) (.casesTake rfl)
            (.cons (safe_not_load rfl)
              (.jmp (e' := (e16.bindJp 17 [18] jp17).bind 20 (.scalar arg)) (b := jp19) rfl)
              (finishJp19 arg))
        · have hle' : ¬ loadBytes x.initMem (ACC_MEM_LO + 16) .b8 ≤ 100 := hle
          simp only [hle, hle', decide_false, ↓reduceIte]
          exact .cons (safe_not_load rfl) (.casesTake rfl)
            (.cons (safe_not_load rfl)
              (.jmp (e' := (e16.bindJp 17 [18] jp17).bind 20 (.scalar 100)) (b := jp19) rfl)
              (finishJp19 100))
      · have hBeq1 : (op == 1) = false := beq_false_of_ne hop1
        simp only [expectedOutcome, n, op, hn, hop0, hop1, hBeq1, ↓reduceIte]
        refine .cons (safe_not_load rfl) (.casesTake rfl)
          (.cons (safe_not_load rfl) (.letVal rfl)
          (.cons (safe_not_load rfl) (.letVal rfl)
          (.cons (safe_not_load rfl) (.retTop rfl) (.refl _))))

private theorem no_sha_node : ∀ n ∈ fullCert.lowerReplay.ctx.cert.nodes.toList,
    ∀ dst args body, n.srcCode ≠ .letBind dst (.externCall "sol_sha256" args) body := by
  have hAll : (fullCert.lowerReplay.ctx.cert.nodes.toList.all fun n =>
      match n.srcCode with | .letBind _ (.externCall _ _) _ => false | _ => true) = true := by
    decide +kernel
  intro n hn dst args body hEq
  have h := List.all_eq_true.mp hAll n hn
  rw [hEq] at h
  exact Bool.false_ne_true h

private theorem writeU64_eq_with_mem (s : SvmState) (a v : UInt64) :
    s.writeU64 a v = { s with mem := storeBytes s.mem a .b8 v } := by
  have hW := CompileProofs.svmState_writeU64_eq_storeBytes s a v
  cases s
  simp only [SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8] at hW ⊢
  rw [← hW]

private theorem miniMatcher_run_eq (s : SvmState) :
    let out := expectedOutcome s.mem s.toMeta
    SolanaM.runEntry (miniMatcherEntry ACC_MEM_LO) s =
      (out.retCode, { s with mem := out.finalMem }) := by
  have hR0 : s.readU64 ACC_MEM_LO = loadBytes s.mem ACC_MEM_LO .b8 :=
    CompileProofs.svmState_readU64_eq_loadBytes s ACC_MEM_LO
  have hR8 : s.readU64 (ACC_MEM_LO + 8) = loadBytes s.mem (ACC_MEM_LO + 8) .b8 :=
    CompileProofs.svmState_readU64_eq_loadBytes s (ACC_MEM_LO + 8)
  have hR16 : s.readU64 (ACC_MEM_LO + 16) = loadBytes s.mem (ACC_MEM_LO + 16) .b8 :=
    CompileProofs.svmState_readU64_eq_loadBytes s (ACC_MEM_LO + 16)
  dsimp only [SolanaM.runEntry, miniMatcherEntry, rawLoadU64, Bind.bind, SolanaM.bind, expectedOutcome]
  rw [hR0]
  by_cases hn : loadBytes s.mem ACC_MEM_LO .b8 = 0
  · simp only [hn, beq_self_eq_true, ↓reduceIte, SolanaM.fail]
    rfl
  · simp only [hn, beq_false_of_ne hn, Bool.false_eq_true, ↓reduceIte, rawLoadU64, SolanaM.bind]
    rw [hR8, hR16]
    by_cases hop0 : loadBytes s.mem (ACC_MEM_LO + 8) .b8 = 0
    · simp only [hop0, beq_self_eq_true, ↓reduceIte, rawStoreU64, SolanaM.bind, SolanaM.pure,
        Pure.pure, writeU64_eq_with_mem]
    · simp only [hop0, beq_false_of_ne hop0, Bool.false_eq_true, ↓reduceIte]
      by_cases hop1 : loadBytes s.mem (ACC_MEM_LO + 8) .b8 = 1
      · simp only [hop1, beq_self_eq_true, ↓reduceIte, rawStoreU64, SolanaM.bind, SolanaM.pure,
          Pure.pure, writeU64_eq_with_mem]
      · simp only [hop1, beq_false_of_ne hop1, Bool.false_eq_true, ↓reduceIte, SolanaM.fail]
        rfl

private theorem expectedOutcome_finalHost (mem : UInt64 → UInt8) (host : CompileProofs.SvmMeta) :
    (expectedOutcome mem host).finalHost = host := by
  unfold expectedOutcome
  by_cases hn : loadBytes mem ACC_MEM_LO .b8 = 0
  · simp [hn]
  · by_cases hop0 : loadBytes mem (ACC_MEM_LO + 8) .b8 = 0
    · simp [hn, hop0]
    · by_cases hop1 : loadBytes mem (ACC_MEM_LO + 8) .b8 = 1
      · simp [hn, hop1]
      · simp [hn, hop0, hop1]

/-- Fully closed `NamedFrontendTcb` for `miniMatcherEntry` (0 undischarged obligations). -/
theorem miniMatcher_frontendTcb : NamedFrontendTcb fullCert miniMatcherEntry :=
  have hFast : (checkNoAllocOrClockWith fullCert.lowerReplay.regFacts.cert fullCert.lowerReplay.ctx &&
      fullCert.cursorBundle.loads.allowedStackLoadNodes.isEmpty &&
      fullCert.cursorBundle.loads.allowedStackShaNodes.isEmpty) = true := by decide +kernel
  have hNoAlloc : monoProgHasNoStackAlloc fullCert.lowerReplay.monoProg = true := by decide
  { sourceCorrespondence := fun x s hi hRic rc post hRun => by
      have hEq := miniMatcher_run_eq s
      rw [hRic.ptrEq] at hRun
      rw [hEq] at hRun
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hRun
      have hPath := miniMatcher_safePath x hRic.ptrEq
      refine ⟨expectedOutcome x.initMem x.hostState, hPath.toStar, ?_⟩
      have hOutEq : expectedOutcome x.initMem x.hostState = expectedOutcome s.mem s.toMeta := by
        rw [hi.1, hi.2.2]
      rw [hOutEq]
      exact OutputRep.of_exact rfl (expectedOutcome_finalHost s.mem s.toMeta) rfl
    monoTrackable := fun h => Bool.noConfusion (h.symm.trans hFast)
    srcBumpReady := fun h => Bool.noConfusion (h.symm.trans hNoAlloc)
    boundaryAddrs := fun x _ hRic _ st hst => by
      have hSafe := (miniMatcher_safePath x hRic.ptrEq).all_safe
        (fun _ h => nomatch h) (fun _ _ _ _ _ _ _ _ _ h => nomatch h) st hst
      refine ⟨fun _ _ dst fn args body env k mc w addr hm hC hLk hArg =>
          Or.inl (hSafe dst fn args body env k mc w addr (hC ▸ hm) hLk hArg),
        fun n hn dst args body _ _ _ _ _ _ _ hC _ => (no_sha_node n hn dst args body hC).elim⟩
    extraSyscalls := fun h => absurd rfl h
    errNonZero := fun _ s errCode post _ hErr => by
      dsimp only [miniMatcherEntry, rawLoadU64, Bind.bind, SolanaM.bind] at hErr
      cases hn : (s.readU64 ACC_MEM_LO == 0)
      · simp only [hn, Bool.false_eq_true, ↓reduceIte, rawLoadU64, SolanaM.bind] at hErr
        cases hop0 : (s.readU64 (ACC_MEM_LO + 8) == 0)
        · simp only [hop0, Bool.false_eq_true, ↓reduceIte] at hErr
          cases hop1 : (s.readU64 (ACC_MEM_LO + 8) == 1)
          · simp only [hop1, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at hErr
            cases hErr
            decide
          · simp only [hop1, ↓reduceIte, rawStoreU64, SolanaM.bind] at hErr
            cases hErr
        · simp only [hop0, ↓reduceIte, rawStoreU64, SolanaM.bind] at hErr
          cases hErr
      · simp only [hn, ↓reduceIte, SolanaM.fail] at hErr
        cases hErr
        decide }

/-- **ZERO-PREMISE END-TO-END `ChainRefines` THEOREM (`lean-svm#127`):**
    Closes the entire compiler-to-ELF-bytes chain for the real 584-byte compiled `miniMatcherEntry`
    ELF (`SHA-256 = 444f54b4b788f31e884c67de217664ea72318e82503a60836e115d3e84cd57ce`) with
    ZERO undischarged cert/facts/hostSafe/frontend hypotheses and ZERO `computeRegFacts` in kernel. -/
theorem realBytesChain_chainRefines :
    LeanSVM.Svm.ChainRefines fullCert.elfBytes fullCert.elfReplay.textChunk.bytes
      fullCert.optReplay.optProg.rodata 0 (fun cpi => cpi = defaultCpiHandler) miniMatcherEntry :=
  chainRefines_of_tcb miniMatcher_frontendTcb

/-- Concrete 0-account Agave serialized transaction executing directly on the literal 584-byte ELF
    `.text` bytes via `realBytesChain_chainRefines`: rejects with `retCode = 1`. -/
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
  have hS : s = serializeTxWithCpiSp emptyChain [] [] ByteArray.empty progId
      defaultCpiHandler sbpfInitStackSp := by
    have hMem : overlayRodata 0 ByteArray.empty
        (serializeTxWithCpiSp emptyChain [] [] ByteArray.empty progId
          defaultCpiHandler sbpfInitStackSp).mem =
        (serializeTxWithCpiSp emptyChain [] [] ByteArray.empty progId
          defaultCpiHandler sbpfInitStackSp).mem :=
      funext fun a => by simp [overlayRodata]
    dsimp only [s, serializeTxWithRodata]
    rw [hMem]
  have hNum : s.readU64 ACC_MEM_LO = 0 := by
    rw [hS, hBase.numAccsEq]
    rfl
  have hDisp : miniMatcherEntry ACC_MEM_LO s = .err 1 s := by
    dsimp only [miniMatcherEntry, rawLoadU64, SolanaM.fail, Bind.bind, SolanaM.bind]
    rw [hNum]
    rfl
  exact realBytesChain_chainRefines.errRefines s x 1 s
    ⟨emptyChain, progId, [], [], ByteArray.empty, defaultCpiHandler, rfl, hOut.1, rfl, rfl, hOut.2, rfl⟩
    hDisp

end LeanSVM.Svm.RealBytesChainTest

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Svm.RealBytesChainTest."
