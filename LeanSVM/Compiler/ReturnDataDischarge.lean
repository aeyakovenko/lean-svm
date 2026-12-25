/-
  LeanSVM.Compiler.ReturnDataDischarge (`lean-svm#173`): closes every field of `NamedFrontendTcb`
  for allocation-free programs whose only syscalls are `sol_set_return_data` and `sol_sha256`.
  `certify` refuses other syscalls here (`checkExternSupported`). `ClockDischarge` covers
  `sol_get_clock_sysvar`.
-/
import LeanSVM.Compiler.FrontendDischarge
import LeanSVM.Compiler.ReturnDataWitness
import LeanSVM.Compiler.Sha256Witness

set_option autoImplicit false

namespace LeanSVM.Compiler.ReturnDataDischarge

open LeanSVM SBPF Verify Compiler Proofs CompileProofs LowerObservation LowerSource LowerSemantics
open EntrypointSemantics LowerCertificate LowerReachEndToEnd ExecutionContract ProgramRefinement
open StrictElfDischargeCursor SourceSimKit SourceSimExec FrontendDischarge LowerReachSafety
open RuntimeFrameSafety LowerHelperABI LowerCursorDisplaced SpillReachability

/-- Every syscall node of the lowered program is `sol_set_return_data`, `sol_sha256` or `sol_log_64_`. -/
def checkExternSupported (ctx : LowerCtx) : Bool :=
  ctx.cert.nodes.toList.all fun n =>
    match n.srcCode with
    | .letBind _ (.externCall sym _) _ => sym == "sol_set_return_data" || sym == "sol_sha256" || sym == "sol_log_64_"
    | _ => true

private theorem slicesInBoundary {ctx : LowerCtx} {x : Input} {ms : MonoState} {allow : Bool}
    {s : SvmState} (p : Ptr) (n : Nat) (h : SlicesAccount s p n) :
    SlicesInBoundaryMem ctx x ms allow s p n := by
  induction n generalizing p with
  | zero => trivial
  | succ n ih => exact ⟨.inl h.1, .inl h.2.1, .inl h.2.2.1, ih _ h.2.2.2⟩

/-- Framing of `set_return_data`: it reads only account memory, which `region` does not touch. -/
theorem extraSyscallSafe_returnData {bcert : BoundaryLoadCert} {region : Ptr → Prop}
    {ms : MonoState} (hSyms : bcert.extraSyscallSyms.all (· == "sol_set_return_data") = true)
    (hReg : ∀ a, region a → a.toNat < ACC_MEM_LO.toNat) (hSafe : SafeMonoState ms) :
    ExtraSyscallSafe bcert region ms := by
  refine ⟨?_, fun dst sym args body env k mc xs callArgs mem2 _ hMem _ _ _ hNone => ?_⟩
  case refine_2 =>
    have hSym : sym = "sol_set_return_data" := beq_iff_eq.mp (List.all_eq_true.mp hSyms sym hMem)
    subst hSym
    obtain ⟨a1, a2, a3, a4, a5⟩ := callArgs
    simp only [solanaSyscallSem] at hNone ⊢
    -- only the arguments decide whether this call is refused
    by_cases hBad : (a2 > MAX_RETURN_DATA || (a2 != 0 && a1 == 0)) = true
    · unfold sysSetReturnData
      rw [ite_eq_left hBad]
    · unfold sysSetReturnData at hNone
      rw [ite_eq_right hBad] at hNone
      cases hNone
  intro dst sym args body env k mc xs callArgs rv mem host mem2 hms hMem hEval hSys hAgree hCall
  have hSym : sym = "sol_set_return_data" := beq_iff_eq.mp (List.all_eq_true.mp hSyms sym hMem)
  subst hSym
  obtain ⟨a1, a2, a3, a4, a5⟩ := callArgs
  simp only [solanaSyscallSem] at hCall ⊢
  cases hR : sysSetReturnData a1 a2 (SvmState.ofMemMeta mc.mem mc.host) with
  | err e s' =>
    rw [hR] at hCall
    cases hCall
  | ok u s' =>
    have hValid : ¬ (a2 > MAX_RETURN_DATA || (a2 != 0 && a1 == 0)) = true := by
      intro hBad
      unfold sysSetReturnData at hR
      rw [ite_eq_left hBad] at hR
      cases hR
    have hLen : a2 ≤ MAX_RETURN_DATA := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hValid
      exact UInt64.not_lt.mp hValid.1
    have hRead : (SvmState.ofMemMeta mem2 mc.host).readBytes a1 a2.toNat =
        (SvmState.ofMemMeta mc.mem mc.host).readBytes a1 a2.toNat := by
      by_cases h0 : a2 = 0
      · subst h0
        rfl
      have hAcc := hSafe.2.1 dst args body env k mc xs (a1, a2, a3, a4, a5) hms hEval hSys hLen h0
      have hByte : ∀ (n : Nat) (p : Ptr), ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + n ≤ 2 ^ 64 →
          (SvmState.ofMemMeta mem2 mc.host).readBytes p n =
            (SvmState.ofMemMeta mc.mem mc.host).readBytes p n := by
        intro n
        induction n with
        | zero => intro _ _ _
                  rfl
        | succ n ih =>
          intro p hLo hHi
          have hHere : mem2 p = mc.mem p :=
            (hAgree p (fun hr => Nat.not_lt.mpr hLo (hReg p hr))).symm
          have hTail : (SvmState.ofMemMeta mem2 mc.host).readBytes (p + 1) n =
              (SvmState.ofMemMeta mc.mem mc.host).readBytes (p + 1) n := by
            cases n with
            | zero => rfl
            | succ n' =>
              have h1 : (p + 1).toNat = p.toNat + 1 := by
                rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              exact ih (p + 1) (by omega) (by omega)
          change mem2 p :: _ = mc.mem p :: _
          rw [hHere, hTail]
      exact hByte _ _ hAcc.1 hAcc.2
    have hOk : ∀ m : UInt64 → UInt8, sysSetReturnData a1 a2 (SvmState.ofMemMeta m mc.host) =
        .ok () { SvmState.ofMemMeta m mc.host with
          returnData := (SvmState.ofMemMeta m mc.host).readBytes a1 a2.toNat
          returnDataProgramId := (SvmState.ofMemMeta m mc.host).callerProgramId } := by
      intro m
      unfold sysSetReturnData
      rw [ite_eq_right hValid]
    rw [hOk mc.mem] at hCall
    simp only [Option.some.injEq, Prod.mk.injEq] at hCall
    obtain ⟨rfl, rfl, rfl⟩ := hCall
    refine ⟨mem2, ?_, hAgree⟩
    rw [hOk mem2, hRead]
    rfl

private theorem frameSpillPrivate_below_acc {p : Program} {fcert : FrameLayoutCert} {ec : FuncCert}
    {hs : List FuncCert} (hLay : checkFrameLayout fcert p = true)
    (hCert : checkCertFrames fcert ec hs = true) :
    ∀ a, frameSpillPrivate p fcert ec hs sbpfInitStackSp a → a.toNat < ACC_MEM_LO.toNat := by
  intro a ha
  have hL := hLay
  simp only [checkFrameLayout, Bool.and_eq_true, decide_eq_true_eq] at hL
  have hB := sbpfInitStackSp_frame_bounds hL.1.1.2 hL.1.1.1
  exact Nat.lt_trans (frameSpillPrivate_subset_backendPrivate hL.1.1.2 hCert hB.1 hB.2 ha).2
    (by decide)

/-- `HostSyscallExtraWitness` at the stack pointer every certificate runs with. -/
theorem syscallWitness_of_check {p : Program} {fcert : FrameLayoutCert} {ec : FuncCert}
    {hs : List FuncCert} {x : Input} (hC : ReturnDataWitness.checkReturnDataArgs p = true)
    (hLay : checkFrameLayout fcert p = true) (hCert : checkCertFrames fcert ec hs = true)
    (hPtr : x.ptr = ACC_MEM_LO) :
    HostSafeCert.HostSyscallExtraWitness p ec hs
      (frameSpillPrivate p fcert ec hs sbpfInitStackSp) x :=
  ReturnDataWitness.hostSyscallExtraWitness_of_check hC hPtr (frameSpillPrivate_below_acc hLay hCert)

/-- The `sol_sha256` counterpart of `syscallWitness_of_check`. -/
theorem syscallWitness_of_sha256Check {p : Program} {fcert : FrameLayoutCert} {ec : FuncCert}
    {hs : List FuncCert} {x : Input} (hC : Sha256Witness.checkSha256Args p = true)
    (hLay : checkFrameLayout fcert p = true) (hCert : checkCertFrames fcert ec hs = true)
    (hPtr : x.ptr = ACC_MEM_LO) :
    HostSafeCert.HostSyscallExtraWitness p ec hs
      (frameSpillPrivate p fcert ec hs sbpfInitStackSp) x :=
  Sha256Witness.hostSyscallExtraWitness_of_check hC hPtr (frameSpillPrivate_below_acc hLay hCert)

theorem namedFrontendTcb_of_safeEntry_syscalls {c : FullCursorReplayCertificate}
    {f : Entrypoint} {param : MonoVar} {body : MonoCode}
    (hSafe : SafeEntry c.lowerReplay.monoProg c.lowerReplay.rodata param body (fun _ => True) f)
    (hEntry : findDecl c.lowerReplay.monoProg c.lowerReplay.monoProg.entry =
      some ⟨c.lowerReplay.monoProg.entry, [param], body⟩)
    (hFast : (checkNoAllocOrClockWith c.lowerReplay.regFacts.cert c.lowerReplay.ctx &&
      c.cursorBundle.loads.allowedStackLoadNodes.isEmpty &&
      c.cursorBundle.loads.allowedStackShaNodes.isEmpty) = true)
    (hNoAlloc : monoProgHasNoStackAlloc c.lowerReplay.monoProg = true)
    (hSyms : c.cursorBundle.loads.extraSyscallSyms.all (· == "sol_set_return_data") = true)
    (hErr : NeverErr0 (f ACC_MEM_LO)) :
    NamedFrontendTcb c f := by
  have hAll : ∀ (x : Input) (s : SvmState), RuntimeInputContract x s →
      ∀ st, MonoStepStar c.lowerReplay.monoProg c.lowerReplay.rodata
        (MonoState.init c.lowerReplay.monoProg x) st → SafeMonoState st := by
    intro x s hR st hst
    have hInit : MonoState.init c.lowerReplay.monoProg x = .running body
        (MonoEnv.empty.bind param (.scalar ACC_MEM_LO)) [] (machOf s) := by
      have hM : (⟨x.initMem, x.hostState, x.initStackSp⟩ : MonoMach) = machOf s := by
        simp only [machOf, MonoMach.mk.injEq]
        exact ⟨hR.inputRep.1, hR.inputRep.2.2, hR.inputRep.2.1⟩
      rw [← hM, ← hR.ptrEq]
      unfold MonoState.init
      rw [hEntry]
      rfl
    rw [hInit] at hst
    exact (hSafe s trivial).all_safe (fun _ h => nomatch h) (safe_halted _) st hst
  have hCorr : SourceCorrespondenceOn
      (fun x s => RuntimeInputContract x s ∧ x.initStackSp = sbpfInitStackSp)
      f c.lowerReplay.monoProg c.lowerReplay.rodata :=
    hSafe.sourceCorrespondence hEntry (fun _ _ hP => hP.1.ptrEq) (fun _ _ _ _ => trivial)
  refine
    { sourceCorrespondence := hCorr.orRefuses
      boundaryAddrs := fun _ x s hR _ st hst => ?_
      monoTrackable := fun h => absurd (hFast.symm.trans h) (by decide)
      srcBumpReady := fun h => absurd (hNoAlloc.symm.trans h) (by decide)
      extraSyscalls := fun _ _ x s hR hSp st hst => ?_
      errNonZero := fun _ s errCode post _ _ h => hErr s errCode post h }
  · have h := hAll x s hR st hst
    exact ⟨fun _ _ dst fn args body env k mc w addr hm hC hLk hArg =>
        Or.inl ((h.1 dst fn args body env k mc w addr (hC ▸ hm) hLk hArg).resolve_right id),
      fun _ _ dst args body env k mc p cnt out hm hC hArgs =>
        slicesInBoundary _ _ ((slicesAccount_mem (SvmState.ofMemMeta mc.mem mc.host) _ _).mp
        (h.2.2 dst args body env k mc p cnt out (hC ▸ hm) hArgs))⟩
  · have hB := c.hCursorBundle
    simp only [checkCursorReplayBundleWith, Bool.and_eq_true] at hB
    obtain ⟨⟨⟨⟨⟨⟨⟨hLay, hDepths⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hB
    have hL := c.hFrameLayout
    simp only [checkFrameLayout, Bool.and_eq_true, decide_eq_true_eq] at hL
    have hBounds := sbpfInitStackSp_frame_bounds hL.1.1.2 hL.1.1.1
    have hNoAC : checkNoAllocOrClockWith c.lowerReplay.regFacts.cert c.lowerReplay.ctx = true := by
      simp only [Bool.and_eq_true] at hFast
      exact hFast.1.1
    have hEmpty : ∀ n ∈ c.lowerReplay.ctx.cert.nodes.toList,
        displacedClockOff? c.lowerReplay.ctx n = none := by
      intro n hn
      simp only [checkNoAllocOrClockWith, List.all_eq_true, Bool.and_eq_true,
        Option.isNone_iff_eq_none] at hNoAC
      exact (hNoAC n hn).2
    have hNoClock : ∀ n ∈ c.lowerReplay.ctx.cert.nodes.toList, ∀ off,
        displacedClockOff? c.lowerReplay.ctx n ≠ some off :=
      fun n hn _ => by simp only [hEmpty n hn, ne_eq, reduceCtorEq, not_false_eq_true]
    have hObs := lowerPrivate_sub_observation (x := x) hLay hDepths (hSp ▸ hBounds.1)
      (hSp ▸ hBounds.2)
      (fun _ ⟨n, hn, _, _, _, off, _⟩ => (hNoClock n hn _ off).elim)
      (fun _ ⟨_, _, _, _, n, _, _, hn, _, off, _⟩ => (hNoClock n hn _ off).elim)
    exact extraSyscallSafe_returnData hSyms hObs.2.2.1 (hAll x s hR st hst)

end LeanSVM.Compiler.ReturnDataDischarge

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.ReturnDataDischarge."
