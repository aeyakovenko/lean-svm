/- LeanSVM.Compiler.LowerReachEndToEndTest — non-vacuous end-to-end witnesses and negative checks
   for `LowerReachEndToEnd`. -/
import LeanSVM.Compiler.LowerReachEndToEnd
set_option autoImplicit false
namespace LeanSVM.Compiler.LowerReachEndToEnd
open LeanSVM Verify Compiler CompileProofs Proofs LowerObservation LowerProofs LowerSource LowerSemantics
open LowerCertificate LowerHelperABI LowerScratchObs LowerStackAlloc LowerABIEndToEnd LowerCursorDisplaced
open ProgramRefinement ProgramMachine CertifiedAdmissibility RuntimeFrameSafety LowerReachSafety
open LowerReachAlloc LowerReachClock LowerProgramReplay CertifiedProgramAuto CheckedProgramAuto
attribute [local instance] LowerValue.instDecidableEqMonoCode


/-! ### 3. Concrete Non-Vacuous End-to-End Witness & Negative Rejection Checks -/
def e2eClockCode : MonoCode :=
  .letBind 20 (.app `LeanSVM.rawStackAlloc [.lit (.uint64 40), .erased])
    (.letBind 21 (.proj 0 20) (.letBind 22 (.externCall "sol_get_clock_sysvar" [.var 21])
      (.letBind 23 (.app `LeanSVM.rawLoadU64 [.var 21, .erased]) (.letBind 24 (.proj 0 23) (.ret 24)))))
def e2eAllocCode : MonoCode := .letBind 4 (.app `LeanSVM.rawStackAlloc [.lit (.uint64 16), .erased]) (.ret 3)
def e2eCallCode : MonoCode := .letBind 3 (.app `e2eHelper [.var 0]) e2eAllocCode
def e2eLoadCode : MonoCode := .letBind 2 (.app `LeanSVM.rawLoadU64 [.var 0, .erased]) e2eCallCode
def e2eBranchCode : MonoCode := .cases 1 [(0, [], e2eLoadCode), (1, [], e2eClockCode)] none
def e2eEntryBody : MonoCode := .letBind 1 (.atom (.lit (.uint64 0))) e2eBranchCode
def e2eHelperBody : MonoCode := .letBind 10 (.atom (.lit (.uint64 7))) (.ret 10)
def e2eSource : MonoProgram :=
  ⟨`e2eEntry, [⟨`e2eEntry, [0], e2eEntryBody⟩, ⟨`e2eHelper, [0], e2eHelperBody⟩]⟩
def e2eHelperIR : Func :=
  { name := "e2eHelper", labelPrefix := "e2eHelper", isEntry := false, params := #[0], stackAllocBytes := 16,
    nextVReg := 2, blocks := #[⟨0, #[], #[.storeStackImm .b8 (-8) 0, .constImm 1 7], .ret 1⟩] }
def e2eEntryIR : Func :=
  { name := "e2eEntry", labelPrefix := "", isEntry := true, params := #[0], stackAllocBytes := 112, nextVReg := 9,
    blocks := #[⟨0, #[], #[.constImm 1 0], .brCmpImm .eq 1 0 1 #[] 2 #[]⟩,
      ⟨1, #[], #[.load .b8 2 0 0, .stackAddr 3 (-16), .storeStack .b8 (-16) 0,
        .call (some 4) "e2eHelper" #[3], .stackAddr 5 (-16)], .ret 4⟩,
      ⟨2, #[], #[.stackAddr 6 (-56), .syscall (some 7) "sol_get_clock_sysvar" #[6], .load .b8 8 6 0], .ret 8⟩] }
def e2eProg : Program := { entry := e2eEntryIR, helpers := #[e2eHelperIR], rodata := ByteArray.empty }
def e2eNodes : Array LowerNode := #[
  ⟨0, e2eEntryBody, ⟨none, 0, 0⟩, [], [], some 0, .val, [1], .direct none⟩,
  ⟨1, e2eBranchCode, ⟨none, 0, 1⟩, [], [], some 0, .control, [2, 8], .direct none⟩,
  ⟨2, e2eLoadCode, ⟨none, 1, 0⟩, [], [], some 0, .mem, [3], .direct none⟩,
  ⟨3, e2eCallCode, ⟨none, 1, 1⟩, [], [], some 0, .argPack, [4, 6], .direct none⟩,
  ⟨4, e2eHelperBody, ⟨some "e2eHelper", 0, 0⟩, [], [], some 1, .val, [5], .direct none⟩,
  ⟨5, .ret 10, ⟨some "e2eHelper", 0, 1⟩, [], [], some 1, .helperRet, [], .direct none⟩,
  ⟨6, e2eAllocCode, ⟨none, 1, 4⟩, [], [], some 0, .mem, [7], .direct none⟩,
  ⟨7, .ret 3, ⟨none, 1, 5⟩, [(4, .ctorTag 0 [.reg 5, .erased])], [], some 0, .ret, [], .direct none⟩,
  ⟨8, e2eClockCode, ⟨none, 2, 0⟩, [], [], some 0, .mem, [9], .direct none⟩,
  ⟨9, .ret 24, ⟨none, 2, 3⟩, [], [], some 0, .ret, [], .direct none⟩ ]
def e2eCtx : LowerCtx := ⟨e2eSource, [], e2eProg, ⟨e2eNodes, 0, #[]⟩⟩
def e2eBundle : CursorReplayBundle :=
  ⟨⟨1, 128, 1, [("e2eHelper", 0)]⟩, ⟨#[⟨0, none⟩, ⟨0, none⟩, ⟨0, none⟩, ⟨0, none⟩, ⟨0, some 0⟩,
    ⟨0, some 0⟩, ⟨0, none⟩, ⟨-16, none⟩, ⟨0, none⟩, ⟨-40, none⟩], []⟩, ⟨-56, -96, 40, 112⟩,
    ⟨[2], [], [], [], []⟩⟩
private inductive DetTrace (m : MonoProgram) (ro : MonoRodata) : MonoState → List MonoState → Prop where
  | nil (s : MonoState) : (∀ s', ¬ MonoStep m ro s s') → DetTrace m ro s []
  | cons {s s' rest} : MonoStep m ro s s' → DetTrace m ro s' rest → DetTrace m ro s (s' :: rest)
private theorem star_mem_detTrace {m ro} : ∀ {s₀ s : MonoState} {ts : List MonoState},
    DetTrace m ro s₀ ts → MonoStepStar m ro s₀ s → s = s₀ ∨ s ∈ ts
  | _, _, _, _, .refl _ => Or.inl rfl | _, _, _, .nil _ hNo, .step h1 _ => absurd h1 (hNo _)
  | _, _, _, .cons hStep hRest, .step h1 hStar => by
    have hEq := monoStep_deterministic h1 hStep
    subst hEq
    exact (star_mem_detTrace hRest hStar).elim (fun h => Or.inr (h ▸ List.mem_cons_self))
      (fun h => Or.inr (List.mem_cons_of_mem _ h))
private theorem noLoad_noSha {bcert : BoundaryLoadCert} {ctx : LowerCtx} {x : Input}
    {code : MonoCode} {env k mc}
    (hNL : ∀ dst fn args body w, code = .letBind dst (.app fn args) body → loadOps.lookup fn = some w → False)
    (hNS : ∀ dst args body, code = .letBind dst (.externCall "sol_sha256" args) body → False) :
    BoundaryAddrsInAccountMem bcert ctx x (.running code env k mc) :=
  ⟨fun _ _ dst fn args body _ _ _ w _ h hC hLk _ =>
      False.elim (hNL dst fn args body w ((MonoState.running.inj h).1.trans hC) hLk),
   fun _ _ dst args body _ _ _ _ _ _ h hC _ =>
      False.elim (hNS dst args body ((MonoState.running.inj h).1.trans hC))⟩
/-- Non-vacuous M13d witness exercising `cursorConditions_of_replay` with ABI scratch (`-16`/`4088`),
    `rawStackAlloc` (`-16`), displaced clock (`-56`/`-96`), and boundary account load (`ACC_MEM_LO`). -/
theorem witness_m13d_endToEnd (mem : UInt64 → UInt8) (host : Host) :
    let x := LowerReachSafety.witnessInput mem host
    checkCursorReplayBundle e2eBundle e2eCtx = true ∧
    displacedClockOff? e2eCtx e2eNodes[8] = some (-56 : Int16) ∧
    CursorObligations (lowerPrivate e2eCtx) e2eCtx x := by
  let x := LowerReachSafety.witnessInput mem host
  let mc0 : MonoMach := ⟨mem, host, STACK_MEM_LO + 4096⟩
  let sp1 : UInt64 := (STACK_MEM_LO + 4096) - sourceAlign8 16
  let mc1 : MonoMach := ⟨mem, { host with stackSp := sp1 }, sp1⟩
  let eh0 := MonoEnv.empty.bind 0 (.scalar ACC_MEM_LO)
  let e1 := eh0.bind 1 (.scalar 0)
  let e2 := e1.bind 2 (okVal (.scalar (loadBytes mem ACC_MEM_LO .b8)))
  let e3 := e2.bind 3 (.scalar 7)
  let s0 : MonoState := .running e2eEntryBody eh0 [] mc0
  let s1 : MonoState := .running e2eBranchCode e1 [] mc0
  let s2 : MonoState := .running e2eLoadCode e1 [] mc0
  let s3 : MonoState := .running e2eCallCode e2 [] mc0
  let s4 : MonoState := .running e2eHelperBody eh0 [.call 3 e2eAllocCode e2] mc0
  let s5 : MonoState := .running (.ret 10) (eh0.bind 10 (.scalar 7)) [.call 3 e2eAllocCode e2] mc0
  let s6 : MonoState := .running e2eAllocCode e3 [] mc0
  let s7 : MonoState := .running (.ret 3) (e3.bind 4 (okVal (.scalar sp1))) [] mc1
  let sh : MonoState := .halted ⟨7, mem, { host with stackSp := sp1 }⟩
  have hTr : DetTrace e2eSource [] s0 [s1, s2, s3, s4, s5, s6, s7, sh] :=
    .cons (.letVal rfl) (.cons (.casesTake rfl) (.cons (.letVal rfl) (.cons (.letCall rfl)
      (.cons (.letVal rfl) (.cons (.retFrame rfl) (.cons (.letVal rfl) (.cons (.retTop rfl)
        (.nil _ (fun _ h => by dsimp only [sh] at h
                               cases h)))))))))
  have hReach : ∀ s, MonoStepStar e2eSource [] (MonoState.init e2eSource x) s →
      s = s0 ∨ s = s1 ∨ s = s2 ∨ s = s3 ∨ s = s4 ∨ s = s5 ∨ s = s6 ∨ s = s7 ∨ s = sh := fun s hs => by
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using
      star_mem_detTrace hTr (show MonoStepStar e2eSource [] s0 s from hs)
  have hr0 : ReachableAllocNode e2eCtx x 0 [] s0 := .init rfl rfl rfl
  have hr1 : ReachableAllocNode e2eCtx x 1 [] s1 := .stepLocal hr0 (.letVal rfl) rfl List.mem_cons_self rfl rfl
  have hr2 : ReachableAllocNode e2eCtx x 2 [] s2 := .stepLocal hr1 (.casesTake rfl) rfl List.mem_cons_self rfl rfl
  have hr3 : ReachableAllocNode e2eCtx x 3 [] s3 := .stepLocal hr2 (.letVal rfl) rfl List.mem_cons_self rfl rfl
  have hr4 : ReachableAllocNode e2eCtx x 4 [6] s4 :=
    .stepCall hr3 rfl rfl List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) rfl rfl rfl rfl
  have hr5 : ReachableAllocNode e2eCtx x 5 [6] s5 := .stepLocal hr4 (.letVal rfl) rfl List.mem_cons_self rfl rfl
  have hr6 : ReachableAllocNode e2eCtx x 6 [] s6 := .stepRet hr5 rfl rfl rfl
  have hr7 : ReachableAllocNode e2eCtx x 7 [] s7 := .stepLocal hr6 (.letVal rfl) rfl List.mem_cons_self rfl rfl
  have hBundle : checkCursorReplayBundle e2eBundle e2eCtx = true := by decide +kernel
  have hTrack : MonoTrackable e2eCtx x := fun _ _ _ _ hs => match hReach _ hs with
    | .inl h => ⟨0, [], h ▸ hr0⟩ | .inr (.inl h) => ⟨1, [], h ▸ hr1⟩ | .inr (.inr (.inl h)) => ⟨2, [], h ▸ hr2⟩
    | .inr (.inr (.inr (.inl h))) => ⟨3, [], h ▸ hr3⟩ | .inr (.inr (.inr (.inr (.inl h)))) => ⟨4, [6], h ▸ hr4⟩
    | .inr (.inr (.inr (.inr (.inr (.inl h))))) => ⟨5, [6], h ▸ hr5⟩
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))) => ⟨6, [], h ▸ hr6⟩
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))) => ⟨7, [], h ▸ hr7⟩
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr h))))))) => absurd h (by simp [sh])
  have hSp0 : (STACK_MEM_LO + 4096).toNat - 40 ≤ (STACK_MEM_LO + 4096).toNat ∧
      (STACK_MEM_LO + 4096).toNat ≤ (STACK_MEM_LO + 4096).toNat ∧ (STACK_MEM_LO + 4096).toNat % 8 = 0 := by decide
  have hSp1 : (STACK_MEM_LO + 4096).toNat - 40 ≤ ((STACK_MEM_LO + 4096) - sourceAlign8 16).toNat ∧
      ((STACK_MEM_LO + 4096) - sourceAlign8 16).toNat ≤ (STACK_MEM_LO + 4096).toNat ∧
      ((STACK_MEM_LO + 4096) - sourceAlign8 16).toNat % 8 = 0 := by decide
  have hBump : ∀ s, MonoStepStar e2eSource [] (MonoState.init e2eSource x) s →
      SrcBumpReady e2eBundle.clock x s := fun s hs _ _ _ _ hms => by
    rcases hReach s hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (obtain ⟨_, _, _, rfl⟩ := MonoState.running.inj hms
                   exact hSp0)
    · obtain ⟨_, _, _, rfl⟩ := MonoState.running.inj hms
      exact hSp1
    · exact absurd hms (by simp [sh])
  have hAcc : ∀ s, MonoStepStar e2eSource [] (MonoState.init e2eSource x) s →
      BoundaryAddrsInAccountMem e2eBundle.loads e2eCtx x s := fun s hs => by
    rcases hReach s hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact noLoad_noSha (fun _ _ _ _ _ h _ => nomatch h) (fun _ _ _ h => nomatch h)
    · exact noLoad_noSha (fun _ _ _ _ _ h _ => nomatch h) (fun _ _ _ h => nomatch h)
    · refine ⟨fun _ _ _ _ _ _ _ _ _ _ _ h hC hLk hHd => ?_,
              fun _ _ _ _ _ _ _ _ _ _ _ h hC _ => nomatch ((MonoState.running.inj h).1.trans hC)⟩
      obtain ⟨hEqC, rfl, rfl, rfl⟩ := MonoState.running.inj h
      cases hEqC.trans hC
      simp only [loadOps, List.lookup, beq_self_eq_true] at hLk
      cases hLk
      simp only [List.head?_cons, Option.bind_some, evalAtom, e1, eh0, MonoEnv.bind] at hHd
      cases hHd
      exact Or.inl ⟨by decide, by decide⟩
    · exact noLoad_noSha (fun _ _ _ _ _ h hLk => by
        cases h
        rw [show loadOps.lookup `e2eHelper = none from by decide] at hLk
        cases hLk) (fun _ _ _ h => nomatch h)
    · exact noLoad_noSha (fun _ _ _ _ _ h _ => nomatch h) (fun _ _ _ h => nomatch h)
    · exact noLoad_noSha (fun _ _ _ _ _ h _ => nomatch h) (fun _ _ _ h => nomatch h)
    · exact noLoad_noSha (fun _ _ _ _ _ h hLk => by
        cases h
        rw [show loadOps.lookup `LeanSVM.rawStackAlloc = none from by decide] at hLk
        cases hLk) (fun _ _ _ h => nomatch h)
    · exact noLoad_noSha (fun _ _ _ _ _ h _ => nomatch h) (fun _ _ _ h => nomatch h)
    · exact ⟨fun _ _ _ _ _ _ _ _ _ _ _ h _ _ _ => absurd h (by simp [sh]),
             fun _ _ _ _ _ _ _ _ _ _ _ h _ _ => absurd h (by simp [sh])⟩
  obtain ⟨hLo, hHi, hAl⟩ : STACK_MEM_LO.toNat + 128 ≤ (STACK_MEM_LO + 4096).toNat ∧
      (STACK_MEM_LO + 4096).toNat + 4096 * 1 ≤ STACK_MEM_HI.toNat ∧ (STACK_MEM_LO + 4096).toNat % 8 = 0 := by decide
  exact ⟨hBundle, by decide +kernel, cursorConditions_of_replay hBundle hLo hHi hAl
    hTrack hBump (fun _ => hAcc) (fun _ _ _ => extraSyscallSafe_nil rfl _ _)⟩
/-- Negative rejection checks: undeclared loads, stack-region literal loads, unapproved syscalls, SHA-256. -/
theorem boundaryLoads_rejects_invalid :
    let mkBad (c : MonoCode) (r : LowerRule) : LowerCtx :=
      { e2eCtx with cert := ⟨#[⟨0, c, ⟨none, 0, 0⟩, [], [], some 0, r, [], .direct none⟩], 0, #[]⟩ }
    checkBoundaryLoads e2eBundle.frame ⟨[], [], [], [], []⟩ e2eCtx = false ∧
    checkBoundaryLoads e2eBundle.frame ⟨[0], [], [], [], []⟩
      (mkBad (.letBind 1 (.app `LeanSVM.rawLoadU64 [.lit (.uint64 STACK_MEM_LO), .erased]) (.ret 1)) .mem) = false ∧
    checkBoundaryLoads e2eBundle.frame ⟨[], [], [], [0], []⟩
      (mkBad (.letBind 1 (.app `LeanSVM.rawLoadU64 [.lit (.uint64 STACK_MEM_LO), .erased]) (.ret 1)) .mem) = false ∧
    checkBoundaryLoads e2eBundle.frame ⟨[], [], [], [], []⟩
      (mkBad (.letBind 1 (.externCall "sol_invoke_signed_c" [.var 0]) (.ret 1)) .syscall) = false ∧
    checkBoundaryLoads e2eBundle.frame ⟨[], [], [], [], []⟩
      (mkBad (.letBind 1 (.externCall "sol_sha256" [.var 0, .var 1, .var 2]) (.ret 1)) .syscall) = false :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

def alCallCode : MonoCode := .letBind 4 (.app `alHelper [.var 0]) (.ret 4)
def alLoadCode : MonoCode := .letBind 3 (.app `LeanSVM.rawLoadU64 [.var 2, .erased]) alCallCode
def alProjCode : MonoCode := .letBind 2 (.proj 0 1) alLoadCode
def alAllocCode : MonoCode := .letBind 1 (.app `LeanSVM.rawStackAlloc [.lit (.uint64 16), .erased]) alProjCode
def alHelperBody : MonoCode := .letBind 10 (.atom (.lit (.uint64 7))) (.ret 10)
def alSource : MonoProgram :=
  ⟨`alEntry, [⟨`alEntry, [0], alAllocCode⟩, ⟨`alHelper, [0], alHelperBody⟩]⟩
def alHelperIR : Func :=
  { name := "alHelper", labelPrefix := "alHelper", isEntry := false, params := #[0], stackAllocBytes := 24,
    nextVReg := 2, blocks := #[⟨0, #[], #[.storeStackImm .b8 (-8) 0, .constImm 1 7], .ret 1⟩] }
def alEntryIR : Func :=
  { name := "alEntry", labelPrefix := "", isEntry := true, params := #[0], stackAllocBytes := 128, nextVReg := 6,
    blocks := #[⟨0, #[], #[.stackAddr 1 (-16), .mov 2 1, .load .b8 3 2 0,
      .stackAddr 4 (-40), .storeStack .b8 (-40) 0, .call (some 5) "alHelper" #[4]], .ret 5⟩] }
def alProg : Program := { entry := alEntryIR, helpers := #[alHelperIR], rodata := ByteArray.empty }
def alNodes : Array LowerNode := #[
  ⟨0, alAllocCode, ⟨none, 0, 0⟩, [(0, .reg 0)], [], some 0, .mem, [1], .direct none⟩,
  ⟨1, alProjCode, ⟨none, 0, 1⟩, [(0, .reg 0), (1, .ctorTag 0 [.reg 1, .erased])], [], some 0, .val, [2],
    .direct none⟩,
  ⟨2, alLoadCode, ⟨none, 0, 2⟩, [(0, .reg 0), (1, .ctorTag 0 [.reg 1, .erased]), (2, .reg 2)], [], some 0,
    .mem, [3], .direct none⟩,
  ⟨3, alCallCode, ⟨none, 0, 3⟩,
    [(0, .reg 0), (1, .ctorTag 0 [.reg 1, .erased]), (2, .reg 2), (3, .ctorTag 0 [.reg 3, .erased])], [],
    some 0, .argPack, [4, 6], .direct none⟩,
  ⟨4, alHelperBody, ⟨some "alHelper", 0, 0⟩, [(0, .reg 0)], [], some 1, .val, [5], .direct none⟩,
  ⟨5, .ret 10, ⟨some "alHelper", 0, 1⟩, [(0, .reg 0), (10, .reg 1)], [], some 1, .helperRet, [],
    .direct none⟩,
  ⟨6, .ret 4, ⟨none, 0, 6⟩, [(0, .reg 0), (4, .reg 5)], [], some 0, .ret, [], .direct none⟩ ]
def alCtx : LowerCtx := ⟨alSource, [], alProg, ⟨alNodes, 0, #[]⟩⟩
def alBundle : CursorReplayBundle :=
  ⟨⟨1, 128, 1, [("alHelper", 0)]⟩,
   ⟨#[⟨0, none⟩, ⟨-16, none⟩, ⟨-16, none⟩, ⟨-16, none⟩, ⟨-16, some (-16)⟩, ⟨-16, some (-16)⟩, ⟨-16, none⟩], []⟩,
   ⟨-80, -120, 40, 128⟩,
   { allowedLoadNodes := [], allowedShaNodes := [], allowedStackLoadNodes := [2] }⟩

/-- Fix #5 non-vacuity witness: a live `rawStackAlloc` 16-byte buffer (lowered to `.stackAddr 1 (-16)`,
    `.mov 2 1`, `.load .b8 3 2 0` and certified by `checkStackAllocNodeCert`) followed by `rawLoadU64` is
    accepted via `allowedStackLoadNodes := [2]`, stays outside compiler scratch `lowerPrivate alCtx x`,
    passes `checkCursorReplayBundle`, and discharges `CursorObligations`, while overlapping scratch fails. -/
theorem witness_fix5_liveStackAlloc_load (mem : UInt64 → UInt8) (host : Host) :
    let x := LowerReachSafety.witnessInput mem host
    let sp1 : UInt64 := (STACK_MEM_LO + 4096) - sourceAlign8 16
    checkCursorReplayBundle alBundle alCtx = true ∧
    checkStackAllocNodeCert (LowerRegFacts.computeRegFacts alProg) alCtx alNodes[0] = true ∧
    checkBoundaryLoads alBundle.frame { allowedLoadNodes := [], allowedShaNodes := [] } alCtx = false ∧
    checkStackAllocScratchDisjoint e2eBundle.alloc e2eBundle.clock e2eCtx = false ∧
    lowerPrivate alCtx x ((STACK_MEM_LO + 4096) + signExt16 (-40)) ∧
    (∀ i < 16, ¬ lowerPrivate alCtx x (sp1 + UInt64.ofNat i)) ∧
    CursorObligations (lowerPrivate alCtx) alCtx x := by
  let x := LowerReachSafety.witnessInput mem host
  let sp1 : UInt64 := (STACK_MEM_LO + 4096) - sourceAlign8 16
  let mc0 : MonoMach := ⟨mem, host, STACK_MEM_LO + 4096⟩
  let mc1 : MonoMach := ⟨mem, { host with stackSp := sp1 }, sp1⟩
  let eh0 := MonoEnv.empty.bind 0 (.scalar ACC_MEM_LO)
  let e1 := eh0.bind 1 (okVal (.scalar sp1))
  let e2 := e1.bind 2 (.scalar sp1)
  let e3 := e2.bind 3 (okVal (.scalar (loadBytes mem sp1 .b8)))
  let s0 : MonoState := .running alAllocCode eh0 [] mc0
  let s1 : MonoState := .running alProjCode e1 [] mc1
  let s2 : MonoState := .running alLoadCode e2 [] mc1
  let s3 : MonoState := .running alCallCode e3 [] mc1
  let s4 : MonoState := .running alHelperBody eh0 [.call 4 (.ret 4) e3] mc1
  let s5 : MonoState := .running (.ret 10) (eh0.bind 10 (.scalar 7)) [.call 4 (.ret 4) e3] mc1
  let s6 : MonoState := .running (.ret 4) (e3.bind 4 (.scalar 7)) [] mc1
  let sh : MonoState := .halted ⟨7, mem, { host with stackSp := sp1 }⟩
  have hTr : DetTrace alSource [] s0 [s1, s2, s3, s4, s5, s6, sh] :=
    .cons (.letVal rfl) (.cons (.letVal rfl) (.cons (.letVal rfl) (.cons (.letCall rfl)
      (.cons (.letVal rfl) (.cons (.retFrame rfl) (.cons (.retTop rfl)
        (.nil _ (fun _ h => by dsimp only [sh] at h
                               cases h))))))))
  have hReach : ∀ s, MonoStepStar alSource [] (MonoState.init alSource x) s →
      s = s0 ∨ s = s1 ∨ s = s2 ∨ s = s3 ∨ s = s4 ∨ s = s5 ∨ s = s6 ∨ s = sh := fun s hs => by
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using
      star_mem_detTrace hTr (show MonoStepStar alSource [] s0 s from hs)
  have hr0 : ReachableAllocNode alCtx x 0 [] s0 := .init rfl rfl rfl
  have hr1 : ReachableAllocNode alCtx x 1 [] s1 := .stepLocal hr0 (.letVal rfl) rfl List.mem_cons_self rfl rfl
  have hr2 : ReachableAllocNode alCtx x 2 [] s2 := .stepLocal hr1 (.letVal rfl) rfl List.mem_cons_self rfl rfl
  have hr3 : ReachableAllocNode alCtx x 3 [] s3 := .stepLocal hr2 (.letVal rfl) rfl List.mem_cons_self rfl rfl
  have hr4 : ReachableAllocNode alCtx x 4 [6] s4 :=
    .stepCall hr3 rfl rfl List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) rfl rfl rfl rfl
  have hr5 : ReachableAllocNode alCtx x 5 [6] s5 := .stepLocal hr4 (.letVal rfl) rfl List.mem_cons_self rfl rfl
  have hr6 : ReachableAllocNode alCtx x 6 [] s6 := .stepRet hr5 rfl rfl rfl
  have hBundle : checkCursorReplayBundle alBundle alCtx = true := by decide +kernel
  have hTrack : MonoTrackable alCtx x := fun _ _ _ _ hs => match hReach _ hs with
    | .inl h => ⟨0, [], h ▸ hr0⟩ | .inr (.inl h) => ⟨1, [], h ▸ hr1⟩ | .inr (.inr (.inl h)) => ⟨2, [], h ▸ hr2⟩
    | .inr (.inr (.inr (.inl h))) => ⟨3, [], h ▸ hr3⟩ | .inr (.inr (.inr (.inr (.inl h)))) => ⟨4, [6], h ▸ hr4⟩
    | .inr (.inr (.inr (.inr (.inr (.inl h))))) => ⟨5, [6], h ▸ hr5⟩
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))) => ⟨6, [], h ▸ hr6⟩
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr h)))))) => absurd h (by simp [sh])
  have hSp0 : (STACK_MEM_LO + 4096).toNat - 40 ≤ (STACK_MEM_LO + 4096).toNat ∧
      (STACK_MEM_LO + 4096).toNat ≤ (STACK_MEM_LO + 4096).toNat ∧ (STACK_MEM_LO + 4096).toNat % 8 = 0 := by decide
  have hSp1 : (STACK_MEM_LO + 4096).toNat - 40 ≤ sp1.toNat ∧ sp1.toNat ≤ (STACK_MEM_LO + 4096).toNat ∧
      sp1.toNat % 8 = 0 := by decide
  have hBump : ∀ s, MonoStepStar alSource [] (MonoState.init alSource x) s →
      SrcBumpReady alBundle.clock x s := fun s hs _ _ _ _ hms => by
    rcases hReach s hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨_, _, _, rfl⟩ := MonoState.running.inj hms
      exact hSp0
    all_goals try (obtain ⟨_, _, _, rfl⟩ := MonoState.running.inj hms
                   exact hSp1)
    · exact absurd hms (by simp [sh])
  have hLive16 : BytesInLiveStackAlloc alCtx x s2 sp1 16 :=
    ⟨0, alNodes[0], 1, .lit (.uint64 16), 16, [.erased], alProjCode, eh0, [], mc0, s1, rfl, rfl, rfl, by decide,
      .refl _, .letVal rfl, .step (.letVal rfl) (.refl _),
      show (sourceAlign8 16).toNat ≤ (STACK_MEM_LO + 4096).toNat from by decide,
      Nat.le_refl _,
      show ((STACK_MEM_LO + 4096) - sourceAlign8 16).toNat + 16 ≤ (STACK_MEM_LO + 4096).toNat from by decide⟩
  have hLive8 : BytesInLiveStackAlloc alCtx x s2 sp1 8 :=
    ⟨0, alNodes[0], 1, .lit (.uint64 16), 16, [.erased], alProjCode, eh0, [], mc0, s1, rfl, rfl, rfl, by decide,
      .refl _, .letVal rfl, .step (.letVal rfl) (.refl _),
      show (sourceAlign8 16).toNat ≤ (STACK_MEM_LO + 4096).toNat from by decide,
      Nat.le_refl _,
      show ((STACK_MEM_LO + 4096) - sourceAlign8 16).toNat + 8 ≤ (STACK_MEM_LO + 4096).toNat from by decide⟩
  have hAcc : ∀ s, MonoStepStar alSource [] (MonoState.init alSource x) s →
      BoundaryAddrsInAccountMem alBundle.loads alCtx x s := fun s hs => by
    rcases hReach s hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact noLoad_noSha (fun _ _ _ _ _ h hLk => by
        cases h
        rw [show loadOps.lookup `LeanSVM.rawStackAlloc = none from by decide] at hLk
        cases hLk) (fun _ _ _ h => nomatch h)
    · exact noLoad_noSha (fun _ _ _ _ _ h _ => nomatch h) (fun _ _ _ h => nomatch h)
    · refine ⟨fun n hn _ _ _ _ _ _ _ _ _ h hC hLk hHd => ?_,
              fun _ _ _ _ _ _ _ _ _ _ _ h hC _ => nomatch ((MonoState.running.inj h).1.trans hC)⟩
      obtain ⟨hEqC, rfl, rfl, rfl⟩ := MonoState.running.inj h
      have hSrc : n.srcCode = alLoadCode := hEqC.symm
      simp only [alCtx, alNodes, List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · cases hSrc
      · cases hSrc
      · cases (hC.symm.trans hSrc)
        simp only [loadOps, List.lookup] at hLk
        cases hLk
        simp only [List.head?_cons, Option.bind_some, evalAtom, e2, MonoEnv.bind] at hHd
        cases hHd
        exact Or.inr ⟨by decide, hLive8⟩
      · cases hSrc
      · cases hSrc
      · cases hSrc
      · cases hSrc
    · exact noLoad_noSha (fun _ _ _ _ _ h hLk => by
        cases h
        rw [show loadOps.lookup `alHelper = none from by decide] at hLk
        cases hLk) (fun _ _ _ h => nomatch h)
    · exact noLoad_noSha (fun _ _ _ _ _ h _ => nomatch h) (fun _ _ _ h => nomatch h)
    · exact noLoad_noSha (fun _ _ _ _ _ h _ => nomatch h) (fun _ _ _ h => nomatch h)
    · exact noLoad_noSha (fun _ _ _ _ _ h _ => nomatch h) (fun _ _ _ h => nomatch h)
    · exact ⟨fun _ _ _ _ _ _ _ _ _ _ _ h _ _ _ => absurd h (by simp [sh]),
             fun _ _ _ _ _ _ _ _ _ _ _ h _ _ => absurd h (by simp [sh])⟩
  obtain ⟨hLo, hHi, hAl⟩ : STACK_MEM_LO.toNat + 128 ≤ (STACK_MEM_LO + 4096).toNat ∧
      (STACK_MEM_LO + 4096).toNat + 4096 * 1 ≤ STACK_MEM_HI.toNat ∧ (STACK_MEM_LO + 4096).toNat % 8 = 0 := by decide
  have hLay : checkFrameLayout alBundle.frame alCtx.target = true := by decide +kernel
  have hDep : checkCertCallDepths alBundle.frame alCtx = true := by decide +kernel
  have hAlc : checkAllocFrontier alBundle.frame alBundle.alloc alCtx = true := by decide +kernel
  have hClk : checkClockLayout alBundle.frame alBundle.clock alCtx = true := by decide +kernel
  have hDisj : checkStackAllocScratchDisjoint alBundle.alloc alBundle.clock alCtx = true := by decide +kernel
  let call3 : CallSyntax := ⟨some 5, "alHelper", #[4], some ⟨4, -40, [(-40, 0)]⟩, [4088]⟩
  have hAbi24 : lowerPrivate alCtx x ((STACK_MEM_LO + 4096) + signExt16 (-40)) :=
    Or.inl ⟨alNodes[3],
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)),
      0, call3, none, -40, rfl, rfl, rfl, rfl, List.mem_cons_self, 0, by decide,
      by simp [x, LowerReachSafety.witnessInput]⟩
  have hOutside16 := (liveStackAlloc_outside_lowerPrivate (x := x) hLay hDep hAlc hClk hDisj hLo hHi
    hTrack hBump hLive16).2
  exact ⟨hBundle, by decide +kernel, by decide +kernel, by decide +kernel, hAbi24, hOutside16,
    cursorConditions_of_replay hBundle hLo hHi hAl hTrack hBump (fun _ => hAcc) (fun _ _ _ => extraSyscallSafe_nil rfl _ _)⟩
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerReachEndToEnd."
end LeanSVM.Compiler.LowerReachEndToEnd
