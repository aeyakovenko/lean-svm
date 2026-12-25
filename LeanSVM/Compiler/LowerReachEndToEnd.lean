/- LeanSVM.Compiler.LowerReachEndToEnd — M13d (`#169` / `lean-svm#76`): boundary load discharge
   (`boundaryAccess_of_scratch`) and unified cursor replay discharge
   (`CursorReplayBundle`, `cursorConditions_of_replay`). -/
import LeanSVM.Compiler.LowerReachStackAlloc
set_option autoImplicit false
namespace LeanSVM.Compiler.LowerReachEndToEnd
open LeanSVM Verify Compiler CompileProofs Proofs LowerObservation LowerProofs LowerSource LowerSemantics
open LowerCertificate LowerHelperABI LowerScratchObs LowerStackAlloc LowerABIEndToEnd LowerCursorDisplaced
open ProgramRefinement ProgramMachine CertifiedAdmissibility RuntimeFrameSafety LowerReachSafety
open LowerReachAlloc LowerReachClock LowerProgramReplay CertifiedProgramAuto CheckedProgramAuto
attribute [local instance] LowerValue.instDecidableEqMonoCode


/-! ### Boundary Load Discharge -/
private theorem evalAtoms_length {e : MonoEnv} :
    ∀ {args : List MonoAtom} {xs : List MonoVal}, evalAtoms e args = some xs → xs.length = args.length
  | [], _, h => by cases Option.some.inj (by simpa [evalAtoms] using h)
                   rfl
  | a :: as, _, h => by
    simp only [evalAtoms, Bind.bind, Option.bind] at h
    cases ha : evalAtom e a with
    | none => simp [ha] at h
    | some _ =>
      cases hr : evalAtoms e as with
      | none => simp [ha, hr] at h
      | some _ =>
        cases Option.some.inj (by simpa [ha, hr] using h)
        exact congrArg Nat.succ (evalAtoms_length hr)
private theorem sysArgs_len3 {xs : List MonoVal} {ca} (hLen : xs.length = 3)
    (hSys : sysArgs xs = some ca) : ∃ p n out, xs = [.scalar p, .scalar n, .scalar out] ∧ ca = (p, n, out, 0, 0) := by
  rcases xs with _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | _⟩⟩⟩
  all_goals try simp at hLen
  unfold sysArgs at hSys
  rcases v1 with _ | _ | _ | _
  all_goals try cases hSys
  rcases v2 with _ | _ | _ | _
  all_goals try cases hSys
  rcases v3 with _ | _ | _ | _
  all_goals try cases hSys
  exact ⟨_, _, _, rfl, rfl⟩
/-- No certificate node reserves an out-slot word or a clock buffer. -/
def checkNoPrivate (ctx : LowerCtx) : Bool :=
  LowerABIEndToEnd.checkNoScratch ctx && ctx.cert.nodes.toList.all fun n => (displacedClockOff? ctx n).isNone

theorem lowerPrivate_empty {ctx : LowerCtx} (h : checkNoPrivate ctx = true) (x : Input) (a : Ptr) :
    ¬ lowerPrivate ctx x a := by
  obtain ⟨hAbi, hClock⟩ := Bool.and_eq_true_iff.mp h
  have hNoClock : ∀ n ∈ ctx.cert.nodes.toList, displacedClockOff? ctx n = none := fun n hn =>
    Option.isNone_iff_eq_none.mp (List.all_eq_true.mp hClock n hn)
  have hNoWord : ∀ n ∈ ctx.cert.nodes.toList, ∀ call m, callSyntax? ctx n = some call →
      siteMode? ctx n = some m → reservedOffsets call m = [] := by
    intro n hn call m hc hm
    have hNode := List.all_eq_true.mp hAbi n hn
    simpa [hc, hm] using hNode
  rintro (⟨n, hn, _, call, m, off, hc, hm, _, _, hoff, _⟩ | ⟨n, hn, _, off, _, hclock, _⟩ |
    ⟨_, _, _, _, n, off, _, hn, _, hclock, _⟩)
  · rw [hNoWord n hn call m hc hm] at hoff
    cases hoff
  · rw [hNoClock n hn] at hclock
    cases hclock
  · rw [hNoClock n hn] at hclock
    cases hclock

/-- Boundary access only requires visibility of account memory and of the authorized live buffers. -/
theorem boundaryAccess_of_visible {fcert : FrameLayoutCert} {bcert : BoundaryLoadCert}
    {ctx : LowerCtx} {x : Input} (hBnd : checkBoundaryLoads fcert bcert ctx = true)
    (hVis : ∀ a : Ptr, ACC_MEM_LO.toNat ≤ a.toNat → ¬ lowerPrivate ctx x a)
    (hStackVis : ∀ s, MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s →
      ∀ n ∈ ctx.cert.nodes.toList,
        (bcert.allowedStackLoadNodes.contains n.id = true ∨
          bcert.allowedStackShaNodes.contains n.id = true) →
      ∀ p nB, BytesInLiveStackAlloc ctx x s p nB →
        p.toNat + nB ≤ 2 ^ 64 ∧ ∀ i < nB, ¬ lowerPrivate ctx x (p + UInt64.ofNat i))
    (hAcc : ∀ s, MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s →
      BoundaryAddrsInAccountMem bcert ctx x s)
    (hExtra : ∀ s, MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s →
      ExtraSyscallSafe bcert (lowerPrivate ctx x) s) :
    ∀ s, MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s →
      BoundaryLoadsOutsidePrivate ctx { x with privateRegion := lowerPrivate ctx x } s := by
  have hAllNodes := ((Bool.and_eq_true _ _).mp hBnd).2
  intro s hs ⟨n, hn, env0, k0, mc0, hms⟩
  have hNode := List.all_eq_true.mp hAllNodes n hn
  obtain ⟨hLoadAcc, hShaAcc⟩ := hAcc s hs
  refine ⟨?_, ?_, ?_⟩
  · intro dst fn args body env k mc w addr hEq hLk hHead i hi
    obtain ⟨hCode, rfl, rfl, rfl⟩ := MonoState.running.inj (hEq.symm.trans hms)
    rcases hLoadAcc n hn dst fn args body env k mc w addr hms hCode.symm hLk hHead with hB | hStk
    · have hGe := addr_add_toNat_bound hB.2 hi
      exact hVis _ (by have := hB.1
                       omega)
    · exact (hStackVis s hs n hn (Or.inl hStk.1) addr (memSizeNat w) hStk.2).2 i hi
  · intro dst sym args body env k mc xs callArgs rv mem host mem2 hEq hEv hSys hAgree hCall
    obtain ⟨hCode, rfl, rfl, rfl⟩ := MonoState.running.inj (hEq.symm.trans hms)
    simp only [checkBoundaryNode, hCode.symm] at hNode
    by_cases hLog : sym = "sol_log_64_"
    · subst hLog
      exact LowerEffects.respects_log64 (lowerPrivate ctx x) callArgs mc.mem mem2 mc.host rv mem host hAgree hCall
    · by_cases hMem : sym = "sol_memset_"
      · subst hMem
        exact LowerEffects.respects_memset (lowerPrivate ctx x) callArgs mc.mem mem2 mc.host rv mem host hAgree hCall
      · by_cases hClk : sym = "sol_get_clock_sysvar"
        · subst hClk
          exact LowerCursorDisplaced.respects_clock (lowerPrivate ctx x) callArgs mc.mem mem2 mc.host
            rv mem host hAgree hCall
        · by_cases hRnt : sym = "sol_get_rent_sysvar"
          · subst hRnt
            exact LowerCursorDisplaced.respects_rent (lowerPrivate ctx x) callArgs mc.mem mem2 mc.host
              rv mem host hAgree hCall
          · have hAutoF : isAutoSafeSyscall sym = false := by
              simp [isAutoSafeSyscall, beq_false_of_ne hLog, beq_false_of_ne hMem,
                beq_false_of_ne hClk, beq_false_of_ne hRnt]
            simp only [hAutoF, Bool.false_eq_true, ↓reduceIte] at hNode
            by_cases hS256 : sym = "sol_sha256"
            · subst hS256
              simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hNode
              obtain ⟨p, cnt, out, rfl, rfl⟩ := sysArgs_len3 ((evalAtoms_length hEv).trans hNode.2) hSys
              exact sha256_respects_of_slices hAgree
                (slicesVisible_of_boundaryMem hVis (fun hStk => hStackVis s hs n hn (Or.inr hStk))
                  (hShaAcc n hn dst args body env k mc p cnt out hms hCode.symm hEv)) hCall
            · simp only [beq_false_of_ne hS256, Bool.false_eq_true, ↓reduceIte, List.contains_eq_mem,
                decide_eq_true_eq] at hNode
              exact (hExtra s hs).1 dst sym args body env k mc xs callArgs rv mem host mem2
                hEq hNode hEv hSys hAgree hCall
  · intro dst sym args body env k mc xs callArgs mem2 hEq hEv hSys hAgree hNone
    obtain ⟨hCode, rfl, rfl, rfl⟩ := MonoState.running.inj (hEq.symm.trans hms)
    simp only [checkBoundaryNode, hCode.symm] at hNode
    by_cases hLog : sym = "sol_log_64_"
    · subst hLog
      exact LowerCursorDisplaced.refused_of_respects (LowerEffects.respects_log64 _) hAgree hNone
    · by_cases hMem : sym = "sol_memset_"
      · subst hMem
        exact LowerCursorDisplaced.refused_of_respects (LowerEffects.respects_memset _) hAgree hNone
      · by_cases hClk : sym = "sol_get_clock_sysvar"
        · subst hClk
          exact LowerCursorDisplaced.refused_of_respects (LowerCursorDisplaced.respects_clock _) hAgree hNone
        · by_cases hRnt : sym = "sol_get_rent_sysvar"
          · subst hRnt
            exact LowerCursorDisplaced.refused_of_respects (LowerCursorDisplaced.respects_rent _) hAgree hNone
          · have hAutoF : isAutoSafeSyscall sym = false := by
              simp [isAutoSafeSyscall, beq_false_of_ne hLog, beq_false_of_ne hMem,
                beq_false_of_ne hClk, beq_false_of_ne hRnt]
            simp only [hAutoF, Bool.false_eq_true, ↓reduceIte] at hNode
            by_cases hS256 : sym = "sol_sha256"
            · subst hS256
              simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hNode
              obtain ⟨p, cnt, out, rfl, rfl⟩ := sysArgs_len3 ((evalAtoms_length hEv).trans hNode.2) hSys
              have hVis1 := slicesVisible_of_boundaryMem hVis
                (fun hStk => hStackVis s hs n hn (Or.inr hStk))
                (hShaAcc n hn dst args body env k mc p cnt out hms hCode.symm hEv)
              have hVis2 := LowerSyscallFraming.slicesVisible_agree _ _
                (SvmState.ofMemMeta mem2 mc.host) _ _ hAgree hVis1
              cases hc : solanaSyscallSem.call "sol_sha256" (p, cnt, out, 0, 0) mem2 mc.host with
              | none => rfl
              | some res =>
                obtain ⟨rv, mem', host⟩ := res
                obtain ⟨_, h1, _⟩ := sha256_respects_of_slices hAgree.symm hVis2 hc
                rw [hNone] at h1
                cases h1
            · simp only [beq_false_of_ne hS256, Bool.false_eq_true, ↓reduceIte, List.contains_eq_mem,
                decide_eq_true_eq] at hNode
              exact (hExtra s hs).2 dst sym args body env k mc xs callArgs mem2
                hEq hNode hEv hSys hAgree hNone

/-- With no private memory every load reads outside it and every syscall respects it,
    refusals included. -/
theorem boundaryAccess_of_noPrivate {ctx : LowerCtx} (h : checkNoPrivate ctx = true) (x : Input)
    (s : MonoState) :
    BoundaryLoadsOutsidePrivate ctx { x with privateRegion := lowerPrivate ctx x } s := by
  have hNone := lowerPrivate_empty h x
  intro _
  refine ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ i _ => hNone _, ?_, ?_⟩
  · intro _ sym _ _ _ _ mc _ callArgs rv mem host mem2 _ _ _ hAgree hCall
    have hEq : mc.mem = mem2 := funext fun a => hAgree a (hNone a)
    exact ⟨mem, hEq ▸ hCall, fun _ _ => rfl⟩
  · intro _ sym _ _ _ _ mc _ callArgs mem2 _ _ _ hAgree hCall
    have hEq : mc.mem = mem2 := funext fun a => hAgree a (hNone a)
    exact hEq ▸ hCall

/-- Load separation: free without private memory, else from account-memory and syscall facts. -/
theorem boundaryAccess_of_scratch {fcert : FrameLayoutCert} {bcert : BoundaryLoadCert}
    {ctx : LowerCtx} {x : Input} (hBnd : checkBoundaryLoads fcert bcert ctx = true)
    (hVis : ∀ a : Ptr, ACC_MEM_LO.toNat ≤ a.toNat → ¬ lowerPrivate ctx x a)
    (hStackVis : ∀ s, MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s →
      ∀ n ∈ ctx.cert.nodes.toList,
        (bcert.allowedStackLoadNodes.contains n.id = true ∨
          bcert.allowedStackShaNodes.contains n.id = true) →
      ∀ p nB, BytesInLiveStackAlloc ctx x s p nB →
        p.toNat + nB ≤ 2 ^ 64 ∧ ∀ i < nB, ¬ lowerPrivate ctx x (p + UInt64.ofNat i))
    (hAcc : checkNoPrivate ctx = false → ∀ s, MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s →
      BoundaryAddrsInAccountMem bcert ctx x s)
    (hExtra : checkNoPrivate ctx = false → ∀ s,
      MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s →
      ExtraSyscallSafe bcert (lowerPrivate ctx x) s) :
    ∀ s, MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s →
      BoundaryLoadsOutsidePrivate ctx { x with privateRegion := lowerPrivate ctx x } s := by
  cases hNo : checkNoPrivate ctx with
  | true => exact fun s _ => boundaryAccess_of_noPrivate hNo x s
  | false => exact boundaryAccess_of_visible hBnd hVis hStackVis (hAcc hNo) (hExtra hNo)

/-! ### 2. Unified `CursorReplayBundle` & `cursorConditions_of_replay` -/
/-- Unified static certificate bundle covering all M13a-d cursor-scratch obligations. -/
structure CursorReplayBundle where
  frame : FrameLayoutCert
  alloc : AllocFrontierCert
  clock : ClockLayoutCert
  loads : BoundaryLoadCert
  deriving DecidableEq, Repr
def checkSiteNodeConsistencyWith (rf : LowerRegFacts.RegFactsCert) (ctx : LowerCtx) : Bool :=
  ctx.cert.nodes.toList.all fun n1 => ctx.cert.nodes.toList.all fun n2 =>
    n1.srcCode != n2.srcCode ||
    !((nodeSiteWithFacts? (LowerRegFacts.atLoc ctx.target rf n2.irLoc) ctx n2).isSome &&
      n2.callDepth?.isSome && checkStackAllocNodeCert rf ctx n2) ||
    ((nodeSiteWithFacts? (LowerRegFacts.atLoc ctx.target rf n1.irLoc) ctx n1).isSome &&
      n1.callDepth?.isSome && checkStackAllocNodeCert rf ctx n1)
def checkSiteNodeConsistency (ctx : LowerCtx) : Bool :=
  checkSiteNodeConsistencyWith (LowerRegFacts.computeRegFacts ctx.target) ctx
def checkCursorReplayBundleWith (rf : LowerRegFacts.RegFactsCert) (b : CursorReplayBundle)
    (ctx : LowerCtx) : Bool :=
  checkFrameLayout b.frame ctx.target && checkCertCallDepths b.frame ctx &&
  checkAllocFrontierWith rf b.frame b.alloc ctx && checkNoCodeAliasWith rf ctx &&
  checkSiteNodeConsistencyWith rf ctx && checkClockLayout b.frame b.clock ctx &&
  checkBoundaryLoads b.frame b.loads ctx &&
  (b.loads.allowedStackLoadNodes.isEmpty && b.loads.allowedStackShaNodes.isEmpty ||
    checkStackAllocScratchDisjoint b.alloc b.clock ctx)
def checkCursorReplayBundle (b : CursorReplayBundle) (ctx : LowerCtx) : Bool :=
  checkCursorReplayBundleWith (LowerRegFacts.computeRegFacts ctx.target) b ctx
/-- All five cursor-side runtime obligations parameterized by an external `RegFactsCert`
    (zero `computeRegFacts` required). -/
structure CursorObligationsCert (rf : LowerRegFacts.RegFactsCert) (priv : Input → Ptr → Prop)
    (ctx : LowerCtx) (x : Input) : Prop where
  scratch : ReachableScratchAt priv ctx x
  access : ∀ s, MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s →
    BoundaryLoadsOutsidePrivate ctx { x with privateRegion := priv x } s
  frontier : ReachableFrontierCertAt rf ctx x
  clock : ReachableDisplacedClockAt priv ctx x
  privSub : ∀ a, priv x a → backendPrivate a ∧ a.toNat < ACC_MEM_LO.toNat
/-- All five cursor-side runtime obligations bundled for `LowerABIEndToEnd` and consumer kits. -/
structure CursorObligations (priv : Input → Ptr → Prop) (ctx : LowerCtx) (x : Input) : Prop where
  scratch : ReachableScratchAt priv ctx x
  access : ∀ s, MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s →
    BoundaryLoadsOutsidePrivate ctx { x with privateRegion := priv x } s
  frontier : Cursor.ReachableFrontierAt ctx x
  clock : ReachableDisplacedClockAt priv ctx x
  privSub : ∀ a, priv x a → backendPrivate a ∧ a.toNat < ACC_MEM_LO.toNat
theorem siteNodeConsistencyWith_sound {rf : LowerRegFacts.RegFactsCert} {ctx : LowerCtx}
    (h : checkSiteNodeConsistencyWith rf ctx = true) :
    ∀ (nid : Nat) n, ctx.cert.nodes[nid]? = some n → ∀ n2 ∈ ctx.cert.nodes.toList, n2.srcCode = n.srcCode →
      (∃ s2 d2, nodeSiteWithFacts? (LowerRegFacts.atLoc ctx.target rf n2.irLoc) ctx n2 = some s2 ∧
        n2.callDepth? = some d2 ∧ checkStackAllocNodeCert rf ctx n2 = true) →
      ∃ s1 d1, nodeSiteWithFacts? (LowerRegFacts.atLoc ctx.target rf n.irLoc) ctx n = some s1 ∧
        n.callDepth? = some d1 ∧ checkStackAllocNodeCert rf ctx n = true := by
  intro nid n hn n2 hn2 hCode ⟨s2, d2, hS2, hD2, hC2⟩
  have hMem1 := (Array.getElem?_eq_some_iff.mp hn).2 ▸ Array.getElem_mem_toList (Array.getElem?_eq_some_iff.mp hn).1
  have hPair := List.all_eq_true.mp (List.all_eq_true.mp h n hMem1) n2 hn2
  simp only [hCode.symm, bne_self_eq_false, hS2, hD2, hC2, Option.isSome_some, Bool.and_true,
    Bool.not_true, Bool.false_or, Bool.and_eq_true] at hPair
  obtain ⟨⟨hS1, hD1⟩, hC1⟩ := hPair
  exact ⟨_, _, (Option.isSome_iff_exists.mp hS1).choose_spec, (Option.isSome_iff_exists.mp hD1).choose_spec, hC1⟩
/-- Syntactic check that a cursor-scratch certificate has zero `rawStackAlloc` sites and
    zero displaced-clock sites (true for alloc-free programs such as `Percolator.Matcher`). -/
def checkNoAllocOrClockWith (rf : LowerRegFacts.RegFactsCert) (ctx : LowerCtx) : Bool :=
  ctx.cert.nodes.toList.all fun n =>
    (nodeSiteWithFacts? (LowerRegFacts.atLoc ctx.target rf n.irLoc) ctx n).isNone &&
      (displacedClockOff? ctx n).isNone

/-- Alloc-free & clock-free external-facts cursor replay discharge: discharges ALL five
    `CursorObligationsCert` obligations WITHOUT requiring `MonoTrackable` or `SrcBumpReady`! -/
theorem cursorConditions_of_replay_cert_noAlloc {rf : LowerRegFacts.RegFactsCert}
    {b : CursorReplayBundle} {ctx : LowerCtx} {x : Input}
    (hBundle : checkCursorReplayBundleWith rf b ctx = true)
    (hNoAC : checkNoAllocOrClockWith rf ctx = true)
    (hNoStackL : b.loads.allowedStackLoadNodes = [])
    (hNoStackS : b.loads.allowedStackShaNodes = [])
    (hSpLo : STACK_MEM_LO.toNat + b.frame.maxFrameBytes ≤ x.initStackSp.toNat)
    (hSpHi : x.initStackSp.toNat + 4096 * b.frame.maxDepth ≤ STACK_MEM_HI.toNat)
    (hAcc : checkNoPrivate ctx = false → ∀ s,
      MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s →
      BoundaryAddrsInAccountMem b.loads ctx x s)
    (hExtra : checkNoPrivate ctx = false → ∀ s,
      MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s →
      ExtraSyscallSafe b.loads (lowerPrivate ctx x) s) :
    CursorObligationsCert rf (lowerPrivate ctx) ctx x := by
  simp only [checkCursorReplayBundleWith, Bool.and_eq_true] at hBundle
  obtain ⟨⟨⟨⟨⟨⟨⟨hLay, hDepths⟩, _⟩, _⟩, _⟩, _⟩, hBnd⟩, _⟩ := hBundle
  have hEmpty : ∀ n ∈ ctx.cert.nodes.toList,
      nodeSiteWithFacts? (LowerRegFacts.atLoc ctx.target rf n.irLoc) ctx n = none ∧
      displacedClockOff? ctx n = none := by
    simpa only [checkNoAllocOrClockWith, List.all_eq_true, Bool.and_eq_true,
      Option.isNone_iff_eq_none] using hNoAC
  have hNoClock : ∀ n ∈ ctx.cert.nodes.toList, ∀ off, displacedClockOff? ctx n ≠ some off :=
    fun n hn _ => by simp only [(hEmpty n hn).2, ne_eq, reduceCtorEq, not_false_eq_true]
  have hObs := lowerPrivate_sub_observation (x := x) hLay hDepths hSpLo hSpHi
    (fun _ ⟨n, hn, _, _, _, off, _⟩ => (hNoClock n hn _ off).elim)
    (fun _ ⟨_, _, _, _, n, _, _, hn, _, off, _⟩ => (hNoClock n hn _ off).elim)
  refine ⟨reachableScratchAt_of_layout hLay hDepths x, ?_, ?_, ?_,
    fun a ha => ⟨hObs.2.1 a ha, hObs.2.2.1 a ha⟩⟩
  · exact boundaryAccess_of_scratch hBnd hObs.2.2.2
      (fun _ _ _ _ hAl => by
        rcases hAl with hL | hS
        · simp [hNoStackL] at hL
        · simp [hNoStackS] at hS)
      hAcc hExtra
  · intro _ _ _ _ _ _ _ n hn _ site hSite _ _ _
    rw [(hEmpty n hn).1] at hSite
    cases hSite
  · intro _ _ _ _ _ _ _ n hn _ _ _ off
    exact (hNoClock n hn _ off).elim

/-- External-facts cursor replay discharge (`cursorConditions_of_replay_cert`): discharges all five
    cursor-side obligations using an externally supplied `RegFactsCert` (zero `computeRegFacts`). -/
theorem cursorConditions_of_replay_cert {rf : LowerRegFacts.RegFactsCert}
    {b : CursorReplayBundle} {ctx : LowerCtx} {x : Input}
    (hBundle : checkCursorReplayBundleWith rf b ctx = true)
    (hSpLo : STACK_MEM_LO.toNat + b.frame.maxFrameBytes ≤ x.initStackSp.toNat)
    (hSpHi : x.initStackSp.toNat + 4096 * b.frame.maxDepth ≤ STACK_MEM_HI.toNat)
    (hSpAlign : x.initStackSp.toNat % 8 = 0) (hTrack : MonoTrackable ctx x)
    (hBump : ∀ s, MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s → SrcBumpReady b.clock x s)
    (hAcc : checkNoPrivate ctx = false → ∀ s,
      MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s →
      BoundaryAddrsInAccountMem b.loads ctx x s)
    (hExtra : checkNoPrivate ctx = false → ∀ s,
      MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s →
      ExtraSyscallSafe b.loads (lowerPrivate ctx x) s) :
    CursorObligationsCert rf (lowerPrivate ctx) ctx x := by
  simp only [checkCursorReplayBundleWith, Bool.and_eq_true] at hBundle
  obtain ⟨⟨⟨⟨⟨⟨⟨hLay, hDepths⟩, hAlloc⟩, hNoAlias⟩, hSiteC⟩, hClock⟩, hBnd⟩, hDisjOr⟩ := hBundle
  have hObs := lowerPrivate_sub_observation_of_clock hLay hDepths hClock hSpLo hSpHi hBump
  have hStackVis : ∀ s, MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s →
      ∀ n ∈ ctx.cert.nodes.toList,
        (b.loads.allowedStackLoadNodes.contains n.id = true ∨
          b.loads.allowedStackShaNodes.contains n.id = true) →
      ∀ p nB, BytesInLiveStackAlloc ctx x s p nB →
        p.toNat + nB ≤ 2 ^ 64 ∧ ∀ i < nB, ¬ lowerPrivate ctx x (p + UInt64.ofNat i) := by
    intro s _ n _ hAllowed p nB hLive
    rcases Bool.or_eq_true _ _ |>.mp hDisjOr with hEmpty | hDisj
    · simp only [Bool.and_eq_true, List.isEmpty_iff] at hEmpty
      rcases hAllowed with hL | hS
      · rw [hEmpty.1] at hL
        cases hL
      · rw [hEmpty.2] at hS
        cases hS
    · exact liveStackAlloc_outside_lowerPrivate_with hLay hDepths hAlloc hClock hDisj hSpLo hSpHi
        hTrack hBump hLive
  exact ⟨reachableScratchAt_of_layout hLay hDepths x,
    boundaryAccess_of_scratch hBnd
      (lowerPrivate_sub_observation_of_clock hLay hDepths hClock hSpLo hSpHi hBump).2.2.2 hStackVis hAcc hExtra,
    reachableFrontierCertAt_of_nodeFrontier hAlloc hNoAlias hTrack (siteNodeConsistencyWith_sound hSiteC),
    reachable_clock hClock hSpLo hSpHi hSpAlign hBump, fun a ha => ⟨hObs.2.1 a ha, hObs.2.2.1 a ha⟩⟩
/-- `cursorConditions_of_replay`: discharges ALL five cursor-side runtime
    obligations into compiler-scratch `lowerPrivate ctx` (excluding user `rawStackAlloc` buffers). -/
theorem cursorConditions_of_replay {b : CursorReplayBundle} {ctx : LowerCtx} {x : Input}
    (hBundle : checkCursorReplayBundle b ctx = true)
    (hSpLo : STACK_MEM_LO.toNat + b.frame.maxFrameBytes ≤ x.initStackSp.toNat)
    (hSpHi : x.initStackSp.toNat + 4096 * b.frame.maxDepth ≤ STACK_MEM_HI.toNat)
    (hSpAlign : x.initStackSp.toNat % 8 = 0) (hTrack : MonoTrackable ctx x)
    (hBump : ∀ s, MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s → SrcBumpReady b.clock x s)
    (hAcc : checkNoPrivate ctx = false → ∀ s,
      MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s →
      BoundaryAddrsInAccountMem b.loads ctx x s)
    (hExtra : checkNoPrivate ctx = false → ∀ s,
      MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s →
      ExtraSyscallSafe b.loads (lowerPrivate ctx x) s) :
    CursorObligations (lowerPrivate ctx) ctx x :=
  let h := cursorConditions_of_replay_cert hBundle hSpLo hSpHi hSpAlign hTrack hBump hAcc hExtra
  ⟨h.scratch, h.access, h.frontier, h.clock, h.privSub⟩
/-- Lift `CursorObligationsCert` directly into `LowerProgramReplay.cursor_sound_checked`
    (zero `computeRegFacts` or `computeNarrowFacts` equations required). -/
theorem lowerRefinesCursorAt_of_replay_cert (r : LowerProgramReplay .cursorScratch)
    {x : Input} (hObs : CursorObligationsCert r.regFacts.cert (lowerPrivate r.ctx) r.ctx x) :
    LowerRefinesCursorAt (lowerPrivate r.ctx) r.monoProg r.rodata r.target x :=
  r.cursor_sound_checked (lowerPrivate r.ctx) x hObs.scratch hObs.access hObs.frontier hObs.clock
/-- Lift `CursorObligations` directly into `LowerProgramReplay.cursor_sound`. -/
theorem lowerRefinesCursorAt_of_replay (r : LowerProgramReplay .cursorScratch)
    (hRf : r.regFacts.cert = LowerRegFacts.computeRegFacts r.target)
    (hNf : r.narrowFacts.cert = LowerNarrowMask.computeNarrowFacts r.target)
    {x : Input} (hObs : CursorObligations (lowerPrivate r.ctx) r.ctx x) :
    LowerRefinesCursorAt (lowerPrivate r.ctx) r.monoProg r.rodata r.target x :=
  r.cursor_sound hRf hNf (lowerPrivate r.ctx) x hObs.scratch hObs.access hObs.frontier hObs.clock
/-- Discharge `CertifiedProgramAuto.CursorScratchRuntimeObligations` from `CursorObligations`. -/
theorem cursorScratchRuntimeObligations_of_replay {env entry opts sz hex}
    {art : StrictElfArtifact env entry opts sz hex} {dispatch : Ptr → SolanaM Unit}
    {x : Input} {s : SvmState} (hCS : art.evidence.cursorScratch = true)
    (hCorr : EntrypointSemantics.SourceCorrespondence dispatch art.evidence.monoProg art.evidence.rodata)
    (hObs : CursorObligations
      (lowerPrivate ⟨art.evidence.monoProg, art.evidence.rodata, art.result.rawProg, art.evidence.lowerCert⟩)
      ⟨art.evidence.monoProg, art.evidence.rodata, art.result.rawProg, art.evidence.lowerCert⟩ (abiObservationInput x))
    (hAdm : RuntimeAdmissibility art.result.optProg art.result.entryCert art.result.helperCerts x)
    (hRep : EntrypointSemantics.InputRep x s) :
    CursorScratchRuntimeObligations art dispatch
      (lowerPrivate ⟨art.evidence.monoProg, art.evidence.rodata, art.result.rawProg, art.evidence.lowerCert⟩) x s :=
  ⟨hCS, hCorr, hObs.scratch, hObs.access, hObs.frontier, hObs.clock,
    fun a ha => Or.inl (hObs.privSub a ha).1.2, hAdm, hRep⟩
/-- Discharge `CheckedProgramAuto.CheckedCursorRuntimeObligations` from `CursorObligations`. -/
theorem checkedCursorRuntimeObligations_of_replay {sz hex} {art : CheckedArtifact sz hex}
    {dispatch : Ptr → SolanaM Unit}
    {x : Input} {s : SvmState} (hCS : art.evidence.cursorScratch = true)
    (hCorr : EntrypointSemantics.SourceCorrespondence dispatch art.evidence.monoProg art.evidence.rodata)
    (hObs : CursorObligations
      (lowerPrivate ⟨art.evidence.monoProg, art.evidence.rodata, art.result.rawProg, art.evidence.lowerCert⟩)
      ⟨art.evidence.monoProg, art.evidence.rodata, art.result.rawProg, art.evidence.lowerCert⟩ (abiObservationInput x))
    (hAdm : RuntimeAdmissibility art.result.optProg art.result.entryCert art.result.helperCerts x)
    (hRep : EntrypointSemantics.InputRep x s) :
    CheckedCursorRuntimeObligations art dispatch
      (lowerPrivate ⟨art.evidence.monoProg, art.evidence.rodata, art.result.rawProg, art.evidence.lowerCert⟩) x s :=
  ⟨hCS, hCorr, hObs.scratch, hObs.access, hObs.frontier, hObs.clock,
    fun a ha => Or.inl (hObs.privSub a ha).1.2, hAdm, hRep⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerReachEndToEnd."
end LeanSVM.Compiler.LowerReachEndToEnd
