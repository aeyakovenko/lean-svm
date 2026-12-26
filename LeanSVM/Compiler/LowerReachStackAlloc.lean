/- LeanSVM.Compiler.LowerReachStackAlloc — soundness of `checkStackAllocScratchDisjoint`:
   live `rawStackAlloc` buffers stay outside compiler scratch `lowerPrivate`. -/
import LeanSVM.Compiler.LowerReachBoundary
import LeanSVM.Compiler.LowerReachAlloc
import LeanSVM.Compiler.LowerReachClock
set_option autoImplicit false
namespace LeanSVM.Compiler.LowerReachEndToEnd
open LeanSVM Verify Compiler CompileProofs Proofs LowerObservation LowerProofs LowerSource LowerSemantics
open LowerCertificate LowerHelperABI LowerScratchObs LowerStackAlloc LowerABIEndToEnd LowerCursorDisplaced
open ProgramRefinement ProgramMachine CertifiedAdmissibility RuntimeFrameSafety LowerReachSafety
open LowerReachAlloc LowerReachClock LowerProgramReplay
attribute [local instance] LowerValue.instDecidableEqMonoCode


/-! ### Live Stack-Allocation Disjointness -/
private theorem monoStepStar_total {m ro} : ∀ {s₀ s₁ s₂ : MonoState},
    MonoStepStar m ro s₀ s₁ → MonoStepStar m ro s₀ s₂ →
    MonoStepStar m ro s₁ s₂ ∨ MonoStepStar m ro s₂ s₁
  | _, _, _, .refl _, h2 => Or.inl h2
  | _, _, _, h1, .refl _ => Or.inr h1
  | _, _, _, .step h1 r1, .step h2 r2 => by
    have hEq := monoStep_deterministic h1 h2
    subst hEq
    exact monoStepStar_total r1 r2
private theorem checkDisjoint_node {acert : AllocFrontierCert} {ccert : ClockLayoutCert}
    {ctx : LowerCtx} (hDisj : checkStackAllocScratchDisjoint acert ccert ctx = true)
    {i : Nat} {n : LowerNode} {nf : NodeFrontier}
    (hn : ctx.cert.nodes[i]? = some n) (hnf : acert.nodes[i]? = some nf) :
    (findDecl ctx.source `LeanSVM.rawStackAlloc = none) ∧
    (∀ dst fn args body, n.srcCode = .letBind dst (.app fn args) body → fn = `LeanSVM.rawStackAlloc →
      ∃ a0 rest w, args = a0 :: rest ∧ allocArgU64? acert i args = some w ∧
        nodeDeltaHiDist nf.delta + (sourceAlign8 w).toNat ≤ ccert.maxSrcBump ∧
        (if (displacedClockOff? ctx n).isSome then w = 40
         else (∀ nC ∈ ctx.cert.nodes.toList, (displacedClockOff? ctx nC).isSome → n.srcCode ≠ nC.srcCode) ∧
           ∀ nS ∈ ctx.cert.nodes.toList, ∀ sp ∈ abiNodeSpans ctx nS ++ clockNodeSpans ctx nS,
             nodeDeltaHiDist nf.delta + (sourceAlign8 w).toNat ≤ sp.2 ∨
               sp.1 ≤ nodeDeltaHiDist nf.delta)) ∧
    ((displacedClockOff? ctx n).isSome →
      ∃ dst args body, n.srcCode = .letBind dst (.app `LeanSVM.rawStackAlloc args) body ∧
        allocArgU64? acert i args = some 40) := by
  unfold checkStackAllocScratchDisjoint at hDisj
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, beq_iff_eq, List.all_eq_true,
    List.mem_range] at hDisj
  obtain ⟨⟨hNoDecl, _⟩, hAll⟩ := hDisj
  have hi := hAll i (Array.getElem?_eq_some_iff.mp hn).1
  simp only [hn, hnf] at hi
  refine ⟨hNoDecl, fun dst fn args body hCode hFn => ?_, fun hClk => ?_⟩
  · rw [hCode, hFn] at hi
    simp only [↓reduceIte] at hi
    cases hArg : allocArgU64? acert i args with
    | none => simp [hArg] at hi
    | some w =>
      simp only [hArg, Bool.and_eq_true, decide_eq_true_eq] at hi
      rcases args with _ | ⟨a0, rest⟩
      · cases hArg
      · refine ⟨a0, rest, w, rfl, rfl, hi.1, ?_⟩
        cases hIs : (displacedClockOff? ctx n).isSome with
        | true =>
          simp only [hIs, ↓reduceIte] at hi
          exact of_decide_eq_true hi.2
        | false =>
          simp only [hIs, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
            List.all_eq_true] at hi
          refine ⟨fun nC hnC hClkC hEq => ?_, fun nS hnS sp hSp => ?_⟩
          · have hC := hi.2.1 nC hnC
            rw [hClkC, Bool.not_true, Bool.false_or, ← hFn, ← hCode, hEq, bne_self_eq_false] at hC
            cases hC
          · exact of_decide_eq_true (hi.2.2 nS hnS sp hSp)
  · cases hC : n.srcCode with
    | letBind dst rhs body =>
      cases rhs with
      | app fn args =>
        by_cases hFn : fn = `LeanSVM.rawStackAlloc
        · subst hFn
          simp only [hC, ↓reduceIte] at hi
          cases hArg : allocArgU64? acert i args with
          | none => simp [hArg] at hi
          | some w =>
            simp only [hArg, hClk, ↓reduceIte, Bool.and_eq_true] at hi
            exact ⟨dst, args, body, rfl, hArg.trans (congrArg some (of_decide_eq_true hi.2))⟩
        · simp only [hC, hClk, Bool.not_true] at hi
          split at hi
          · next hEq => exact absurd hEq hFn
          · cases hi
      | _ =>
        simp only [hC, hClk, Bool.not_true] at hi
        cases hi
    | _ =>
      simp only [hC, hClk, Bool.not_true] at hi
      cases hi
private theorem checkAllocFrontierWith_nodes_size {rf : LowerRegFacts.RegFactsCert}
    {layout : FrameLayoutCert} {acert : AllocFrontierCert}
    {ctx : LowerCtx} (h : checkAllocFrontierWith rf layout acert ctx = true) :
    acert.nodes.size = ctx.cert.nodes.size := by
  unfold checkAllocFrontierWith checkFrontierHead at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1
private theorem step_rawStackAlloc_sp {ctx : LowerCtx} {dst : MonoVar} {sizeAtom : MonoAtom} {w : UInt64}
    {rest : List MonoAtom} {body : MonoCode} {env : MonoEnv} {k : List MonoFrame}
    {mc : MonoMach} {s1 : MonoState} {c1 : MonoCode} {e1 : MonoEnv} {k1 : List MonoFrame}
    {mc1 : MonoMach} (hNoDecl : findDecl ctx.source `LeanSVM.rawStackAlloc = none)
    (hSize : evalAtom env sizeAtom = some (.scalar w))
    (hStep : MonoStep ctx.source ctx.rodata
      (.running (.letBind dst (.app `LeanSVM.rawStackAlloc (sizeAtom :: rest)) body) env k mc) s1)
    (hs1 : s1 = .running c1 e1 k1 mc1) :
    mc1.host.stackSp = mc.host.stackSp - sourceAlign8 w := by
  subst hs1
  cases hStep with
  | letVal hRhs =>
    simp only [evalRhs, hNoDecl, evalAtoms, hSize, Bind.bind, Option.bind] at hRhs
    cases hEv : evalAtoms env rest with
    | none => simp [hEv] at hRhs
    | some xs =>
      simp only [hEv, Pure.pure] at hRhs
      exact evalPrim_rawStackAlloc_sp hRhs
  | letCall hRhs =>
    obtain ⟨d, hd, _⟩ := evalRhs_call_decl hRhs
    rw [hNoDecl] at hd
    cases hd
private theorem monoStepStar_running_pred {m ro} : ∀ {s1 s2 : MonoState} {c e k mc},
    MonoStep m ro s1 s2 → MonoStepStar m ro s2 (.running c e k mc) →
    ∃ c' e' k' mc', s2 = .running c' e' k' mc'
  | _, _, c, e, k, mc, _, .refl _ => ⟨c, e, k, mc, rfl⟩
  | _, .running c' e' k' mc', _, _, _, _, _, .step _ _ => ⟨c', e', k', mc', rfl⟩
  | _, .halted _, _, _, _, _, _, .step h _ => by cases h
  | _, .trapped, _, _, _, _, _, .step h _ => by cases h
/-- A displaced-clock allocation moves the source cursor by 40 bytes, whether its size is a
    literal or a variable bound to `40`. -/
private theorem step_clockAlloc_sp {rf : LowerRegFacts.RegFactsCert}
    {fcert : FrameLayoutCert} {acert : AllocFrontierCert}
    {ccert : ClockLayoutCert} {ctx : LowerCtx} {x : Input}
    (hAlloc : checkAllocFrontierWith rf fcert acert ctx = true)
    (hDisj : checkStackAllocScratchDisjoint acert ccert ctx = true) (hTrack : MonoTrackable ctx x)
    {nc : LowerNode} (hnc : nc ∈ ctx.cert.nodes.toList) (hClk : (displacedClockOff? ctx nc).isSome)
    {env : MonoEnv} {k : List MonoFrame} {mc : MonoMach}
    (hs : MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) (.running nc.srcCode env k mc))
    {c1 : MonoCode} {e1 : MonoEnv} {k1 : List MonoFrame} {mc1 : MonoMach}
    (hStep : MonoStep ctx.source ctx.rodata (.running nc.srcCode env k mc) (.running c1 e1 k1 mc1)) :
    mc1.host.stackSp = mc.host.stackSp - sourceAlign8 40 := by
  obtain ⟨i, hiLt, hiEq⟩ := List.mem_iff_getElem.mp hnc
  have hnGet : ctx.cert.nodes[i]? = some nc := Array.getElem?_eq_getElem hiLt ▸ congrArg some hiEq
  have hnfGet : acert.nodes[i]? = some (acert.nodes[i]'((checkAllocFrontierWith_nodes_size hAlloc) ▸ hiLt)) :=
    Array.getElem?_eq_getElem _
  obtain ⟨_, _, hShape⟩ := checkDisjoint_node hDisj hnGet hnfGet
  obtain ⟨dst, args, body, hCode, _⟩ := hShape hClk
  obtain ⟨nid, rk, hNode⟩ := hTrack _ _ _ _ hs
  obtain ⟨n, nf, hn, hCodeN, hnf, _⟩ := reachable_frontier_delta_with hAlloc hNode rfl
  have hEnvC := reachable_frontier_constU64_with hAlloc hNode rfl
  obtain ⟨hNoDecl, hChk, _⟩ := checkDisjoint_node hDisj hn hnf
  obtain ⟨a0, rest, w, hArgs, hArgW, _, hKind⟩ :=
    hChk dst `LeanSVM.rawStackAlloc args body (hCodeN.trans hCode) rfl
  have hW : w = 40 := by
    cases hIs : (displacedClockOff? ctx n).isSome with
    | true => simpa only [hIs, ↓reduceIte] using hKind
    | false =>
      simp only [hIs, Bool.false_eq_true, ↓reduceIte] at hKind
      exact absurd hCodeN (hKind.1 nc hnc hClk)
  subst hArgs
  subst hW
  rw [hCode] at hStep
  exact step_rawStackAlloc_sp hNoDecl (allocArgU64_evalAtom hEnvC hArgW) hStep rfl
private theorem monoStepStar_sp_le {rf : LowerRegFacts.RegFactsCert}
    {fcert : FrameLayoutCert} {acert : AllocFrontierCert}
    {ccert : ClockLayoutCert} {ctx : LowerCtx} {x : Input}
    (hClock : checkClockLayout fcert ccert ctx = true)
    (hAlloc : checkAllocFrontierWith rf fcert acert ctx = true)
    (hDisj : checkStackAllocScratchDisjoint acert ccert ctx = true)
    (hSpLo : STACK_MEM_LO.toNat + fcert.maxFrameBytes ≤ x.initStackSp.toNat)
    (hTrack : MonoTrackable ctx x)
    (hBump : ∀ s, MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s → SrcBumpReady ccert x s) :
    ∀ {s1 s2 : MonoState}, MonoStepStar ctx.source ctx.rodata s1 s2 →
      MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s1 →
      ∀ {c1 e1 k1 mc1 c2 e2 k2 mc2},
        s1 = .running c1 e1 k1 mc1 → s2 = .running c2 e2 k2 mc2 → mc2.host.stackSp.toNat ≤ mc1.host.stackSp.toNat := by
  intro s1 s2 h12
  induction h12 with
  | refl =>
    intro _ _ _ _ _ _ _ _ _ h1 h2
    cases h1.symm.trans h2
    exact Nat.le_refl _
  | step hStep hRest ih =>
    intro hs1 c1 e1 k1 mc1 c2 e2 k2 mc2 h1 h2
    subst h1
    subst h2
    obtain ⟨cm, em, km, mcm, rfl⟩ := monoStepStar_running_pred hStep hRest
    have hIH := ih (monoStepStar_trans hs1 (.step hStep (.refl _))) rfl rfl
    have hLe : mcm.host.stackSp.toNat ≤ mc1.host.stackSp.toNat := by
      cases hStep with
      | jpDef | jmp _ | casesTake _ | retFrame _ | letCall _ => exact Nat.le_refl _
      | letVal hRhs =>
        rename_i dst rhs _
        by_cases hAllocRhs : ∃ args, rhs = .app `LeanSVM.rawStackAlloc args
        · obtain ⟨args, rfl⟩ := hAllocRhs
          obtain ⟨nid, rk, hNode⟩ := hTrack _ _ _ _ hs1
          obtain ⟨n, nf, hn, hCode, hnf, _⟩ := reachable_frontier_delta_with hAlloc hNode rfl
          have hEnvC := reachable_frontier_constU64_with hAlloc hNode rfl
          obtain ⟨hNoDecl, hChk, _⟩ := checkDisjoint_node hDisj hn hnf
          obtain ⟨a0, rest, w, rfl, hArgW, hLoD, _⟩ := hChk dst `LeanSVM.rawStackAlloc args _ hCode rfl
          have hSpStep := step_rawStackAlloc_sp (dst := dst) (body := cm) (k := k1)
            (c1 := cm) (k1 := k1) (mc1 := mcm) hNoDecl (allocArgU64_evalAtom hEnvC hArgW) (.letVal hRhs) rfl
          have hBmp := (hBump _ hs1 _ _ _ _ rfl).1
          obtain ⟨_, hMaxF, _, _, hClk40, _⟩ := checkClockLayout_parts hClock
          have hClkP : ccert.maxSrcBump ≤ fcert.maxFrameBytes := by omega
          have hLo4096 : 4096 ≤ STACK_MEM_LO.toNat := by decide
          have hSub : (sourceAlign8 w).toNat ≤ mc1.host.stackSp.toNat := by omega
          rw [hSpStep, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hSub)]
          omega
        · rw [evalRhs_nonAlloc_sp (fun args hEq => hAllocRhs ⟨args, hEq⟩) hRhs]
          exact Nat.le_refl _
    exact Nat.le_trans hIH hLe
/-- Live non-displaced-clock `rawStackAlloc` byte spans are outside compiler-scratch `lowerPrivate`,
    parameterized by an external `RegFactsCert`. -/
theorem liveStackAlloc_outside_lowerPrivate_with {rf : LowerRegFacts.RegFactsCert}
    {fcert : FrameLayoutCert} {acert : AllocFrontierCert}
    {ccert : ClockLayoutCert} {ctx : LowerCtx} {x : Input} {ms : MonoState} {p : Ptr} {sz : Nat}
    (hLay : checkFrameLayout fcert ctx.target = true) (hD : checkCertCallDepths fcert ctx = true)
    (hAlloc : checkAllocFrontierWith rf fcert acert ctx = true) (hClock : checkClockLayout fcert ccert ctx = true)
    (hDisj : checkStackAllocScratchDisjoint acert ccert ctx = true)
    (hSpLo : STACK_MEM_LO.toNat + fcert.maxFrameBytes ≤ x.initStackSp.toNat)
    (hSpHi : x.initStackSp.toNat + 4096 * fcert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hTrack : MonoTrackable ctx x)
    (hBump : ∀ s, MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s → SrcBumpReady ccert x s)
    (hLive : BytesInLiveStackAlloc ctx x ms p sz) :
    p.toNat + sz ≤ 2 ^ 64 ∧ ∀ i < sz, ¬ lowerPrivate ctx x (p + UInt64.ofNat i) := by
  obtain ⟨nid, nAlloc, dst, sizeAtom, w, rest, body, env0, k0, mc0, s1, hnAlloc, hCodeAlloc, hSizeAtom,
    hNoClkAlloc, hs0, hs01, hs1m, hAlignLe, hPLo, hPHi⟩ := hLive
  obtain ⟨nid', rk', hr0⟩ := hTrack _ _ _ _ hs0
  obtain ⟨n', nf', hn', hCode', hnf', hSp0⟩ := reachable_frontier_delta_with hAlloc hr0 rfl
  have hEnv0 := reachable_frontier_constU64_with hAlloc hr0 rfl
  obtain ⟨hNoDecl, hChk', _⟩ := checkDisjoint_node hDisj hn' hnf'
  obtain ⟨a0', rest', w', hArgs', hArgW', hBumpD, hRest'⟩ := hChk' dst `LeanSVM.rawStackAlloc _ _
    (hCodeAlloc.symm.trans hCode'.symm).symm rfl
  obtain ⟨hA0Eq, _⟩ := List.cons.inj hArgs'
  have hEvW' : evalAtom env0 a0' = some (.scalar w') := allocArgU64_evalAtom hEnv0 (hArgs' ▸ hArgW')
  have hW : w' = w := by
    rw [← hA0Eq, hSizeAtom] at hEvW'
    cases hEvW'
    rfl
  subst w'
  have hNotClk' : (displacedClockOff? ctx n').isSome = false := by
    by_cases hIs : (displacedClockOff? ctx n').isSome
    · exfalso
      have hSz := checkAllocFrontierWith_nodes_size hAlloc
      have hLt := (Array.getElem?_eq_some_iff.mp hnAlloc).1
      have hAllocChk := (checkDisjoint_node hDisj hnAlloc
        (Array.getElem?_eq_getElem (hSz ▸ hLt))).2.1 dst _ _ _ hCodeAlloc rfl
      obtain ⟨_, _, _, _, _, _, hClkNo⟩ := hAllocChk
      simp only [hNoClkAlloc, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hClkNo
      have hn'Mem := (Array.getElem?_eq_some_iff.mp hn').2 ▸
        Array.getElem_mem_toList (Array.getElem?_eq_some_iff.mp hn').1
      exact hClkNo.1 n' hn'Mem hIs hCode'.symm
    · exact Bool.eq_false_iff.mpr hIs
  simp only [hNotClk', Bool.false_eq_true, ↓reduceIte] at hRest'
  have hBmp0 := hBump _ hs0 _ _ _ _ rfl
  obtain ⟨_, hMaxF, hMinSB, _, hSrcMaxF40, _⟩ := checkClockLayout_parts hClock
  have hSrcMaxF : ccert.maxSrcBump ≤ fcert.maxFrameBytes := by omega
  have hStackHiLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hMc0Dist : mc0.host.stackSp.toNat = x.initStackSp.toNat - nodeDeltaHiDist nf'.delta := by
    unfold nodeDeltaHiDist
    by_cases hZ : nf'.delta = 0
    · simp only [hZ, beq_self_eq_true, ↓reduceIte]
      rw [hSp0, hZ, UInt64.add_zero]
      omega
    · simp only [beq_false_of_ne hZ, Bool.false_eq_true, ↓reduceIte]
      have hLt : mc0.host.stackSp.toNat < x.initStackSp.toNat := by
        rcases Nat.lt_or_eq_of_le hBmp0.2.1 with h | hEq
        · exact h
        · exfalso
          have hSpEq : mc0.host.stackSp = x.initStackSp := UInt64.toNat_inj.mp hEq
          rw [hSp0] at hSpEq
          have hAddEq := congrArg UInt64.toNat hSpEq
          rw [UInt64.toNat_add] at hAddEq
          have hD0Nat : nf'.delta.toNat = 0 := by
            by_cases hNo : x.initStackSp.toNat + nf'.delta.toNat < 2 ^ 64
            · rw [Nat.mod_eq_of_lt hNo] at hAddEq
              omega
            · have hWrap : x.initStackSp.toNat + nf'.delta.toNat ≥ 2 ^ 64 := Nat.le_of_not_lt hNo
              have hModEq := Nat.mod_eq_sub_mod hWrap
              have hSubLt : x.initStackSp.toNat + nf'.delta.toNat - 2 ^ 64 < 2 ^ 64 := by
                have := x.initStackSp.toNat_lt
                have := nf'.delta.toNat_lt
                omega
              rw [hModEq, Nat.mod_eq_of_lt hSubLt] at hAddEq
              have := nf'.delta.toNat_lt
              omega
          exact hZ (UInt64.toNat_inj.mp hD0Nat)
      have hAddEq := congrArg UInt64.toNat hSp0
      rw [UInt64.toNat_add] at hAddEq
      by_cases hNo : x.initStackSp.toNat + nf'.delta.toNat < 2 ^ 64
      · have hM := Nat.mod_eq_of_lt hNo
        rw [hM] at hAddEq
        omega
      · have hWrap : x.initStackSp.toNat + nf'.delta.toNat ≥ 2 ^ 64 := Nat.le_of_not_lt hNo
        have hModEq := Nat.mod_eq_sub_mod hWrap
        have hSubLt : x.initStackSp.toNat + nf'.delta.toNat - 2 ^ 64 < 2 ^ 64 := by
          have := x.initStackSp.toNat_lt
          have := nf'.delta.toNat_lt
          omega
        rw [hModEq, Nat.mod_eq_of_lt hSubLt] at hAddEq
        omega
  have hSubMc0 : (mc0.host.stackSp - sourceAlign8 w).toNat = x.initStackSp.toNat -
      (nodeDeltaHiDist nf'.delta + (sourceAlign8 w).toNat) := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hAlignLe), hMc0Dist]
    omega
  refine ⟨by omega, fun i hi hLP => ?_⟩
  have hQToNat : (p + UInt64.ofNat i).toNat = p.toNat + i :=
    addr_add_toNat_bound (by omega) hi
  rcases hLP with hAbi | hIrClk | hSrcClk
  · rcases abiScratchPrivate_cases hLay hD hSpLo hSpHi hAbi with hGe |
        ⟨nS, hnS, call, m, off, hCDS, hCallS, hSiteS, hBufS, hOffS, hsLo, _, hQLo, hQHi⟩
    · omega
    · have hMemS : ((-off.toInt).toNat, (-off.toInt).toNat - 8) ∈ abiNodeSpans ctx nS := by
        unfold abiNodeSpans
        simp only [hCDS, beq_self_eq_true, ↓reduceIte, hCallS, hSiteS, hBufS]
        exact List.mem_map.mpr ⟨off, hOffS, rfl⟩
      have hD := hRest'.2 nS hnS _ (List.mem_append_left _ hMemS)
      omega
  · have hIrNodes := (clockNodes_bounds hClock).2.2
    rcases irClockPrivate_cases hMaxF hSpLo hSpHi hIrNodes hIrClk with hGe |
        ⟨nS, hnS, off, hCDS, hOffS, hcLo, _, hQLo, hQHi⟩
    · omega
    · have hMemS : ((-off.toInt).toNat, (-off.toInt).toNat - 40) ∈ clockNodeSpans ctx nS := by
        unfold clockNodeSpans
        simp only [hCDS, beq_self_eq_true, ↓reduceIte, hOffS]
        exact List.mem_singleton.mpr rfl
      have hD := hRest'.2 nS hnS _ (List.mem_append_right _ hMemS)
      omega
  · obtain ⟨code_c, env_c, k_c, mc_c, nc, off_c, hs_c, hn_c, hCode_c, hoff_c, hInSpan⟩ := hSrcClk
    have hNeCode : nc.srcCode ≠ nAlloc.srcCode := fun hEq => by
      have hIs : (displacedClockOff? ctx nc).isSome = true := by simp [hoff_c]
      exact hRest'.1 nc hn_c hIs (hCode'.trans hEq.symm)
    have hClkC : (displacedClockOff? ctx nc).isSome = true := by simp [hoff_c]
    have hsC : MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x)
        (.running nc.srcCode env_c k_c mc_c) := hCode_c ▸ hs_c
    rcases monoStepStar_total hs_c hs0 with hPre | hPost
    · cases hPre with
      | refl => exact absurd hCode_c hNeCode
      | step hSC hRest0 =>
        obtain ⟨cm, em, km, mc_c1, rfl⟩ := monoStepStar_running_pred hSC hRest0
        have hSpC1 := step_clockAlloc_sp hAlloc hDisj hTrack hn_c hClkC hsC (c1 := cm) (e1 := em) (k1 := km)
          (mc1 := mc_c1) (hCode_c ▸ hSC)
        have hLe0 := monoStepStar_sp_le hClock hAlloc hDisj hSpLo hTrack hBump hRest0
          (monoStepStar_trans hs_c (.step hSC (.refl _))) rfl rfl
        have hBmpC := (hBump _ hs_c _ _ _ _ rfl).1
        have hLo4096 : 4096 ≤ STACK_MEM_LO.toNat := by decide
        have hSA40 : sourceAlign8 40 = 40 := by decide
        have h40 : (40 : UInt64).toNat ≤ mc_c.host.stackSp.toNat := by
          have h40U : (40 : UInt64).toNat = 40 := rfl
          omega
        rw [hSA40] at hSpC1
        rw [hSpC1, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h40)] at hLe0
        have hInLo := hInSpan.1
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h40)] at hInLo
        have h40U : (40 : UInt64).toNat = 40 := rfl
        omega
    · cases hPost with
      | refl => exact absurd hCode_c hNeCode
      | step hSA hRestC =>
        obtain ⟨cm, em, km, mc1, rfl⟩ := monoStepStar_running_pred hSA hRestC
        have hSpA1 := step_rawStackAlloc_sp hNoDecl hSizeAtom (c1 := cm) (e1 := em) (k1 := km) (mc1 := mc1)
          (hCodeAlloc ▸ hSA) rfl
        have hLeC := monoStepStar_sp_le hClock hAlloc hDisj hSpLo hTrack hBump hRestC
          (monoStepStar_trans hs0 (.step hSA (.refl _))) rfl rfl
        rw [hSpA1, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hAlignLe)] at hLeC
        have hBmpC := (hBump _ hs_c _ _ _ _ rfl).1
        have hLo4096 : 4096 ≤ STACK_MEM_LO.toNat := by decide
        have h40 : (40 : UInt64).toNat ≤ mc_c.host.stackSp.toNat := by
          have h40U : (40 : UInt64).toNat = 40 := rfl
          omega
        have hInHi := hInSpan.2
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h40)] at hInHi
        have h40U : (40 : UInt64).toNat = 40 := rfl
        omega
/-- Backward-compatible `liveStackAlloc_outside_lowerPrivate` using `computeRegFacts`. -/
theorem liveStackAlloc_outside_lowerPrivate {fcert : FrameLayoutCert} {acert : AllocFrontierCert}
    {ccert : ClockLayoutCert} {ctx : LowerCtx} {x : Input} {ms : MonoState} {p : Ptr} {sz : Nat}
    (hLay : checkFrameLayout fcert ctx.target = true) (hD : checkCertCallDepths fcert ctx = true)
    (hAlloc : checkAllocFrontier fcert acert ctx = true) (hClock : checkClockLayout fcert ccert ctx = true)
    (hDisj : checkStackAllocScratchDisjoint acert ccert ctx = true)
    (hSpLo : STACK_MEM_LO.toNat + fcert.maxFrameBytes ≤ x.initStackSp.toNat)
    (hSpHi : x.initStackSp.toNat + 4096 * fcert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hTrack : MonoTrackable ctx x)
    (hBump : ∀ s, MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s → SrcBumpReady ccert x s)
    (hLive : BytesInLiveStackAlloc ctx x ms p sz) :
    p.toNat + sz ≤ 2 ^ 64 ∧ ∀ i < sz, ¬ lowerPrivate ctx x (p + UInt64.ofNat i) :=
  liveStackAlloc_outside_lowerPrivate_with hLay hD hAlloc hClock hDisj hSpLo hSpHi hTrack hBump hLive
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerReachEndToEnd."
end LeanSVM.Compiler.LowerReachEndToEnd
