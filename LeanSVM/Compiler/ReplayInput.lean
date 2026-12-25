/- Replay one input in the existing Mono semantics and transport its result to optimized IR. -/
import LeanSVM.Compiler.ReplayLayout
import LeanSVM.Compiler.ReplaySyscall
import LeanSVM.Compiler.CertifiedIR

set_option autoImplicit false
namespace LeanSVM.Compiler.ReplayInput
open LeanSVM LowerObservation LowerSource LowerSemantics LowerCertificate
open LowerReachSafety LowerScratchObs ProgramRefinement ExecutionContract

/-- Produce a legal step or stop. Traps are never accepted as completed evaluations. -/
private def advance (m : MonoProgram) (ro : MonoRodata) (s : MonoState) :
    Option {t // MonoStep m ro s t} :=
  match s with
  | .running (.letBind _ rhs _) env _ mc =>
    match h : evalRhs m ro env mc rhs with
    | .val .. => some ⟨_, .letVal h⟩
    | .call .. => some ⟨_, .letCall h⟩
    | .trap => none
  | .running (.jp ..) _ _ _ => some ⟨_, .jpDef⟩
  | .running (.jmp j args) env _ _ =>
    match h : jmpTarget env j args with
    | some (_, _) => some ⟨_, .jmp h⟩
    | none => none
  | .running (.cases v alts other) env _ _ =>
    match h : casesTarget env v alts other with
    | some (_, _) => some ⟨_, .casesTake h⟩
    | none => none
  | .running (.ret v) env [] _ =>
    match h : (env.vars v).bind entryCode with
    | some _ => some ⟨_, .retTop h⟩
    | none => none
  | .running (.ret v) env (.call .. :: _) _ =>
    match h : env.vars v with
    | some _ => some ⟨_, .retFrame h⟩
    | none => none
  | _ => none

open LeanSVM.Verify LowerCursorDisplaced LowerStackAlloc LowerHelperABI LowerABIEndToEnd RuntimeFrameSafety
attribute [local instance] LowerValue.instDecidableEqMonoCode

/-- Collect the exact reserved ABI bytes once, before running the input. -/
private def reserved (ctx : LowerCtx) (x : Input) : Std.HashSet Ptr :=
  Std.HashSet.ofList <| ctx.cert.nodes.toList.flatMap fun n =>
    match callSyntax? ctx n, siteMode? ctx n, n.callDepth? with
    | some c, some m, some d =>
      if bufferSafe ctx n c m then
        (reservedOffsets c m).flatMap fun off => (List.range 8).map fun i =>
          x.initStackSp + UInt64.ofNat (4096 * d) + Proofs.signExt16 off + UInt64.ofNat i
      else []
    | _, _, _ => []

private theorem reserved_mem {ctx x a} (h : abiScratchPrivate ctx x a) : a ∈ reserved ctx x := by
  obtain ⟨n, hn, d, call, m, off, hc, hm, hb, hd, hoff, i, hi, rfl⟩ := h
  simp only [reserved, Std.HashSet.mem_ofList, List.contains_iff_mem, List.mem_flatMap]
  refine ⟨n, hn, ?_⟩
  simp only [hc, hm, hb, hd, ↓reduceIte, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨off, hoff, i, hi, rfl⟩

/-- Fallback for repeated code. A hardware frame deeper than the whole source
    continuation is unreachable. Inlining can make the reverse inequality strict. -/
private def inFrame (ctx : LowerCtx) (x : Input) (rf : LowerRegFacts.RegFactsCert)
    (eligible : Thunk Bool) : MonoState → Bool
  | .running code _ k mc =>
    eligible.get && ctx.cert.nodes.toList.all fun n =>
      n.srcCode != code || (checkAllocABICert rf ctx n &&
        match nodeSiteWithFacts? (LowerRegFacts.atLoc ctx.target rf n.irLoc) ctx n, n.callDepth? with
        | some site, some d => decide (k.length < d) ||
          mc.host.stackSp == x.initStackSp + UInt64.ofNat (4096 * d) + Proofs.signExt16 site.off +
            UInt64.ofNat (align8 site.bytes)
        | _, _ => false)
  | _ => false

private def eligible (ctx : LowerCtx) (rf : LowerRegFacts.RegFactsCert) : Thunk Bool :=
  Thunk.mk fun _ => checkScratchFrames rf (LowerNarrowMask.computeNarrowFacts ctx.target) ctx

private theorem inFrame_sound {ctx x s}
    (ok : inFrame ctx x (LowerRegFacts.computeRegFacts ctx.target)
      (eligible ctx (LowerRegFacts.computeRegFacts ctx.target)) s = true) : ReplayFrontier ctx x s := by
  cases s with
  | running code env k mc =>
    obtain ⟨gate, all⟩ := Bool.and_eq_true _ _ |>.mp ok
    refine Or.inr ⟨gate, ?_, ?_⟩
    · intro code' env' k' mc' eq n hn hc
      cases eq
      have h := List.all_eq_true.mp all n hn
      simp only [hc, bne_self_eq_false, Bool.false_or, Bool.and_eq_true] at h
      exact h.1
    · intro code' env' k' mc' eq n hn hc site alloc d hd _ depth
      cases eq
      have h := List.all_eq_true.mp all n hn
      simp only [hc, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, alloc, hd,
        decide_eq_false (Nat.not_lt.mpr depth), beq_iff_eq] at h
      exact h.2
  | _ => cases ok

private structure Sites where
  alloc : List (MonoCode × Ptr)
  clocks : List (MonoCode × Ptr)
  nodes : List LowerNode
  frame : MonoState → Bool

/-- Use the same allocation guard as the simulation. A displaced clock has its own
    checked transition and need not use the same source and destination pointer. -/
private def sites (ctx : LowerCtx) (x : Input) : Sites :=
  let rf := LowerRegFacts.computeRegFacts ctx.target
  let nodes := ctx.cert.nodes.toList
  let alloc := nodes.filterMap fun n =>
    if checkStackAllocNodeCert rf ctx n then
      match nodeSiteWithFacts? (LowerRegFacts.atLoc ctx.target rf n.irLoc) ctx n, n.callDepth? with
      | some site, some d =>
        let ptr := x.initStackSp + UInt64.ofNat (4096 * d) + Proofs.signExt16 site.off
        some (n.srcCode, ptr + UInt64.ofNat (align8 site.bytes))
      | _, _ => none
    else none
  let clocks := nodes.filterMap fun n =>
    match displacedClockOff? ctx n, n.callDepth? with
    | some off, some d => some (n.srcCode, x.initStackSp + UInt64.ofNat (4096 * d) + Proofs.signExt16 off)
    | _, _ => none
  ⟨alloc, clocks, nodes, inFrame ctx x rf (eligible ctx rf)⟩

/-- Predict the scratch bytes of reached clock sites. The subsequent checked pass
    verifies both coverage and visibility, so this prediction is untrusted. -/
private def clockSlots (ctx : LowerCtx) (clocks : List (MonoCode × Ptr)) :
    Nat → MonoState → Std.HashSet Ptr → Std.HashSet Ptr
  | fuel+1, .running code env k mc, slots =>
    let slots' := clocks.foldl (fun acc pt =>
      if pt.1 != code then acc else
        (acc.insertMany (ReplaySyscall.writes "sol_get_clock_sysvar" pt.2)).insertMany
          (ReplaySyscall.writes "sol_get_clock_sysvar" (mc.host.stackSp - 40))) slots
    match advance ctx.source ctx.rodata (.running code env k mc) with
    | some next => clockSlots ctx clocks fuel next.val slots'
    | none => slots'
  | _, _, slots => slots

private def scratch (slots : Std.HashSet Ptr) (_ : Input) (a : Ptr) := a ∈ slots ∧ a < ACC_MEM_LO

private def frontier (slots : Std.HashSet Ptr) (points : Sites) : MonoState → Bool
  | s@(.running code _ _ mc) =>
    let clock := ReplaySyscall.check (fun a => slots.contains a && a < ACC_MEM_LO) "sol_get_clock_sysvar"
    ((points.alloc.all fun pt => pt.1 != code || pt.2 == mc.host.stackSp) || points.frame s) &&
    (points.clocks.all fun pt => pt.1 != code || (clock (mc.host.stackSp - 40) && clock pt.2))
  | _ => true

private theorem frontier_sound {ctx x s slots} (h : frontier slots (sites ctx x) s = true) :
    ReplayFrontier ctx x s ∧ DisplacedClockReady (scratch slots) ctx x s := by
  constructor
  · cases s with
    | halted | trapped =>
      left
      intro code env k mc eq
      cases eq
    | running code env k mc =>
      rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true _ _ |>.mp h).1 with global | localFrame
      · left
        intro code' env' k' mc' eq n hn hc site alloc d hd checked
        cases eq
        unfold checkStackAllocNode at checked
        unfold nodeSite? at alloc
        have mem : (code, x.initStackSp + UInt64.ofNat (4096 * d) + Proofs.signExt16 site.off +
            UInt64.ofNat (align8 site.bytes)) ∈ (sites ctx x).alloc :=
          List.mem_filterMap.mpr ⟨n, hn, by simp [checked, alloc, hd, hc]⟩
        symm
        simpa using List.all_eq_true.mp global _ mem
      · exact inFrame_sound localFrame
  · rintro code env k mc rfl n hn hc off d clock hd
    have mem : (code, x.initStackSp + UInt64.ofNat (4096 * d) + Proofs.signExt16 off) ∈ (sites ctx x).clocks :=
      List.mem_filterMap.mpr ⟨n, hn, by simp [clock, hd, hc]⟩
    have ok := List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp h).2 _ mem
    simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true] at ok
    obtain ⟨a, b, c, e, src⟩ := ReplaySyscall.clock ok.1
    obtain ⟨f, g, i, j, dst⟩ := ReplaySyscall.clock ok.2
    refine ⟨a, b, c, e, f, g, i, j, ?_, ?_⟩
    · simpa [scratch] using src
    · simpa [scratch] using dst

/-- Bound reads and writes to the input image or the source stack above the current cursor. -/
private def inBounds (size : Nat) (slots : Std.HashSet Ptr) (nodes : List LowerNode) : MonoState → Bool
  | .running (.letBind dst (.app fn args) body) env _ mc =>
    match (loadOps.lookup fn).orElse (fun _ => storeOps.lookup fn) with
    | none => true
    | some w => match args.head?.bind (evalAtom env) with
      | some (.scalar p) =>
        let stop := p.toNat + memSizeNat w
        decide ((ACC_MEM_LO.toNat ≤ p.toNat ∧ stop ≤ 2 ^ 64 ∧ stop ≤ ACC_MEM_LO.toNat + size) ∨
          (STACK_MEM_LO.toNat ≤ p.toNat ∧ mc.host.stackSp.toNat ≤ p.toNat ∧ stop ≤ sbpfInitStackSp.toNat)) &&
        ((List.range (memSizeNat w)).all (fun i => !(slots.contains (p + UInt64.ofNat i))) ||
          nodes.all fun n => n.srcCode != .letBind dst (.app fn args) body)
      | _ => false
  | .running (.letBind _ (.externCall sym args) _) env _ mc =>
    match (evalAtoms env args).bind sysArgs with
    | some a => ReplaySyscall.check (fun b => mc.host.stackSp ≤ b && b < sbpfInitStackSp) sym a.1
    | none => false
  | _ => true

private theorem inBounds_sound {size s slots} {ctx : LowerCtx} {x : Input}
    (h : inBounds size slots ctx.cert.nodes.toList s = true) :
    BoundaryLoadsOutsidePrivate ctx {x with privateRegion := scratch slots x} s := by
  rintro ⟨n, hn, _, _, _, boundary⟩
  refine ⟨?_, ?_, ?_⟩
  · intro dst fn args body env k mc w addr hs hw ha i hi priv
    simp only [hs, inBounds, hw, Option.orElse, ha, Bool.and_eq_true, List.all_eq_true,
      Bool.or_eq_true, List.mem_range, Bool.not_eq_true', bne_iff_ne] at h
    rcases h.2 with outside | internal
    · exact Bool.noConfusion ((outside i hi).symm.trans (Std.HashSet.contains_iff_mem.mpr priv.1))
    · exact internal n hn (MonoState.running.inj (boundary.symm.trans hs)).1
  · intro dst sym args body env k mc xs ca rv mem host mem2 hs ev sys agree call
    simp only [hs, inBounds, ev, Option.bind_some, sys] at h
    exact ReplaySyscall.respects h _ _ _ _ _ _ _ _ agree call
  · intro dst sym args body env k mc xs ca mem2 hs ev sys agree none
    simp only [hs, inBounds, ev, Option.bind_some, sys] at h
    exact LowerCursorDisplaced.refused_of_respects (ReplaySyscall.respects h _) agree none

private def ready (size : Nat) (slots : Std.HashSet Ptr) (points : Sites)
    (s : MonoState) := inBounds size slots points.nodes s && frontier slots points s

/-- A successful result requires an actual halt. The bound counts executed Mono transitions. -/
private def run (m : MonoProgram) (ro : MonoRodata) (size : Nat)
    (slots : Std.HashSet Ptr) (points : Sites) : Nat → MonoState → Option Output
  | _, .halted y => some y
  | 0, _ => none
  | fuel + 1, s =>
    if ready size slots points s then
      (advance m ro s).bind fun next => run m ro size slots points fuel next.val
    else none

private theorem run_sound {m ro size slots points fuel s y}
    (h : run m ro size slots points fuel s = some y) :
    MonoStepStar m ro s (.halted y) ∧ ∀ t, MonoStepStar m ro s t → ready size slots points t = true := by
  have done : MonoStepStar m ro (.halted y) (.halted y) ∧
      ∀ t, MonoStepStar m ro (.halted y) t → ready size slots points t = true := by
    refine ⟨.refl _, ?_⟩
    intro t steps
    cases steps with
    | refl => rfl
    | step hs _ => cases hs
  induction fuel generalizing s with
  | zero =>
    cases s
    all_goals simp [run] at h
    exact h ▸ done
  | succ fuel ih =>
    cases s with
    | halted out => exact (show out = y by simpa [run] using h) ▸ done
    | trapped => simp [run, ready, inBounds, frontier, advance] at h
    | running code env k mc =>
      simp only [run] at h
      split at h
      case isFalse => cases h
      rename_i safe
      obtain ⟨next, _, tail⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨halt, all⟩ := ih tail
      refine ⟨.step next.property halt, ?_⟩
      intro t ht
      cases ht with
      | refl => exact safe
      | step hs rest => exact all t ((monoStep_deterministic hs next.property) ▸ rest)

/-- Load a serialized input image at the account base, with an empty host and the standard
    sBPF stack. The image is used verbatim. No serialization validity is assumed. -/
def ofBytes (image : ByteArray) (rodata : ByteArray := .empty) : Input :=
  let base := CertifiedAdmissibility.elfRodataBase rodata
  Input.ofSvmState ACC_MEM_LO {
    mem := fun a =>
      if ACC_MEM_LO ≤ a then image[a.toNat - ACC_MEM_LO.toNat]?.getD 0
      else if base ≤ a then rodata[a.toNat - base.toNat]?.getD 0
      else 0
    stackSp := sbpfInitStackSp } (rodataBase := base)

/-- Executable input check. Stack geometry is fixed to the sBPF entry frame. -/
def replay (ctx : LowerCtx) (layout : RuntimeFrameSafety.FrameLayoutCert) (size fuel : Nat)
    (x : Input) : Option Output :=
  if x.initStackSp == sbpfInitStackSp && checkFrameLayout layout ctx.target &&
      checkCertCallDepths layout ctx &&
      validateLowerProgramABICursorScratch ctx.source ctx.rodata ctx.target ctx.cert then
    let points := sites ctx x
    let init := MonoState.init ctx.source x
    let clocks := if points.clocks.isEmpty then ∅ else clockSlots ctx points.clocks fuel init ∅
    run ctx.source ctx.rodata size (reserved ctx x ∪ clocks) points fuel init
  else none

/-- No postulated load bounds or source termination. For any successful replay, the optimized
    program halts with the same return code, account bytes and observable host metadata. -/
theorem replay_sound {ctx layout size fuel x y opt cert}
    (h : replay ctx layout size fuel x = some y)
    (ho : OptimizeProofs.validateOptProgram ctx.target opt cert = true) :
    MonoHalts ctx.source ctx.rodata x y ∧ ∃ z, IRHalts opt x z ∧
      y.retCode = z.retCode ∧ observeHost y.finalHost = observeHost z.finalHost ∧
      ∀ a : Ptr, ACC_MEM_LO.toNat ≤ a.toNat → y.finalMem a = z.finalMem a := by
  unfold replay at h
  split at h
  case isFalse => cases h
  rename_i checked
  simp only [Bool.and_eq_true, beq_iff_eq] at checked
  obtain ⟨⟨⟨sp, frame⟩, calls⟩, valid⟩ := checked
  obtain ⟨halt, safe⟩ := run_sound h
  simp only [ready, Bool.and_eq_true] at safe
  have front := fun t ht => frontier_sound (safe t ht).2
  obtain ⟨depth, size, _⟩ := checkFrameLayout_parts frame
  have bounds := sbpfInitStackSp_frame_bounds size depth
  rw [← sp] at bounds
  have visible := (frameSlotRegion_sub_observation (x := x) size bounds.1 bounds.2).2.2.1
  have rawRun := validateLowerProgramABICursorScratch_sound_replay _ _ _ _ (scratch _) x valid
    (reachableScratchAt_of_cover calls (fun a hp =>
      ⟨Std.HashSet.mem_union_of_left (reserved_mem hp),
        Nat.lt_of_not_ge (fun ha => visible a ha (abiScratchPrivate_sub_frameSlotRegion frame calls a hp))⟩))
    (fun t ht => inBounds_sound (safe t ht).1)
    (fun t ht => (front t ht).1) (fun t ht => (front t ht).2)
  obtain ⟨z, raw, heq⟩ := rawRun y halt
  exact ⟨halt, z, (CertifiedIR.IRHalts.opt_of_raw ho raw).1, heq.1, heq.2.1,
    fun a ha => heq.2.2 a fun hp => Nat.not_lt.mpr ha hp.2⟩

end LeanSVM.Compiler.ReplayInput
open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.ReplayInput.")
