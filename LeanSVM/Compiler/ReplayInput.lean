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

/-- Check every allocation node matching an executed program point. A displaced
    clock is unsupported on this path. Unexecuted branches impose no cursor constraints. -/
private def sites (ctx : LowerCtx) (x : Input) : List (MonoCode × Option Ptr) :=
  let rf := LowerRegFacts.computeRegFacts ctx.target
  ctx.cert.nodes.toList.filterMap fun n =>
    if (displacedClockOff? ctx n).isSome then some (n.srcCode, none)
    else match nodeSiteWithFacts? (LowerRegFacts.atLoc ctx.target rf n.irLoc) ctx n, n.callDepth? with
    | some site, some d =>
      let ptr := x.initStackSp + UInt64.ofNat (4096 * d) + Proofs.signExt16 site.off
      some (n.srcCode, some (ptr + UInt64.ofNat (align8 site.bytes)))
    | _, _ => none

private def frontier (points : List (MonoCode × Option Ptr)) : MonoState → Bool
  | .running code _ _ mc => points.all fun pt => pt.1 != code || pt.2 == some mc.sp
  | _ => true

private theorem frontier_sound {ctx x s} (h : frontier (sites ctx x) s = true) :
    Cursor.AllocationReady ctx x s ∧ DisplacedClockReady (abiScratchPrivate ctx) ctx x s := by
  have atCode : ∀ code env k mc, s = .running code env k mc →
      ∀ sp, (code, sp) ∈ sites ctx x → sp = some mc.sp := by
    rintro code env k mc rfl sp mem
    simpa using List.all_eq_true.mp h _ mem
  have noClock : ∀ code env k mc, s = .running code env k mc →
      ∀ n ∈ ctx.cert.nodes.toList, n.srcCode = code → displacedClockOff? ctx n = none := by
    intro code env k mc hs n hn hc
    cases clock : displacedClockOff? ctx n with
    | none => rfl
    | some off =>
      have bad := atCode code env k mc hs none (List.mem_filterMap.mpr ⟨n, hn, by simp [clock, hc]⟩)
      cases bad
  constructor
  · intro code env k mc hs n hn hc site alloc d hd _
    have clock := noClock code env k mc hs n hn hc
    unfold nodeSite? at alloc
    exact (Option.some.inj (atCode code env k mc hs (some _)
      (List.mem_filterMap.mpr ⟨n, hn, by simp [clock, alloc, hd, hc]⟩))).symm
  · intro code env k mc hs n hn hc off d clock
    rw [noClock code env k mc hs n hn hc] at clock
    cases clock

/-- Bound reads and writes to the input image or the source stack above the current cursor. -/
private def inBounds (size : Nat) (slots : Std.HashSet Ptr) : MonoState → Bool
  | .running (.letBind _ (.app fn args) _) env _ mc =>
    match (loadOps.lookup fn).orElse (fun _ => storeOps.lookup fn) with
    | none => true
    | some w => match args.head?.bind (evalAtom env) with
      | some (.scalar p) =>
        let stop := p.toNat + memSizeNat w
        decide ((ACC_MEM_LO.toNat ≤ p.toNat ∧ stop ≤ 2 ^ 64 ∧ stop ≤ ACC_MEM_LO.toNat + size) ∨
          (STACK_MEM_LO.toNat ≤ p.toNat ∧ mc.sp.toNat ≤ p.toNat ∧ stop ≤ sbpfInitStackSp.toNat)) &&
        (List.range (memSizeNat w)).all fun i => !(slots.contains (p + UInt64.ofNat i))
      | _ => false
  | .running (.letBind _ (.externCall sym args) _) env _ mc =>
    match (evalAtoms env args).bind sysArgs with
    | some a => ReplaySyscall.check (fun b => mc.sp ≤ b && b < sbpfInitStackSp) sym a.1
    | none => false
  | _ => true

private theorem inBounds_sound {size ctx x s} (h : inBounds size (reserved ctx x) s = true) :
    BoundaryLoadsOutsidePrivate ctx {x with privateRegion := abiScratchPrivate ctx x} s := by
  intro _
  refine ⟨?_, ?_, ?_⟩
  · intro dst fn args body env k mc w addr hs hw ha i hi priv
    simp only [hs, inBounds, hw, Option.orElse, ha, Bool.and_eq_true, List.all_eq_true,
      List.mem_range, Bool.not_eq_true'] at h
    exact Bool.noConfusion ((h.2 i hi).symm.trans (Std.HashSet.contains_iff_mem.mpr (reserved_mem priv)))
  · intro dst args body env k mc p cnt out hs
    simp only [hs, inBounds] at h
    split at h
    all_goals simp [ReplaySyscall.check] at h
  · intro dst sym args body env k mc xs ca rv mem host mem2 hs ev sys agree call
    simp only [hs, inBounds, ev, Option.bind_some, sys] at h
    exact ReplaySyscall.respects h _ _ _ _ _ _ _ _ agree call

private def ready (size : Nat) (slots : Std.HashSet Ptr) (points : List (MonoCode × Option Ptr))
    (s : MonoState) := inBounds size slots s && frontier points s

/-- A successful result requires an actual halt. The bound counts executed Mono transitions. -/
private def run (m : MonoProgram) (ro : MonoRodata) (size : Nat)
    (slots : Std.HashSet Ptr) (points : List (MonoCode × Option Ptr)) : Nat → MonoState → Option Output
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
    run ctx.source ctx.rodata size (reserved ctx x) (sites ctx x) fuel (MonoState.init ctx.source x)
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
  have rawRun := validateLowerProgramABICursorScratch_sound_at _ _ _ _ (abiScratchPrivate ctx) x valid
    (reachableScratchAt_of_cover calls (fun _ h => h))
    (fun t ht => inBounds_sound (safe t ht).1)
    (fun t ht => (front t ht).1) (fun t ht => (front t ht).2)
  obtain ⟨z, raw, heq⟩ := rawRun y halt
  obtain ⟨depth, size, _⟩ := checkFrameLayout_parts frame
  have bounds := sbpfInitStackSp_frame_bounds size depth
  rw [← sp] at bounds
  have visible := (frameSlotRegion_sub_observation (x := x) size bounds.1 bounds.2).2.2.1
  exact ⟨halt, z, (CertifiedIR.IRHalts.opt_of_raw ho raw).1, heq.1, heq.2.1,
    fun a ha => heq.2.2 a fun hp => visible a ha (abiScratchPrivate_sub_frameSlotRegion frame calls a hp)⟩

end LeanSVM.Compiler.ReplayInput
open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.ReplayInput.")
