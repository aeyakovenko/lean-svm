/- Derive a common frame layout for raw IR, optimized IR and machine certificates.
   The rank computation supplies a candidate only. All conclusions use the existing checkers. -/
import LeanSVM.Compiler.SpillReachability
import LeanSVM.Compiler.LowerReachEndToEnd

set_option autoImplicit false
namespace LeanSVM.Compiler.ReplayLayout
open LeanSVM ProgramRefinement ProgramMachine CertifiedAdmissibility ExecutionContract
open RuntimeFrameSafety SpillReachability LowerReachSafety LowerCertificate LowerObservation

/-- Longest outgoing path by bounded relaxation on the raw call graph. Node 0 is the entry.
    Optimizer pruning can remove edges. Both graphs are checked with the same ranks. -/
def inferFrame (p : Program) : FrameLayoutCert := Id.run do
  let edges := (#[p.entry] ++ p.helpers).map (directCalleesOfFunc p)
  let mut ranks := Array.replicate edges.size 0
  for _ in [:min edges.size LeanSVM.Compiler.maxCallDepth] do
    let next := edges.map fun es => es.foldl (fun r i => max r (ranks[i]! + 1)) 0
    if next == ranks then break
    ranks := next
  let labels := p.helpers.toList.zip ranks.toList.tail
  return ⟨ranks.foldl max 0, 4096, ranks[0]!, labels.map fun (f, r) => (f.labelPrefix, r)⟩

/-- Static frame fields shared by direct and cursor replay, including the lowering call sites. -/
def check (ctx : LowerCtx) (p : Program) (ec : FuncCert) (hs : List FuncCert) (layout : FrameLayoutCert) : Bool :=
  checkFrameLayout layout ctx.target && checkCertCallDepths layout ctx &&
    checkFrameLayout layout p && checkCertFrames layout ec hs

/-- For any accepted layout the compiler's reachable spill region suffices for every frame,
    even if source stack buffers are visible. No access or syscall premise is needed. -/
theorem check_sound {ctx p ec hs layout} {x : Input} (h : check ctx p ec hs layout = true)
    (sp : x.initStackSp = sbpfInitStackSp)
    (priv : x.privateRegion = frameSpillPrivate p layout ec hs x.initStackSp) :
    (∀ a, abiScratchPrivate ctx x a → frameSlotRegion layout x a) ∧ FrameSafe p ec hs x := by
  simp only [check, Bool.and_eq_true] at h
  refine ⟨abiScratchPrivate_sub_frameSlotRegion h.1.1.1 h.1.1.2, ?_⟩
  obtain ⟨depth, size, _⟩ := checkFrameLayout_parts h.1.2
  have bounds := sbpfInitStackSp_frame_bounds size depth
  exact frameSafe_of_frameSpill h.1.2 h.2 (sp ▸ bounds.1) (sp ▸ bounds.2) priv

open LowerReachAlloc LowerReachEndToEnd LowerSemantics LowerStackAlloc LowerCursorDisplaced

/-- Candidate for programs with no source stack buffers. The two disjoint 40-byte clock
    slots below the ABI header are unused. Only actual load sites may read account bytes. -/
def inferCursor (ctx : LowerCtx) (layout : FrameLayoutCert) : CursorReplayBundle :=
  let alloc := ctx.cert.nodes.map fun n => NodeFrontier.mk 0 (n.irLoc.helperLabel?.map fun _ => 0)
  let loads := ctx.cert.nodes.toList.filterMap fun n => match n.srcCode with
    | .letBind _ (.app fn _) _ => (loadOps.lookup fn).map fun _ => n.id
    | _ => none
  ⟨layout, ⟨alloc, []⟩, ⟨-56, -96, 0, layout.maxFrameBytes⟩, { allowedLoadNodes := loads, allowedShaNodes := [] }⟩

/-- Reject stack allocation and displaced clock sites before the quadratic code-alias check. -/
def checkCursor (ctx : LowerCtx) (layout : FrameLayoutCert) : Bool :=
  let rf := LowerRegFacts.computeRegFacts ctx.target
  (ctx.cert.nodes.toList.all fun n =>
    (nodeSiteWithFacts? (LowerRegFacts.atLoc ctx.target rf n.irLoc) ctx n).isNone &&
      (displacedClockOff? ctx n).isNone) && checkCursorReplayBundle (inferCursor ctx layout) ctx

/-- With no allocation or clock sites the source cursor and its path need no dynamic
    hypotheses. Variable load addresses still require an account-memory proof. -/
theorem checkCursor_sound {ctx layout} {x : Input} (h : checkCursor ctx layout = true)
    (sp : x.initStackSp = sbpfInitStackSp)
    (acc : ∀ s, MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s →
      BoundaryAddrsInAccountMem (inferCursor ctx layout).loads ctx x s) :
    CursorObligations (lowerPrivate ctx) ctx x := by
  obtain ⟨sites, bundle⟩ := Bool.and_eq_true _ _ |>.mp h
  have empty : ∀ n ∈ ctx.cert.nodes.toList, nodeSite? ctx n = none ∧ displacedClockOff? ctx n = none := by
    simpa only [List.all_eq_true, Bool.and_eq_true, Option.isNone_iff_eq_none, nodeSite?] using sites
  simp only [checkCursorReplayBundle, checkCursorReplayBundleWith, Bool.and_eq_true] at bundle
  obtain ⟨⟨⟨⟨⟨⟨⟨frame, calls⟩, _⟩, _⟩, _⟩, _⟩, loads⟩, _⟩ := bundle
  obtain ⟨depth, size, _⟩ := checkFrameLayout_parts frame
  have bounds := sbpfInitStackSp_frame_bounds size depth
  have noClock : ∀ n ∈ ctx.cert.nodes.toList, ∀ off, displacedClockOff? ctx n ≠ some off :=
    fun n hn _ => by simp only [(empty n hn).2, ne_eq, reduceCtorEq, not_false_eq_true]
  have obs := lowerPrivate_sub_observation (x := x) frame calls (sp ▸ bounds.1) (sp ▸ bounds.2)
    (fun _ ⟨n, hn, _, _, _, off, _⟩ => (noClock n hn _ off).elim)
    (fun _ ⟨_, _, _, _, n, _, _, hn, _, off, _⟩ => (noClock n hn _ off).elim)
  refine ⟨reachableScratchAt_of_layout frame calls x, ?_, ?_, ?_, fun a ha => ⟨obs.2.1 a ha, obs.2.2.1 a ha⟩⟩
  · exact boundaryAccess_of_visible loads obs.2.2.2
      (fun _ _ _ _ hStack => by simp [inferCursor] at hStack) acc
      (fun _ _ => extraSyscallSafe_nil rfl _ _)
  · intro _ _ _ _ _ _ _ n hn _ _ site
    rw [(empty n hn).1] at site
    cases site
  · intro _ _ _ _ _ _ _ n hn _ _ _ off
    exact (noClock n hn _ off).elim

/-- Check cursor-scratch validation even when compilation originally selected the direct ABI. -/
def checkCursorLowering (ctx : LowerCtx) (layout : FrameLayoutCert) : Bool :=
  checkCursor ctx layout &&
    LowerABIEndToEnd.validateLowerProgramABICursorScratch ctx.source ctx.rodata ctx.target ctx.cert

theorem checkCursorLowering_sound {ctx layout} {x : Input} (h : checkCursorLowering ctx layout = true)
    (sp : x.initStackSp = sbpfInitStackSp)
    (acc : ∀ s, MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s →
      BoundaryAddrsInAccountMem (inferCursor ctx layout).loads ctx x s) :
    LowerScratchObs.LowerRefinesCursorAt (lowerPrivate ctx) ctx.source ctx.rodata ctx.target x := by
  obtain ⟨bundle, valid⟩ := Bool.and_eq_true _ _ |>.mp h
  have obs := checkCursor_sound bundle sp acc
  exact LowerABIEndToEnd.validateLowerProgramABICursorScratch_sound_at _ _ _ _ _ _ valid
    obs.scratch obs.access obs.frontier obs.clock

theorem inferred_depth_two : inferFrame RuntimeFrameSafety.witnessProg =
    { RuntimeFrameSafety.witnessCert with maxFrameBytes := 4096 } := by decide +kernel

end LeanSVM.Compiler.ReplayLayout
open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.ReplayLayout.")
