import LeanSVM.Compiler.LowerABIEndToEnd
import LeanSVM.Compiler.LowerFactsReplay
import LeanSVM.Compiler.LowerRefusal
import LeanSVM.Compiler.LowerStackCell
import LeanSVM.Verify.Hygiene

/-!
Scalable per-function lowering validation replay (`LeanSVM.Compiler.LowerProgramReplay`).

Decomposes `LowerStackCell.validateCell` into per-function lowering witnesses (`LowerFunctionReplay`) and
whole-program composition (`LowerProgramReplay`) bundled with `CheckedRegFacts` and `CheckedNarrowFacts` from
`LowerFactsReplay`. Each function's certificate nodes are validated in their own kernel reduction and composed
without monolithic whole-program reduction, then lifted to `LowerRefinesCursorAt`.
-/

namespace LeanSVM.Compiler.LowerProgramReplay

open LeanSVM SBPF Compiler LowerSource LowerSemantics LowerObservation
open LowerCertificate LowerIRBridge LowerProofs LowerHelperABI LowerABIEndToEnd LowerScratchObs
open LowerRegFacts LowerNarrowMask LowerFactsReplay

/-! ### Per-Function Lowering Replay (`LowerFunctionReplay`) -/

/-- Certificate nodes belonging to the function identified by `label?` (`none` = entry). -/
def funcNodes (cert : LowerCert) (label? : Option String) : List LowerNode :=
  cert.nodes.toList.filter (fun n => n.irLoc.helperLabel? == label?)

/-- Per-function lowering validation witness certifying every `LowerNode` for `label?`. -/
structure LowerFunctionReplay (cert : LowerCert) (nodePred : LowerNode → Bool) where
  label? : Option String
  hNodes : (funcNodes cert label?).all nodePred = true

/-- List-step helper to assemble a function's node checks one node at a time. -/
theorem checkNodes_cons {pred : LowerNode → Bool} {n : LowerNode} {ns : List LowerNode}
    (hn : pred n = true) (hns : ns.all pred = true) :
    (n :: ns).all pred = true := by
  simp only [List.all_cons, hn, hns, Bool.and_self]

/-- Lightweight coverage check verifying every node belongs to a replayed function label. -/
def checkNodeCoverage (cert : LowerCert) (labels : List (Option String)) : Bool :=
  cert.nodes.toList.all (fun n => labels.contains n.irLoc.helperLabel?)

/-- A `LowerFunctionReplay` certifies every node in `cert` whose `helperLabel?` matches. -/
theorem LowerFunctionReplay.mem_ok {cert : LowerCert} {nodePred : LowerNode → Bool}
    (r : LowerFunctionReplay cert nodePred) {n : LowerNode}
    (hn : n ∈ cert.nodes.toList) (hLbl : n.irLoc.helperLabel? = r.label?) :
    nodePred n = true := by
  have hMem : n ∈ funcNodes cert r.label? := by
    unfold funcNodes
    rw [List.mem_filter]
    exact ⟨hn, by simp [hLbl]⟩
  exact List.all_eq_true.mp r.hNodes n hMem

/-- Composing per-function `LowerFunctionReplay` witnesses proves `cert.nodes.toList.all`
    without unfolding `nodePred` monolithically. -/
theorem all_nodes_of_replays {cert : LowerCert} {nodePred : LowerNode → Bool}
    (replays : List (LowerFunctionReplay cert nodePred))
    (hCov : checkNodeCoverage cert (replays.map (·.label?)) = true) :
    cert.nodes.toList.all nodePred = true := by
  rw [List.all_eq_true]
  intro n hn
  have hCont : (replays.map (·.label?)).contains n.irLoc.helperLabel? = true :=
    List.all_eq_true.mp hCov n hn
  have hMemMap : n.irLoc.helperLabel? ∈ replays.map (·.label?) :=
    List.elem_iff.mp hCont
  obtain ⟨r, _, hLbl⟩ := List.mem_map.mp hMemMap
  exact r.mem_ok hn hLbl.symm

/-! ### Whole-Program Lowering Replay (`LowerProgramReplay`) -/

/-- Whole-program lowering replay composing `CheckedRegFacts`, `CheckedNarrowFacts`,
    independent preamble checks, and per-function `LowerFunctionReplay` witnesses. -/
structure LowerProgramReplay where
  monoProg : MonoProgram
  rodata : MonoRodata
  target : Program
  cert : LowerCert
  regFacts : CheckedRegFacts target
  narrowFacts : CheckedNarrowFacts target
  hMono : checkMonoProgram monoProg = true
  hCFG : checkProgramCFG target = true
  hCertProg : OptimizeProofs.certifyLoweredProg target = true
  hRodata : checkRodataCert target target.rodataTables = true
  hKinds : checkFunctionKinds target = true
  hRoot : checkRootBindingABI monoProg rodata target cert = true
  hLinks : checkNodeLinksABI ⟨monoProg, rodata, target, cert⟩ = true
  entryReplay : LowerFunctionReplay cert
    (LowerStackCell.checkCellNode
      regFacts.cert narrowFacts.cert ⟨monoProg, rodata, target, cert⟩)
  helperReplays : List (LowerFunctionReplay cert
    (LowerStackCell.checkCellNode
      regFacts.cert narrowFacts.cert ⟨monoProg, rodata, target, cert⟩))
  hEntryLabel : entryReplay.label? = none
  hCoverage : checkNodeCoverage cert (none :: helperReplays.map (·.label?)) = true

/-- Lowering context induced by a `LowerProgramReplay`. -/
def LowerProgramReplay.ctx (r : LowerProgramReplay) : LowerCtx :=
  ⟨r.monoProg, r.rodata, r.target, r.cert⟩

/-- ABI continuation parameterized by externally supplied `RegFactsCert` and `NarrowFactsCert`
    without requiring definitional equality with `computeRegFacts` or `computeNarrowFacts`. -/
abbrev certifiedCertK (rf : RegFactsCert) (nf : NarrowFactsCert) : KontSpec :=
  withNarrowFactsCert nf (withRegFactsCert rf LowerABIEndToEnd.abiK)

private theorem certifiedCertK_empty {rf nf ctx n x ic ks cs}
    (h : certifiedCertK rf nf ctx n x ic [] ks cs) : ks = [] ∧ cs = [] :=
  LowerABIEndToEnd.abi_empty h.1.1

private theorem lift_step_cert {ctx : LowerCtx} {rf : CheckedRegFacts ctx.target}
    {nf : CheckedNarrowFacts ctx.target} {n : LowerNode}
    {x : Input} {ms : MonoState} {ic : IRCursor} {cs : List IRCursor}
    (hrf : StackFactsOk ctx.target rf.cert (ic :: cs))
    (hnf : StackNarrowFactsOk ctx.target nf.cert (ic :: cs))
    (hstep :
      (∀ y, MonoStep ctx.source ctx.rodata ms (.halted y) →
        ∃ ic' z, IRSegs ctx.target ic ic' ∧ ic'.Ret z.retCode z.finalMem z.finalHost ∧
          ObsEq x y z) ∧
      (∀ code' env' k' mc', MonoStep ctx.source ctx.rodata ms (.running code' env' k' mc') →
        ∃ j ∈ ctx.succsOf n, ∃ n' ks' ic' cs', ctx.cert.nodes[j]? = some n' ∧
          StackSegs ctx.target (ic :: cs) (ic' :: cs') ∧
          StateRelWith LowerABIEndToEnd.abiK ctx n' ks' x
            (.running code' env' k' mc') ic' cs')) :
    (∀ y, MonoStep ctx.source ctx.rodata ms (.halted y) →
      ∃ ic' z, IRSegs ctx.target ic ic' ∧ ic'.Ret z.retCode z.finalMem z.finalHost ∧
        ObsEq x y z) ∧
    (∀ code' env' k' mc', MonoStep ctx.source ctx.rodata ms (.running code' env' k' mc') →
      ∃ j ∈ ctx.succsOf n, ∃ n' ks' ic' cs', ctx.cert.nodes[j]? = some n' ∧
        StackSegs ctx.target (ic :: cs) (ic' :: cs') ∧
        StateRelWith (certifiedCertK rf.cert nf.cert) ctx n' ks' x
          (.running code' env' k' mc') ic' cs') := by
  refine ⟨hstep.1, fun code' env' k' mc' hs => ?_⟩
  obtain ⟨j, hj, n', ks', ic', cs', hnode, hseg, hr'⟩ := hstep.2 code' env' k' mc' hs
  exact ⟨j, hj, n', ks', ic', cs', hnode, hseg,
    withNarrowFactsCert_rel.mpr
      ⟨withRegFactsCert_rel.mpr ⟨hr', StackSegs_preserves_facts rf.hCheck hseg hrf⟩,
       StackSegs_preserves_narrowFacts nf.hCheck hseg hnf⟩⟩

private theorem checkNarrowNodeCert_sound (ctx : LowerCtx) (n : LowerNode)
    (rf : CheckedRegFacts ctx.target) (nf : CheckedNarrowFacts ctx.target)
    (h : checkNarrowNodeCert nf.cert ctx n = true) :
    NodeSimulationWith (certifiedCertK rf.cert nf.cert) (LowerMemory.LoadsOutsidePrivate) ctx n := by
  intro ks x ms ic cs hr _
  obtain ⟨hrC, hnf⟩ := withNarrowFactsCert_rel.mp hr
  obtain ⟨hrA, hrf⟩ := withRegFactsCert_rel.mp hrC
  have hrA0 := hrA
  obtain ⟨_, _, _, _, _, _, _, _, hf, hb, ⟨blk, hblk, hstmts⟩, _⟩ := hrA0
  have hhere : FactsHold (regFactsAtLocNarrow
      ctx.target nf.cert n.irLoc) ic.st :=
    cursor_regFactsAtLocNarrow (hnf ic List.mem_cons_self) hf hb hblk hstmts
  apply lift_step_cert (rf := rf) (nf := nf) hrf hnf
  unfold checkNarrowNodeCert at h
  split at h
  · contradiction
  dsimp only at h
  cases hrule : n.rule
  all_goals simp only [hrule] at h
  all_goals try contradiction
  · exact LowerValue.reuseWithFacts_step
      (fun hloc hflow hk => by simpa only [LowerABIEndToEnd.abiK, abiScopedK, hloc, hflow.1] using hk)
      h hrA hhere
  · obtain hw | hs := Bool.or_eq_true_iff.mp h
    · obtain hw | hf0 := Bool.or_eq_true_iff.mp hw
      · exact LowerWidenZeroStep.checkWidenZeroStepWithFacts_step
          (fun hloc hkont hk => by simpa only [LowerABIEndToEnd.abiK, abiScopedK, hloc, hkont] using hk)
          hw hrA hhere
      · exact ScalarLift.facts_step_abi hf0 hrA hhere
    · exact ScalarLift.facts_step_abi hs hrA hhere
  · cases hcode : n.srcCode
    all_goals simp only [hcode] at h
    all_goals try contradiction
    next j args =>
      obtain hz | hjc := Bool.or_eq_true_iff.mp h
      · obtain hz0 | hj := Bool.or_eq_true_iff.mp hz
        · exact LowerControl.checkJmpZeroFacts_step
            (fun hloc hflow hk => by simpa only [LowerABIEndToEnd.abiK, abiScopedK, hloc, hflow.1] using hk)
            hcode hz0 hrA hhere
        · obtain ⟨hjmp, hpend⟩ := by
            simpa only [Bool.and_eq_true] using hj
          refine LowerControl.checkJmpFacts_step
            (fun {s x ic k ks cs tb tgt irArgs} hhl hflow hat hfind hstep hk => ?_)
            hcode hjmp hrA hhere
          unfold LowerABIEndToEnd.abiK abiScopedK at hk ⊢
          rw [hhl, hflow.1]
          exact ABIFramesScoped.transport hk (.single_checked hpend hat hstep)
      · obtain ⟨hjmp, hcsafe⟩ := by
          simpa only [Bool.and_eq_true] using hjc
        refine LowerControl.checkJmpConstFacts_step
          (fun {blk idx ic0 d w rest k0} hba hge hlt hget hat hstep hk => ?_)
          (fun hk => hk)
          (fun {blk s x ic0 k0 ks cs tb tgt irArgs} hba hlt hhl hflow hat hfind hstep hk => ?_)
          hcode hjmp hrA hhere
        · unfold checkJmpConstABISafe at hcsafe
          rw [hba] at hcsafe
          have hpendAll := hcsafe
          have hoffMem : idx - n.irLoc.stmtIdx ∈
              List.range (blk.stmts.size - n.irLoc.stmtIdx + 1) := by
            rw [List.mem_range]
            omega
          have hpend : pendingNotAt ctx n.kont.site { n.irLoc with stmtIdx := idx } = true := by
            have hp := List.all_eq_true.mp hpendAll _ hoffMem
            have heq : n.irLoc.stmtIdx + (idx - n.irLoc.stmtIdx) = idx := by omega
            simpa only [heq] using hp
          unfold LowerABIEndToEnd.abiK abiScopedK at hk ⊢
          exact ABIFramesScoped.transport hk (.single_checked hpend hat hstep)
        · unfold checkJmpConstABISafe at hcsafe
          rw [hba] at hcsafe
          have hpendAll := hcsafe
          have hoffMem : blk.stmts.size - n.irLoc.stmtIdx ∈
              List.range (blk.stmts.size - n.irLoc.stmtIdx + 1) := by
            rw [List.mem_range]
            omega
          have hpend : pendingNotAt ctx n.kont.site
              { n.irLoc with stmtIdx := blk.stmts.size } = true := by
            have hp := List.all_eq_true.mp hpendAll _ hoffMem
            have heq : n.irLoc.stmtIdx + (blk.stmts.size - n.irLoc.stmtIdx) =
                blk.stmts.size := by omega
            simpa only [heq] using hp
          unfold LowerABIEndToEnd.abiK abiScopedK at hk ⊢
          rw [hhl, hflow.1]
          exact ABIFramesScoped.transport hk (.single_checked hpend hat hstep)
  · exact InlineLift.checkJoinedStepReturnFacts_step h hrA hhere

private theorem checkReturnABIFactsCert_sound (ctx : LowerCtx) (n : LowerNode)
    (rf : CheckedRegFacts ctx.target) (nf : CheckedNarrowFacts ctx.target)
    (_hg : checkBaseABI ctx n = true)
    (h : LowerReturn.checkReturnFacts (atLoc ctx.target rf.cert n.irLoc) ctx n = true) :
    NodeSimulationWith (certifiedCertK rf.cert nf.cert) (LowerMemory.LoadsOutsidePrivate) ctx n := by
  intro ks x ms ic cs hr _
  obtain ⟨hrC, _⟩ := withNarrowFactsCert_rel.mp hr
  obtain ⟨hrA, hfacts⟩ := withRegFactsCert_rel.mp hrC
  have hhere : FactsHold (atLoc ctx.target rf.cert n.irLoc) ic.st := by
    obtain ⟨_, _, _, _, _, _, _, _, hf, hb, ⟨blk, hblk, hstmts⟩, _⟩ := hrA
    exact cursor_atLoc (hfacts ic List.mem_cons_self) hf hb hblk hstmts
  obtain ⟨code, env, k, mc, hms, hc, hk, hd, hf, hb, hblk,
    hm, hh, hsp, hro, hv, hj⟩ := hrA
  have hdepth : n.callDepth? = some 0 := by
    have ht := h
    simp only [LowerReturn.checkReturnFacts, Bool.and_eq_true, decide_eq_true_eq] at ht
    exact ht.1.1.2
  have hkont : n.kont = .direct none := by
    have ht := h
    simp only [LowerReturn.checkReturnFacts, Bool.and_eq_true, decide_eq_true_eq] at ht
    exact ht.1.1.1.2
  have hzero : ks = [] := List.length_eq_zero_iff.mp (hd 0 hdepth)
  subst ks
  change ABIFramesScoped ctx x _ ic n.irLoc.helperLabel? n.kont k [] cs at hk
  rw [hkont] at hk
  cases hk with
  | base hfr _ _ =>
    have hknil : k = [] := List.length_eq_zero_iff.mp (Frames.length hfr)
    subst k
    have hcs := (LowerHelperABI.abi_empty (ic := ic) hfr).2
    subst cs
    have hp : StateRel ctx n [] x ms ic [] :=
      ⟨code, env, [], mc, hms, hc, hkont ▸ KontRel.nil, hd, hf, hb, hblk,
        hm, hh, hsp, hro, hv, hj⟩
    have hs := LowerReturn.checkReturnFacts_sound _ ctx n h [] x ms ic [] hp hhere
    refine ⟨hs.1, ?_⟩
    intro code' env' k' mc' hstep
    exact False.elim (hs.2 code' env' k' mc' hstep)

private theorem checkABICoreFactsCert_sound (ctx : LowerCtx) (n : LowerNode)
    (rf : CheckedRegFacts ctx.target) (nf : CheckedNarrowFacts ctx.target)
    (hkind : checkFunctionKinds ctx.target = true)
    (h : checkABICoreFactsCert
      rf.cert nf.cert ctx n = true) :
    NodeSimulationWith (certifiedCertK rf.cert nf.cert) (LowerMemory.LoadsOutsidePrivate) ctx n := by
  unfold checkABICoreFactsCert at h
  obtain hstd | hnarr := Bool.or_eq_true_iff.mp h
  · obtain hold | hret := Bool.or_eq_true_iff.mp hstd
    · obtain ho | hf := Bool.or_eq_true_iff.mp hold
      · obtain ho | hr := Bool.or_eq_true_iff.mp ho
        · exact nf.lift_simulation (rf.lift_simulation (checkABICore_sound ctx n hkind ho))
        · intro ks x ms ic cs hrRel _
          obtain ⟨hrC, hnf⟩ := withNarrowFactsCert_rel.mp hrRel
          obtain ⟨hrA, hrf⟩ := withRegFactsCert_rel.mp hrC
          have hhere : FactsHold (atLoc ctx.target rf.cert n.irLoc) ic.st := by
            obtain ⟨_, _, _, _, _, _, _, _, hf0, hb0, ⟨blk, hblk, hstmts⟩, _⟩ := hrA
            exact cursor_atLoc (hrf ic List.mem_cons_self) hf0 hb0 hblk hstmts
          exact lift_step_cert (rf := rf) (nf := nf) hrf hnf
            (LowerValue.reuseWithFacts_step
              (fun hloc hflow hk => by simpa only [LowerABIEndToEnd.abiK, abiScopedK, hloc, hflow.1] using hk)
              hr hrA hhere)
      · intro ks x ms ic cs hrRel _
        obtain ⟨hrC, hnf⟩ := withNarrowFactsCert_rel.mp hrRel
        obtain ⟨hrA, hrf⟩ := withRegFactsCert_rel.mp hrC
        have hhere : FactsHold (atLoc ctx.target rf.cert n.irLoc) ic.st := by
          obtain ⟨_, _, _, _, _, _, _, _, hf0, hb0, ⟨blk, hblk, hstmts⟩, _⟩ := hrA
          exact cursor_atLoc (hrf ic List.mem_cons_self) hf0 hb0 hblk hstmts
        apply lift_step_cert (rf := rf) (nf := nf) hrf hnf
        unfold ScalarLift.checkFactsCert at hf
        obtain hz | hsc := Bool.or_eq_true_iff.mp hf
        · exact LowerWidenZeroStep.checkWidenZeroStepWithFacts_step
            (fun hloc hkont hk => by simpa only [LowerABIEndToEnd.abiK, abiScopedK, hloc, hkont] using hk)
            hz hrA hhere
        · obtain hsc0 | hsc1 := Bool.or_eq_true_iff.mp hsc
          · exact ScalarLift.facts_step_abi hsc0 hrA hhere
          · exact ScalarLift.facts_step_abi hsc1 hrA hhere
    · obtain hret | htag := Bool.or_eq_true_iff.mp hret
      rotate_left
      · intro ks x ms ic cs hrRel _
        obtain ⟨hrC, hnf⟩ := withNarrowFactsCert_rel.mp hrRel
        obtain ⟨hrA, hrf⟩ := withRegFactsCert_rel.mp hrC
        have hhere : FactsHold (atLoc ctx.target rf.cert n.irLoc) ic.st := by
          obtain ⟨_, _, _, _, _, _, _, _, hf0, hb0, ⟨blk, hblk, hstmts⟩, _⟩ := hrA
          exact cursor_atLoc (hrf ic List.mem_cons_self) hf0 hb0 hblk hstmts
        exact lift_step_cert (rf := rf) (nf := nf) hrf hnf
          (OrdinaryLift.Control.checkTagZeroStepCases_sound htag hrA hhere)
      obtain hret | hun := Bool.or_eq_true_iff.mp hret
      rotate_left
      · intro ks x ms ic cs hrRel _
        obtain ⟨hrC, hnf⟩ := withNarrowFactsCert_rel.mp hrRel
        obtain ⟨hrA, hrf⟩ := withRegFactsCert_rel.mp hrC
        have hhere : FactsHold (atLoc ctx.target rf.cert n.irLoc) ic.st := by
          obtain ⟨_, _, _, _, _, _, _, _, hf0, hb0, ⟨blk, hblk, hstmts⟩, _⟩ := hrA
          exact cursor_atLoc (hrf ic List.mem_cons_self) hf0 hb0 hblk hstmts
        exact lift_step_cert (rf := rf) (nf := nf) hrf hnf
          (checkUnwindReturnFacts_step _ ctx n hun hrA hhere)
      obtain hret0 | hrf := Bool.or_eq_true_iff.mp hret
      · obtain hret1 | hb := Bool.or_eq_true_iff.mp hret0
        · obtain hs | hfl := Bool.or_eq_true_iff.mp hret1
          · intro ks x ms ic cs hrRel hp
            obtain ⟨hrC, hnf⟩ := withNarrowFactsCert_rel.mp hrRel
            obtain ⟨hrA, hrf⟩ := withRegFactsCert_rel.mp hrC
            have hhere : FactsHold (atLoc ctx.target rf.cert n.irLoc) ic.st := by
              obtain ⟨_, _, _, _, _, _, _, _, hf0, hb0, ⟨blk, hblk, hstmts⟩, _⟩ := hrA
              exact cursor_atLoc (hrf ic List.mem_cons_self) hf0 hb0 hblk hstmts
            exact lift_step_cert (rf := rf) (nf := nf) hrf hnf
              (scalarizedOkReturn_simulation ctx n _ hs ks x ms ic cs hrA hp hhere)
          · intro ks x ms ic cs hrRel hp
            obtain ⟨hrC, hnf⟩ := withNarrowFactsCert_rel.mp hrRel
            obtain ⟨hrA, hrf⟩ := withRegFactsCert_rel.mp hrC
            have hhere : FactsHold (atLoc ctx.target rf.cert n.irLoc) ic.st := by
              obtain ⟨_, _, _, _, _, _, _, _, hf0, hb0, ⟨blk, hblk, hstmts⟩, _⟩ := hrA
              exact cursor_atLoc (hrf ic List.mem_cons_self) hf0 hb0 hblk hstmts
            exact lift_step_cert (rf := rf) (nf := nf) hrf hnf
              (checkFallibleReturnLiftFacts_step _ ctx n hfl ks x ms ic cs hrA hp hhere)
        · intro ks x ms ic cs hrRel hp
          obtain ⟨hrC, hnf⟩ := withNarrowFactsCert_rel.mp hrRel
          obtain ⟨hrA, hrf⟩ := withRegFactsCert_rel.mp hrC
          have hhere : FactsHold (atLoc ctx.target rf.cert n.irLoc) ic.st := by
            obtain ⟨_, _, _, _, _, _, _, _, hf0, hb0, ⟨blk, hblk, hstmts⟩, _⟩ := hrA
            exact cursor_atLoc (hrf ic List.mem_cons_self) hf0 hb0 hblk hstmts
          exact lift_step_cert (rf := rf) (nf := nf) hrf hnf
            (InlineLift.boolJoinedReturn_simulation ctx n _ hb ks x ms ic cs hrA hp hhere)
      · obtain ⟨hg, hr⟩ := Bool.and_eq_true_iff.mp hrf
        exact checkReturnABIFactsCert_sound ctx n rf nf hg hr
  · exact checkNarrowNodeCert_sound ctx n rf nf hnarr

/-! ### Soundness of the cell replay -/

open LowerStackCell LowerStackAlloc.Cursor Proofs in
theorem checkCellNode_sound (ctx : LowerCtx) (n : LowerNode) (x : Input)
    (rf : CheckedRegFacts ctx.target) (nf : CheckedNarrowFacts ctx.target)
    (hkind : checkFunctionKinds ctx.target = true)
    (clean : CellClean ctx.target x)
    (h : checkCellNode rf.cert nf.cert ctx n = true) :
    NodeStep rf.cert nf.cert ctx x n := by
  unfold checkCellNode checkCellNodeOf at h
  obtain alloc | rest := Bool.or_eq_true_iff.mp h
  · exact node_alloc rf nf alloc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at rest
  obtain ⟨⟨⟨safe, hmem⟩, hext⟩, hsim⟩ := rest
  refine node_ordinary ?_ clean (by simpa using safe) (by simpa using hmem) (by simpa using hext)
  obtain core | sys := Bool.or_eq_true_iff.mp hsim
  · intro ks y ms ic cs hr he
    exact checkABICoreFactsCert_sound ctx n rf nf hkind core ks y ms ic cs hr
      (LowerMemory.loadsOutsidePrivate_no_private y he ms)
  · apply nf.lift_simulation
    apply rf.lift_simulation
    intro ks y ms ic cs hr he
    refine OrdinaryLift.Effects.checkSyscall_sound_framed (Bool.and_eq_true_iff.mp sys).1 y ks ms ic cs ?_ hr
    intro _ _ _ _ _ _ mc _ _ _ mem _ mem2 _ _ _ hm hcall
    have same : mc.mem = mem2 := funext fun a => hm a (he a)
    exact ⟨mem, same ▸ hcall, fun _ _ => rfl⟩

/-- A replayed program refines its IR; the stack cell of a program that allocates is the only private memory. The
source run must not let a statement or a syscall read it (`CellClean`), and starts with an empty stack. -/
theorem LowerProgramReplay.cell_sound (r : LowerProgramReplay) (x : Input)
    (clean : LowerStackCell.CellClean r.target x)
    (start : x.hostState.stackSp = stackCell) (zero : Proofs.loadBytes x.initMem stackCell .b8 = 0) :
    LowerRefinesCursorAt (LowerStackCell.cellPriv r.target.allocates) r.monoProg r.rodata r.target x := by
  have hcov : checkNodeCoverage r.cert ((r.entryReplay :: r.helperReplays).map (·.label?)) = true := by
    simpa only [List.map_cons, r.hEntryLabel] using r.hCoverage
  have hall := List.all_eq_true.mp (all_nodes_of_replays (r.entryReplay :: r.helperReplays) hcov)
  exact LowerStackCell.replay_with_cell (ctx := r.ctx) r.regFacts r.narrowFacts r.hRoot
    (fun n hn => checkCellNode_sound r.ctx n x r.regFacts r.narrowFacts r.hKinds clean (hall n hn))
    start zero

open LowerStackCell LowerRefusal Proofs in
/-- `cell_sound` for a source run that reaches a refused syscall: the IR run is refused too. -/
theorem LowerProgramReplay.cell_refuses (r : LowerProgramReplay) (x : Input)
    (clean : LowerStackCell.CellClean r.target x)
    (start : x.hostState.stackSp = stackCell) (zero : Proofs.loadBytes x.initMem stackCell .b8 = 0)
    (hext : checkExternNodes r.ctx = true) (href : SourceRefuses r.monoProg r.rodata x) :
    ∃ fuel call, ProgramRefinement.runIRProg r.target CompileProofs.solanaSyscallSem fuel x.ptr x.initMem
      x.initStackSp x.rodataBase x.hostState = .refused call := by
  have hcov : checkNodeCoverage r.cert ((r.entryReplay :: r.helperReplays).map (·.label?)) = true := by
    simpa only [List.map_cons, r.hEntryLabel] using r.hCoverage
  have hall := List.all_eq_true.mp (all_nodes_of_replays (r.entryReplay :: r.helperReplays) hcov)
  exact LowerStackCell.refuses_with_cell (ctx := r.ctx) r.regFacts r.narrowFacts r.hRoot
    (fun n hn => checkCellNode_sound r.ctx n x r.regFacts r.narrowFacts r.hKinds clean (hall n hn))
    start zero clean hext href

/-- An accepted `validateCell` is enough for `cell_sound`: the certificate's parts follow from the one check. -/
theorem validateCell_sound {m : MonoProgram} {ro : MonoRodata} {p : Program} {cert : LowerCert}
    (h : LowerStackCell.validateCell m ro p cert = true) (x : Input) (clean : LowerStackCell.CellClean p x)
    (start : x.hostState.stackSp = stackCell) (zero : Proofs.loadBytes x.initMem stackCell .b8 = 0) :
    LowerRefinesCursorAt (LowerStackCell.cellPriv p.allocates) m ro p x := by
  simp only [LowerStackCell.validateCell, LowerStackCell.validateCellWith, LowerStackCell.validateCellFacts,
    LowerStackCell.checkCellNodes, Bool.and_eq_true] at h
  obtain ⟨⟨hRf, hNf⟩, ⟨⟨_, hRoot⟩, _⟩, hKinds, hNodes⟩ := h
  exact LowerStackCell.replay_with_cell (ctx := ⟨m, ro, p, cert⟩)
    ⟨_, hRf⟩ ⟨_, hNf⟩ hRoot
    (fun n hn => checkCellNode_sound _ n x ⟨_, hRf⟩ ⟨_, hNf⟩
      hKinds clean (List.all_eq_true.mp hNodes n hn))
    start zero

/-! ### Kernel-Checked Witnesses -/

private def mixUnitBody : MonoCode :=
  .cases 10 [(0, [], .letBind 11 (.ctor 0 [.erased, .erased]) (.ret 11))]
    (some (.letBind 12 (.ctor 0 []) (.letBind 13 (.ctor 0 [.var 12, .erased]) (.ret 13))))

private def mixUnitHelper : Func :=
  { name := "mixUnit", labelPrefix := "mixUnit", isEntry := false, params := #[0],
    blocks := #[⟨0, #[], #[], .brCmpImm .eq 0 0 1 #[] 2 #[]⟩,
      ⟨1, #[], #[.constImm 2 0, .constImm 3 0], .retTagWord 3 2⟩,
      ⟨2, #[], #[.constImm 4 0, .constImm 5 0], .retTagWord 5 4⟩] }

private def witnessEntry : MonoCode :=
  .letBind 1 (.app `mixUnit [.var 0])
    (.cases 1 [(0, [2, 3], .letBind 4 (.atom (.lit (.uint64 0))) (.ret 4)), (1, [2, 3], .ret 2)]
      none)

def cellWitnessSrc : MonoProgram :=
  ⟨`entry, [⟨`entry, [0], witnessEntry⟩, ⟨`mixUnit, [10], mixUnitBody⟩]⟩

def cellWitnessIR : Program :=
  { entry := { name := "entry", params := #[0], blocks := #[
      ⟨0, #[], #[.callTagWord 2 5 "mixUnit" #[0]], .brCmpImm .eq 2 0 1 #[] 2 #[]⟩,
      ⟨1, #[], #[.constImm 4 0], .ret 4⟩, ⟨2, #[], #[.mov 3 5], .ret 3⟩] },
    helpers := #[mixUnitHelper], rodata := ByteArray.empty }

def cellWitnessCert (arm0Pay : VarRep := .erased) : LowerCert :=
  let cont := match witnessEntry with | .letBind _ _ b => b | _ => .unreach
  { nodes := .ofArray #[⟨0, witnessEntry, ⟨none, 0, 0⟩, [(0, .reg 0)], [], some 0, .helperCall, [1, 6, 9], .direct none⟩,
     ⟨1, mixUnitBody, ⟨some "mixUnit", 0, 0⟩, [(10, .reg 0)], [], some 1, .control, [2, 4], .direct none⟩,
     ⟨2, .letBind 11 (.ctor 0 [.erased, .erased]) (.ret 11), ⟨some "mixUnit", 1, 0⟩,
       [(10, .reg 0)], [], some 1, .layout, [3], .direct none⟩,
     ⟨3, .ret 11, ⟨some "mixUnit", 1, 0⟩, [(11, .ctorTag 0 [arm0Pay, .erased])], [], some 1,
       .fallibleRet, List.range 12, .direct none⟩,
     ⟨4, .letBind 12 (.ctor 0 []) (.letBind 13 (.ctor 0 [.var 12, .erased]) (.ret 13)),
       ⟨some "mixUnit", 2, 0⟩, [(10, .reg 0)], [], some 1, .layout, [5], .direct none⟩,
     ⟨5, .letBind 13 (.ctor 0 [.var 12, .erased]) (.ret 13), ⟨some "mixUnit", 2, 0⟩,
       [(12, .ctorTag 0 [])], [], some 1, .layout, [11], .direct none⟩,
     ⟨6, cont, ⟨none, 1, 0⟩, [(1, .ctorTag 0 [.unitAny, .erased])], [], some 0, .control, [7], .direct none⟩,
     ⟨7, .letBind 4 (.atom (.lit (.uint64 0))) (.ret 4), ⟨none, 1, 0⟩,
       [(2, .unitAny), (3, .erased)], [], some 0, .val, [8], .direct none⟩,
     ⟨8, .ret 4, ⟨none, 1, 1⟩, [(4, .reg 4)], [], some 0, .ret, [], .direct none⟩,
     ⟨9, cont, ⟨none, 2, 1⟩, [(1, .ctorTag 1 [.reg 3, .erased])], [], some 0, .control, [10], .direct none⟩,
     ⟨10, .ret 2, ⟨none, 2, 1⟩, [(2, .reg 3), (3, .erased)], [], some 0, .ret, [], .direct none⟩,
     ⟨11, .ret 13, ⟨some "mixUnit", 2, 0⟩, [(13, .ctorTag 0 [.ctorTag 0 [], .erased])], [], some 1,
       .fallibleRet, List.range 12, .direct none⟩],
      entry := 0, helpers := #[⟨`mixUnit, "mixUnit", 1⟩] }

private def witnessRegFacts : CheckedRegFacts cellWitnessIR :=
  CheckedRegFacts.ofParts cellWitnessIR (computeRegFacts cellWitnessIR)
    (by decide) (by decide) [⟨mixUnitHelper, by decide, by decide⟩] rfl

private def witnessNarrowFacts : CheckedNarrowFacts cellWitnessIR :=
  CheckedNarrowFacts.ofParts cellWitnessIR (computeNarrowFacts cellWitnessIR)
    (by decide) (by decide) [⟨mixUnitHelper, by decide, by decide⟩] rfl

private def witnessCtx : LowerCtx :=
  ⟨cellWitnessSrc, [], cellWitnessIR, cellWitnessCert⟩

private theorem witnessEntry_nodes_valid :
    (funcNodes cellWitnessCert none).all
      (LowerStackCell.checkCellNode
        witnessRegFacts.cert witnessNarrowFacts.cert witnessCtx) = true := by decide

private theorem witnessHelper_nodes_valid :
    (funcNodes cellWitnessCert (some "mixUnit")).all
      (LowerStackCell.checkCellNode
        witnessRegFacts.cert witnessNarrowFacts.cert witnessCtx) = true := by decide

/-- A replay composing the entry and `mixUnit` independently. -/
def cellWitnessReplay : LowerProgramReplay :=
  { monoProg := cellWitnessSrc, rodata := [], target := cellWitnessIR,
    cert := cellWitnessCert, regFacts := witnessRegFacts, narrowFacts := witnessNarrowFacts,
    hMono := by decide, hCFG := by decide, hCertProg := by decide, hRodata := by decide,
    hKinds := by decide, hRoot := by decide, hLinks := by decide,
    entryReplay := ⟨none, witnessEntry_nodes_valid⟩,
    helperReplays := [⟨some "mixUnit", witnessHelper_nodes_valid⟩],
    hEntryLabel := rfl, hCoverage := by decide }

/-- The witness replay gives the refinement: the premises of `cell_sound` can be met. -/
theorem cellWitness_sound (x : Input) (start : x.hostState.stackSp = stackCell)
    (zero : Proofs.loadBytes x.initMem stackCell .b8 = 0) :
    LowerRefinesCursorAt (LowerStackCell.cellPriv cellWitnessIR.allocates) cellWitnessSrc [] cellWitnessIR x :=
  cellWitnessReplay.cell_sound x (LowerStackCell.CellClean.of_no_alloc (by decide)) start zero

private def externalFactsRegFacts : CheckedRegFacts cellWitnessIR :=
  CheckedRegFacts.ofParts cellWitnessIR []
    (by decide) (by decide) [⟨mixUnitHelper, by decide, by decide⟩] rfl

private def externalFactsNarrowFacts : CheckedNarrowFacts cellWitnessIR :=
  CheckedNarrowFacts.ofParts cellWitnessIR []
    (by decide) (by decide) [⟨mixUnitHelper, by decide, by decide⟩] rfl

private theorem externalFactsEntry_nodes_valid :
    (funcNodes cellWitnessCert none).all
      (LowerStackCell.checkCellNode
        externalFactsRegFacts.cert externalFactsNarrowFacts.cert witnessCtx) = true := by decide

private theorem externalFactsHelper_nodes_valid :
    (funcNodes cellWitnessCert (some "mixUnit")).all
      (LowerStackCell.checkCellNode
        externalFactsRegFacts.cert externalFactsNarrowFacts.cert witnessCtx) = true := by decide

/-- A replay with externally supplied empty fact tables, not `computeRegFacts` or `computeNarrowFacts`. -/
def externalFactsReplay : LowerProgramReplay :=
  { monoProg := cellWitnessSrc, rodata := [], target := cellWitnessIR,
    cert := cellWitnessCert, regFacts := externalFactsRegFacts,
    narrowFacts := externalFactsNarrowFacts,
    hMono := by decide, hCFG := by decide, hCertProg := by decide, hRodata := by decide,
    hKinds := by decide, hRoot := by decide, hLinks := by decide,
    entryReplay := ⟨none, externalFactsEntry_nodes_valid⟩,
    helperReplays := [⟨some "mixUnit", externalFactsHelper_nodes_valid⟩],
    hEntryLabel := rfl, hCoverage := by decide }

/-! ### Negative Kernel Checks (Corrupted Lowering Certificates Rejected) -/

/-- A corrupted helper return representation is rejected. -/
theorem negative_corrupted_cert_rejected :
    (funcNodes (cellWitnessCert (.reg 0)) (some "mixUnit")).all
      (LowerStackCell.checkCellNode
        witnessRegFacts.cert witnessNarrowFacts.cert ⟨cellWitnessSrc, [], cellWitnessIR, cellWitnessCert (.reg 0)⟩)
      = false := by decide

end LeanSVM.Compiler.LowerProgramReplay

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerProgramReplay.")
