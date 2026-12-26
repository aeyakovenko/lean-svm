import LeanSVM.Compiler.LowerABIEndToEnd
import LeanSVM.Compiler.LowerFactsReplay
import LeanSVM.Compiler.LowerRefusal
import LeanSVM.Compiler.LowerStackCell
import LeanSVM.Verify.Hygiene

/-!
Scalable per-function lowering validation replay (`LeanSVM.Compiler.LowerProgramReplay`).

Decomposes `validateLowerProgramABICert` (direct ABI) and
`validateLowerProgramABICursorScratchWith` (cursor-scratch ABI) into per-function lowering
witnesses (`LowerFunctionReplay`) and whole-program composition (`LowerProgramReplay`)
bundled with `CheckedRegFacts` and `CheckedNarrowFacts` from `LowerFactsReplay`.
Each function's certificate nodes are validated in their own kernel reduction and composed
without monolithic whole-program reduction, then lifted to `LowerRefinesOutsideAt` and
`LowerRefinesCursorAt`.
-/

namespace LeanSVM.Compiler.LowerProgramReplay

open LeanSVM SBPF Compiler LowerSource LowerSemantics LowerObservation
open LowerCertificate LowerIRBridge LowerProofs LowerHelperABI LowerABIEndToEnd LowerScratchObs
open LowerRegFacts LowerNarrowMask LowerFactsReplay

/-! ### Per-Function Lowering Replay (`LowerFunctionReplay`) -/

/-- Lowering validation mode supported by `LowerProgramReplay`. -/
inductive LowerReplayMode where
  | direct
  | cursorScratch
  /-- Programs with stack buffers (#173): the stack cell is the only private memory. -/
  | cell
  deriving DecidableEq, Repr

/-- Per-node lowering predicate selected by `LowerReplayMode`, matching the exact node check
    in `validateLowerProgramABICert` and `validateLowerProgramABICursorScratchWith`. -/
def replayNodePred (mode : LowerReplayMode) (tbl : ABITables) (outs : List OutSlotSummary)
    (rf : RegFactsCert) (nf : NarrowFactsCert) (ctx : LowerCtx) (n : LowerNode) : Bool :=
  match mode with
  | .direct =>
      validateLowerNodeABICertWithTbl tbl outs rf nf ctx n &&
        checkABICoreFactsCertWithTbl tbl outs rf nf ctx n
  | .cursorScratch =>
      checkCursorScratchNodeCertWithTbl tbl outs rf nf ctx n
  | .cell =>
      LowerStackCell.checkCellNode outs rf nf ctx n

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
structure LowerProgramReplay (mode : LowerReplayMode) where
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
    (replayNodePred mode (buildABITables ⟨monoProg, rodata, target, cert⟩)
      (helperOutSummaries target narrowFacts.cert)
      regFacts.cert narrowFacts.cert ⟨monoProg, rodata, target, cert⟩)
  helperReplays : List (LowerFunctionReplay cert
    (replayNodePred mode (buildABITables ⟨monoProg, rodata, target, cert⟩)
      (helperOutSummaries target narrowFacts.cert)
      regFacts.cert narrowFacts.cert ⟨monoProg, rodata, target, cert⟩))
  hEntryLabel : entryReplay.label? = none
  hCoverage : checkNodeCoverage cert (none :: helperReplays.map (·.label?)) = true

/-- Lowering context induced by a `LowerProgramReplay`. -/
def LowerProgramReplay.ctx {mode : LowerReplayMode} (r : LowerProgramReplay mode) : LowerCtx :=
  ⟨r.monoProg, r.rodata, r.target, r.cert⟩

/-- **Direct-ABI Validation Composition (`LowerProgramReplay.direct_validate`)**:
    Proves `validateLowerProgramABICert = true` from decomposed per-function replays and
    `CheckedRegFacts` / `CheckedNarrowFacts` without monolithic reduction. -/
theorem LowerProgramReplay.direct_validate (r : LowerProgramReplay .direct) :
    validateLowerProgramABICert r.regFacts.cert r.narrowFacts.cert
      r.monoProg r.rodata r.target r.cert .exactHost = true := by
  unfold validateLowerProgramABICert
  dsimp only
  simp only [Bool.and_eq_true, Bool.or_eq_true]
  refine ⟨⟨r.regFacts.hCheck, Or.inr r.narrowFacts.hCheck⟩, Or.inr ?_⟩
  refine ⟨⟨⟨⟨⟨⟨⟨r.hMono, r.hCFG⟩, r.hCertProg⟩, r.hRodata⟩, r.hKinds⟩, r.hRoot⟩, r.hLinks⟩, ?_⟩
  have hCov :
      checkNodeCoverage r.cert ((r.entryReplay :: r.helperReplays).map (·.label?)) = true := by
    simpa only [List.map_cons, r.hEntryLabel] using r.hCoverage
  exact all_nodes_of_replays (r.entryReplay :: r.helperReplays) hCov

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
        ∃ j ∈ n.succs, ∃ n' ks' ic' cs', ctx.cert.nodes[j]? = some n' ∧
          StackSegs ctx.target (ic :: cs) (ic' :: cs') ∧
          StateRelWith LowerABIEndToEnd.abiK ctx n' ks' x
            (.running code' env' k' mc') ic' cs')) :
    (∀ y, MonoStep ctx.source ctx.rodata ms (.halted y) →
      ∃ ic' z, IRSegs ctx.target ic ic' ∧ ic'.Ret z.retCode z.finalMem z.finalHost ∧
        ObsEq x y z) ∧
    (∀ code' env' k' mc', MonoStep ctx.source ctx.rodata ms (.running code' env' k' mc') →
      ∃ j ∈ n.succs, ∃ n' ks' ic' cs', ctx.cert.nodes[j]? = some n' ∧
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
    (h : checkNarrowNodeCertWith (helperOutSummaries ctx.target nf.cert) nf.cert ctx n = true) :
    NodeSimulationWith (certifiedCertK rf.cert nf.cert) (ABIInvariant ctx) ctx n := by
  intro ks x ms ic cs hr _
  obtain ⟨hrC, hnf⟩ := withNarrowFactsCert_rel.mp hr
  obtain ⟨hrA, hrf⟩ := withRegFactsCert_rel.mp hrC
  have hrA0 := hrA
  obtain ⟨_, _, _, _, _, _, _, _, hf, hb, ⟨blk, hblk, hstmts⟩, _⟩ := hrA0
  have hhere : FactsHold (regFactsAtLocNarrowWith (helperOutSummaries ctx.target nf.cert)
      ctx.target nf.cert n.irLoc) ic.st :=
    cursor_regFactsAtLocNarrow (hnf.1 ic List.mem_cons_self) hf hb hblk hstmts
  apply lift_step_cert (rf := rf) (nf := nf) hrf hnf
  unfold checkNarrowNodeCertWith at h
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
        · obtain ⟨⟨hjmp, hsafe⟩, hpend⟩ := by
            simpa only [Bool.and_eq_true] using hj
          refine LowerControl.checkJmpFacts_step
            (fun {s x ic k ks cs tb tgt irArgs} hhl hflow hat hfind hstep hk => ?_)
            hcode hjmp hrA hhere
          unfold LowerABIEndToEnd.abiK abiScopedK at hk ⊢
          rw [hhl, hflow.1]
          apply ABIFramesScoped.transport hk (.single_checked hpend hat hstep)
          intro sg hsg
          have hnotmem : sg.out ∉ tb.params.toList := by
            have hfu := hat.1
            unfold OrdinaryLift.checkJumpSafe at hsafe
            rw [hsg, hfu] at hsafe
            exact of_decide_eq_true (List.all_eq_true.mp hsafe _ (List.mem_of_find?_eq_some hfind))
          have hav : ∀ pr ∈ tb.params.toList, LowerValue.avoids pr (.reg sg.out) = true := by
            intro pr hpr
            have hne : pr ≠ sg.out := fun he => hnotmem (he ▸ hpr)
            simpa [LowerValue.avoids] using hne
          exact (LowerControl.matches_bbp _ _ _ hav (v := .scalar (ic.st.vregs sg.out)) rfl).symm
      · obtain ⟨⟨hjmp, hsafe⟩, hcsafe⟩ := by
          simpa only [Bool.and_eq_true] using hjc
        refine LowerControl.checkJmpConstFacts_step
          (fun {blk idx ic0 d w rest k0} hba hge hlt hget hat hstep hk => ?_)
          (fun hk => hk)
          (fun {blk s x ic0 k0 ks cs tb tgt irArgs} hba hlt hhl hflow hat hfind hstep hk => ?_)
          hcode hjmp hrA hhere
        · unfold checkJmpConstABISafe at hcsafe
          rw [hba] at hcsafe
          obtain ⟨hout, hpendAll⟩ := Bool.and_eq_true_iff.mp hcsafe
          have hoffMem : idx - n.irLoc.stmtIdx ∈
              List.range (blk.stmts.size - n.irLoc.stmtIdx + 1) := by
            rw [List.mem_range]
            omega
          have hpend : pendingNotAt ctx n.kont.site { n.irLoc with stmtIdx := idx } = true := by
            have hp := List.all_eq_true.mp hpendAll _ hoffMem
            have heq : n.irLoc.stmtIdx + (idx - n.irLoc.stmtIdx) = idx := by omega
            simpa only [heq] using hp
          unfold LowerABIEndToEnd.abiK abiScopedK at hk ⊢
          apply ABIFramesScoped.transport hk (.single_checked hpend hat hstep)
          intro sg hsg
          rw [hsg] at hout
          have hmem : Stmt.constImm d w ∈ blk.stmts.toList.drop n.irLoc.stmtIdx := by
            have hidx : (blk.stmts.toList.drop n.irLoc.stmtIdx)[idx - n.irLoc.stmtIdx]? =
                some (.constImm d w) := by
              rw [List.getElem?_drop]
              have heq : n.irLoc.stmtIdx + (idx - n.irLoc.stmtIdx) = idx := by omega
              simpa only [heq] using hget
            exact List.mem_of_getElem? hidx
          have hne : d ≠ sg.out := by
            have hd := List.all_eq_true.mp hout _ hmem
            simpa using hd
          simp [IRState.setVReg, hne.symm]
        · unfold checkJmpConstABISafe at hcsafe
          rw [hba] at hcsafe
          obtain ⟨_, hpendAll⟩ := Bool.and_eq_true_iff.mp hcsafe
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
          apply ABIFramesScoped.transport hk (.single_checked hpend hat hstep)
          intro sg hsg
          have hnotmem : sg.out ∉ tb.params.toList := by
            have hfu : n.irLoc.func? ctx.target = some ic0.func := by
              simpa [IRLoc.func?] using hat.1
            unfold OrdinaryLift.checkJumpSafe at hsafe
            rw [hsg, hfu] at hsafe
            exact of_decide_eq_true (List.all_eq_true.mp hsafe _ (List.mem_of_find?_eq_some hfind))
          have hav : ∀ pr ∈ tb.params.toList, LowerValue.avoids pr (.reg sg.out) = true := by
            intro pr hpr
            have hne : pr ≠ sg.out := fun he => hnotmem (he ▸ hpr)
            simpa [LowerValue.avoids] using hne
          exact (LowerControl.matches_bbp _ _ _ hav (v := .scalar (ic0.st.vregs sg.out)) rfl).symm
  · exact InlineLift.checkJoinedStepReturnFacts_step h hrA hhere

private theorem checkReturnABIFactsCert_sound (ctx : LowerCtx) (n : LowerNode)
    (rf : CheckedRegFacts ctx.target) (nf : CheckedNarrowFacts ctx.target)
    (_hg : checkBaseABI ctx n = true)
    (h : LowerReturn.checkReturnFacts (atLoc ctx.target rf.cert n.irLoc) ctx n = true) :
    NodeSimulationWith (certifiedCertK rf.cert nf.cert) (ABIInvariant ctx) ctx n := by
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
    have hcs := (LowerHelperABI.abi_empty hfr).2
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
    (hkind : checkFunctionKinds ctx.target = true) (hn : n ∈ ctx.cert.nodes.toList)
    (h : checkABICoreFactsCertWith (helperOutSummaries ctx.target nf.cert)
      rf.cert nf.cert ctx n = true) :
    NodeSimulationWith (certifiedCertK rf.cert nf.cert) (ABIInvariant ctx) ctx n := by
  unfold checkABICoreFactsCertWith at h
  obtain hstd | hnarr := Bool.or_eq_true_iff.mp h
  · obtain hold | hret := Bool.or_eq_true_iff.mp hstd
    · obtain ho | hf := Bool.or_eq_true_iff.mp hold
      · obtain ho | hr := Bool.or_eq_true_iff.mp ho
        · exact nf.lift_simulation (rf.lift_simulation (checkABICore_sound ctx n hkind hn ho))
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
    · obtain hret0 | hrf := Bool.or_eq_true_iff.mp hret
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

/-- **Generalized Direct-ABI Soundness with External Fact Tables (Pointwise)**:
    Accepts any externally supplied `CheckedRegFacts` and `CheckedNarrowFacts` validated via
    `LowerFactsReplay`, without requiring definitional equality with `computeRegFacts` or
    `computeNarrowFacts`. -/
theorem validateLowerProgramABI_sound_at_with_facts (m : MonoProgram) (ro : MonoRodata)
    (p : Program) (cert : LowerCert)
    (rf : CheckedRegFacts p) (nf : CheckedNarrowFacts p)
    (priv : Input → Ptr → Prop) (x : Input)
    (h : validateLowerProgramABICert rf.cert nf.cert m ro p cert .exactHost = true)
    (hscratch : ReachableScratchAt priv ⟨m, ro, p, cert⟩ x)
    (haccess : ∀ s, MonoStepStar m ro (MonoState.init m x) s →
      LowerMemory.LoadsOutsidePrivate { x with privateRegion := priv x } s) :
    LowerRefinesOutsideAt priv m ro p x := by
  intro y hsource
  unfold validateLowerProgramABICert at h
  obtain ⟨⟨_, _⟩, h⟩ := by simpa only [Bool.and_eq_true] using h
  obtain hlegacy | habi := Bool.or_eq_true_iff.mp h
  · exact lowerRefines_weaken
      (LowerEndToEnd.validateLowerProgram_sound m ro p cert hlegacy) priv x y hsource
  · simp only [Bool.and_eq_true, List.all_eq_true] at habi
    obtain ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hkind⟩, hroot⟩, hlinks⟩, hnodes⟩ := habi
    let ctx : LowerCtx := ⟨m, ro, p, cert⟩
    have hentry : EntryRelWith (certifiedCertK rf.cert nf.cert) ctx :=
      nf.lift_entry (ctx := ctx)
        (rf.lift_entry (ctx := ctx) (checkRootBindingABI_sound m ro p cert hroot))
    have hsim : ∀ n ∈ cert.nodes.toList,
        NodeSimulationWith (certifiedCertK rf.cert nf.cert) (ABIInvariant ctx) ctx n := by
      intro n hn
      have hc := (hnodes n hn).2
      rw [checkABICoreFactsCertWithTbl_build (helperOutSummaries p nf.cert)
        rf.cert nf.cert ctx n .exactHost] at hc
      exact checkABICoreFactsCert_sound ctx n rf nf hkind hn hc
    let xa : Input := { x with privateRegion := priv x }
    have _hgraph := checkNodeLinksABI_graph ctx hlinks
    obtain ⟨z, hz, ho⟩ := simulation_compose_with
      (certifiedCertK_empty (rf := rf.cert) (nf := nf.cert))
      (ABIInvariant ctx) ctx hentry hsim xa y hsource
      (fun state hs => ⟨hscratch state hs, haccess state hs⟩)
    exact ⟨z, hz, ho⟩

/-- **Generalized Direct-ABI Soundness with External Fact Tables (Universal)**:
    Accepts externally supplied `CheckedRegFacts` and `CheckedNarrowFacts` validated via
    `LowerFactsReplay`, without requiring definitional equality with `computeRegFacts` or
    `computeNarrowFacts`. -/
theorem validateLowerProgramABI_sound_with_facts (m : MonoProgram) (ro : MonoRodata)
    (p : Program) (cert : LowerCert)
    (rf : CheckedRegFacts p) (nf : CheckedNarrowFacts p)
    (priv : Input → Ptr → Prop)
    (h : validateLowerProgramABICert rf.cert nf.cert m ro p cert .exactHost = true)
    (hscratch : ReachableScratch priv ⟨m, ro, p, cert⟩)
    (haccess : ∀ x s, MonoStepStar m ro (MonoState.init m x) s →
      LowerMemory.LoadsOutsidePrivate { x with privateRegion := priv x } s) :
    LowerRefinesOutside priv m ro p :=
  fun x => validateLowerProgramABI_sound_at_with_facts m ro p cert rf nf priv x h
    (hscratch x) (haccess x)

/-- **Direct-ABI Soundness via External Facts (`LowerProgramReplay.direct_sound_checked`)**:
    Lifts any direct-ABI `LowerProgramReplay` directly to `LowerRefinesOutsideAt` using its
    externally validated `regFacts` / `narrowFacts` without requiring equality with
    `computeRegFacts` or `computeNarrowFacts`. -/
theorem LowerProgramReplay.direct_sound_checked (r : LowerProgramReplay .direct)
    (priv : Input → Ptr → Prop) (x : Input)
    (hscratch : ReachableScratchAt priv r.ctx x)
    (haccess : ∀ s, MonoStepStar r.monoProg r.rodata (MonoState.init r.monoProg x) s →
      LowerMemory.LoadsOutsidePrivate { x with privateRegion := priv x } s) :
    LowerRefinesOutsideAt priv r.monoProg r.rodata r.target x :=
  validateLowerProgramABI_sound_at_with_facts r.monoProg r.rodata r.target r.cert
    r.regFacts r.narrowFacts priv x r.direct_validate hscratch haccess

/-- Universal direct-ABI soundness via externally validated `regFacts` / `narrowFacts`. -/
theorem LowerProgramReplay.direct_sound_all_checked (r : LowerProgramReplay .direct)
    (priv : Input → Ptr → Prop)
    (hscratch : ReachableScratch priv r.ctx)
    (haccess : ∀ x s, MonoStepStar r.monoProg r.rodata (MonoState.init r.monoProg x) s →
      LowerMemory.LoadsOutsidePrivate { x with privateRegion := priv x } s) :
    LowerRefinesOutside priv r.monoProg r.rodata r.target :=
  validateLowerProgramABI_sound_with_facts r.monoProg r.rodata r.target r.cert
    r.regFacts r.narrowFacts priv r.direct_validate hscratch haccess

/-- Bridge from `LowerProgramReplay.direct_validate` to `validateLowerProgramABI = true`. -/
theorem LowerProgramReplay.direct_validate_abi (r : LowerProgramReplay .direct)
    (hNoAlloc : certHasStackAlloc r.cert = false)
    (hRf : r.regFacts.cert = computeRegFacts r.target)
    (hNf : r.narrowFacts.cert = [] ∨ r.narrowFacts.cert = computeNarrowFacts r.target) :
    validateLowerProgramABI r.monoProg r.rodata r.target r.cert .exactHost = true := by
  unfold validateLowerProgramABI
  simp only [hNoAlloc, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true]
  have hv := r.direct_validate
  rw [hRf] at hv
  rcases hNf with hNil | hComp
  · rw [hNil] at hv
    exact Or.inl hv
  · rw [hComp] at hv
    exact Or.inr hv

/-- **Direct-ABI Soundness (`LowerProgramReplay.direct_sound`)**:
    Lifts a direct-ABI `LowerProgramReplay` directly to `LowerRefinesOutsideAt`. -/
theorem LowerProgramReplay.direct_sound (r : LowerProgramReplay .direct)
    (_hNoAlloc : certHasStackAlloc r.cert = false)
    (_hRf : r.regFacts.cert = computeRegFacts r.target)
    (_hNf : r.narrowFacts.cert = [] ∨ r.narrowFacts.cert = computeNarrowFacts r.target)
    (priv : Input → Ptr → Prop) (x : Input)
    (hscratch : ReachableScratchAt priv r.ctx x)
    (haccess : ∀ s, MonoStepStar r.monoProg r.rodata (MonoState.init r.monoProg x) s →
      LowerMemory.LoadsOutsidePrivate { x with privateRegion := priv x } s) :
    LowerRefinesOutsideAt priv r.monoProg r.rodata r.target x :=
  r.direct_sound_checked priv x hscratch haccess

/-- Universal direct-ABI soundness over all runtime inputs. -/
theorem LowerProgramReplay.direct_sound_all (r : LowerProgramReplay .direct)
    (_hNoAlloc : certHasStackAlloc r.cert = false)
    (_hRf : r.regFacts.cert = computeRegFacts r.target)
    (_hNf : r.narrowFacts.cert = [] ∨ r.narrowFacts.cert = computeNarrowFacts r.target)
    (priv : Input → Ptr → Prop)
    (hscratch : ReachableScratch priv r.ctx)
    (haccess : ∀ x s, MonoStepStar r.monoProg r.rodata (MonoState.init r.monoProg x) s →
      LowerMemory.LoadsOutsidePrivate { x with privateRegion := priv x } s) :
    LowerRefinesOutside priv r.monoProg r.rodata r.target :=
  r.direct_sound_all_checked priv hscratch haccess

/-- **Cursor-Scratch Validation Composition (`LowerProgramReplay.cursor_validate`)**:
    Proves `validateLowerProgramABICursorScratchWith = true` from decomposed per-function
    replays and `CheckedRegFacts` / `CheckedNarrowFacts` without monolithic reduction. -/
theorem LowerProgramReplay.cursor_validate (r : LowerProgramReplay .cursorScratch) :
    validateLowerProgramABICursorScratchWith r.regFacts.cert r.narrowFacts.cert
      r.monoProg r.rodata r.target r.cert = true := by
  unfold validateLowerProgramABICursorScratchWith checkScratchFrames
  dsimp only
  simp only [Bool.and_eq_true, Bool.or_eq_true]
  refine ⟨⟨r.regFacts.hCheck, Or.inr r.narrowFacts.hCheck⟩, Or.inl ?_⟩
  refine ⟨⟨⟨⟨⟨⟨⟨r.hMono, r.hCFG⟩, r.hCertProg⟩, r.hRodata⟩, r.hKinds⟩, r.hRoot⟩, r.hLinks⟩, ?_⟩
  have hCov :
      checkNodeCoverage r.cert ((r.entryReplay :: r.helperReplays).map (·.label?)) = true := by
    simpa only [List.map_cons, r.hEntryLabel] using r.hCoverage
  exact all_nodes_of_replays (r.entryReplay :: r.helperReplays) hCov

/-- Bridge from `LowerProgramReplay.cursor_validate` to
    `validateLowerProgramABICursorScratch = true`. -/
theorem LowerProgramReplay.cursor_validate_abi (r : LowerProgramReplay .cursorScratch)
    (hRf : r.regFacts.cert = computeRegFacts r.target)
    (hNf : r.narrowFacts.cert = computeNarrowFacts r.target) :
    validateLowerProgramABICursorScratch r.monoProg r.rodata r.target r.cert = true := by
  unfold validateLowerProgramABICursorScratch
  rw [← hRf, ← hNf]
  exact r.cursor_validate

private def CertScratchRel (rf : RegFactsCert) (nf : NarrowFactsCert)
    (priv : Input → Ptr → Prop) (ctx : LowerCtx) (n : LowerNode)
    (ks : List CallFrameRel) (x : Input) (ms : MonoState)
    (ic : IRCursor) (cs : List IRCursor) : Prop :=
  LowerCursorDisplaced.ScratchRel priv ctx n ks x ms ic cs ∧
    StackFactsOk ctx.target rf (ic :: cs) ∧
    StackNarrowFactsOk ctx.target nf (ic :: cs)

private def CertScratchNodeSim (rf : RegFactsCert) (nf : NarrowFactsCert)
    (priv : Input → Ptr → Prop) (ctx : LowerCtx) (n : LowerNode) : Prop :=
  ∀ ks x ms ic cs, CertScratchRel rf nf priv ctx n ks x ms ic cs →
    LowerCursorDisplaced.BoundaryABIInvariant ctx { x with privateRegion := priv x } ms →
    AllocationReadyCert rf ctx x ms →
    LowerCursorDisplaced.DisplacedClockReady priv ctx x ms →
    (∀ y, MonoStep ctx.source ctx.rodata ms (.halted y) →
      ∃ ic' z, IRSegs ctx.target ic ic' ∧ ic'.Ret z.retCode z.finalMem z.finalHost ∧
        CursorObsEqOutside priv x y z) ∧
    ((∀ code env k mc, MonoStep ctx.source ctx.rodata ms (.running code env k mc) →
        ∃ j ∈ n.succs, ∃ n' ks' ic' cs', ctx.cert.nodes[j]? = some n' ∧
          StackSegs ctx.target (ic :: cs) (ic' :: cs') ∧
          CertScratchRel rf nf priv ctx n' ks' x (.running code env k mc) ic' cs') ∨
     (∃ kMid mid', 0 < kMid ∧ LowerCursorDisplaced.MonoStepN ctx.source ctx.rodata kMid ms mid' ∧
        ∃ j ∈ n.succs, ∃ n' ks' ic' cs', ctx.cert.nodes[j]? = some n' ∧
          StackSegs ctx.target (ic :: cs) (ic' :: cs') ∧
          CertScratchRel rf nf priv ctx n' ks' x mid' ic' cs'))

private theorem lift_scratch_cert {priv ctx n} {rf : CheckedRegFacts ctx.target}
    {nf : CheckedNarrowFacts ctx.target}
    (h : ∀ ks x ms ic cs, LowerCursorDisplaced.ScratchRel priv ctx n ks x ms ic cs →
      StackFactsOk ctx.target rf.cert (ic :: cs) →
      LowerCursorDisplaced.BoundaryABIInvariant ctx { x with privateRegion := priv x } ms →
      AllocationReadyCert rf.cert ctx x ms →
      LowerCursorDisplaced.DisplacedClockReady priv ctx x ms →
      (∀ y, MonoStep ctx.source ctx.rodata ms (.halted y) →
        ∃ ic' z, IRSegs ctx.target ic ic' ∧ ic'.Ret z.retCode z.finalMem z.finalHost ∧
          CursorObsEqOutside priv x y z) ∧
      ((∀ code env k mc, MonoStep ctx.source ctx.rodata ms (.running code env k mc) →
          ∃ j ∈ n.succs, ∃ n' ks' ic' cs', ctx.cert.nodes[j]? = some n' ∧
            StackSegs ctx.target (ic :: cs) (ic' :: cs') ∧
            LowerCursorDisplaced.ScratchRel priv ctx n' ks' x (.running code env k mc) ic' cs') ∨
       (∃ kMid mid', 0 < kMid ∧ LowerCursorDisplaced.MonoStepN ctx.source ctx.rodata kMid ms mid' ∧
          ∃ j ∈ n.succs, ∃ n' ks' ic' cs', ctx.cert.nodes[j]? = some n' ∧
            StackSegs ctx.target (ic :: cs) (ic' :: cs') ∧
            LowerCursorDisplaced.ScratchRel priv ctx n' ks' x mid' ic' cs'))) :
    CertScratchNodeSim rf.cert nf.cert priv ctx n := by
  intro ks x ms ic cs ⟨hsr, hrf, hnf⟩ habi hready hclock
  obtain ⟨hh, hnext⟩ := h ks x ms ic cs hsr hrf habi hready hclock
  refine ⟨hh, ?_⟩
  rcases hnext with h1 | ⟨kMid, mid', hpos, hmulti, j, hj, n', ks', ic', cs', hnode, hseg, hsr'⟩
  · left
    intro code env k mc hstep
    obtain ⟨j, hj, n', ks', ic', cs', hnode, hseg, hsr'⟩ := h1 code env k mc hstep
    exact ⟨j, hj, n', ks', ic', cs', hnode, hseg, hsr',
      StackSegs_preserves_facts rf.hCheck hseg hrf,
      StackSegs_preserves_narrowFacts nf.hCheck hseg hnf⟩
  · right
    exact ⟨kMid, mid', hpos, hmulti, j, hj, n', ks', ic', cs', hnode, hseg, hsr',
      StackSegs_preserves_facts rf.hCheck hseg hrf,
      StackSegs_preserves_narrowFacts nf.hCheck hseg hnf⟩

private theorem cert_scratch_ordinary {priv ctx n} {rf : CheckedRegFacts ctx.target}
    {nf : CheckedNarrowFacts ctx.target}
    (hsim : NodeSimulationWith (certifiedCertK rf.cert nf.cert) (ABIInvariant ctx) ctx n)
    (hn : n ∈ ctx.cert.nodes.toList)
    (hsafe : LowerStackAlloc.Cursor.SafeCode n.srcCode) :
    CertScratchNodeSim rf.cert nf.cert priv ctx n := by
  intro ks x ms ic cs ⟨⟨code, env, k, mc, hms, _, hrC⟩, hrf, hnf⟩ habi _ _
  obtain ⟨hrA, hcompF⟩ := withFacts_rel.mp hrC
  have hcode : code = n.srcCode := by
    obtain ⟨c, e, kont, mach, he, hc, _⟩ := hrA
    cases he
    exact hc
  subst ms
  have habiFull : ABIInvariant ctx { x with privateRegion := priv x } (.running code env k mc) :=
    ⟨habi.1, (habi.2 ⟨n, hn, env, k, mc, hcode ▸ rfl⟩).1⟩
  have habi' : ABIInvariant ctx { x with privateRegion := priv x }
      (.running code env k (LowerStackAlloc.Cursor.rebaseMach ic.env.stackSp mc)) :=
    (LowerCursorScratch.cursor_abiInvariant_rebase ctx { x with privateRegion := priv x }
      ic.env.stackSp code env k mc).mp habiFull
  obtain ⟨hh, hnext⟩ := hsim ks { x with privateRegion := priv x } _ ic cs
    (withNarrowFactsCert_rel.mpr ⟨withRegFactsCert_rel.mpr ⟨hrA, hrf⟩, hnf⟩) habi'
  constructor
  · intro y hstep
    obtain ⟨ic', z, hseg, hret, ho⟩ := hh (LowerStackAlloc.Cursor.rebaseOutput ic.env.stackSp y)
      (LowerStackAlloc.Cursor.step_rebase _ (hcode ▸ hsafe) hstep)
    exact ⟨ic', z, hseg, hret,
      LowerCursorScratch.cursor_obs_outside_of_rebase priv x ic.env.stackSp y z ho⟩
  · left
    intro code' env' k' mc' hstep
    obtain ⟨j, hj, n', ks', ic', cs', hnode, hseg, hrN'⟩ :=
      hnext code' env' k' (LowerStackAlloc.Cursor.rebaseMach ic.env.stackSp mc')
        (LowerStackAlloc.Cursor.step_rebase _ (hcode ▸ hsafe) hstep)
    obtain ⟨hrR', hnf'⟩ := withNarrowFactsCert_rel.mp hrN'
    obtain ⟨hrA', hrf'⟩ := withRegFactsCert_rel.mp hrR'
    have hsp : ic'.env.stackSp = ic.env.stackSp := by
      obtain ⟨c, e, kont, mach, he, _, _, _, _, _, _, _, hh0, _⟩ := hrA'
      cases he
      have hs := congrArg CompileProofs.SvmMeta.stackSp hh0
      exact hs
    refine ⟨j, hj, n', ks', ic', cs', hnode, hseg, ?_, hrf', hnf'⟩
    apply LowerCursorDisplaced.scratchRel_of_rebased
    rw [hsp]
    exact withFacts_rel.mpr ⟨hrA', StackSegs_preserves_facts (compute_checked ctx.target) hseg hcompF⟩

private theorem checkCursorScratchNodeCert_sound {priv : Input → Ptr → Prop} {ctx n}
    (rf : CheckedRegFacts ctx.target) (nf : CheckedNarrowFacts ctx.target)
    (hkind : checkFunctionKinds ctx.target = true) (hn : n ∈ ctx.cert.nodes.toList)
    (h : checkCursorScratchNodeCertWithOuts (helperOutSummaries ctx.target nf.cert)
      rf.cert nf.cert ctx n = true) :
    CertScratchNodeSim rf.cert nf.cert priv ctx n := by
  unfold checkCursorScratchNodeCertWithOuts at h
  obtain h1 | habi := Bool.or_eq_true_iff.mp h
  · obtain h2 | halloc := Bool.or_eq_true_iff.mp h1
    · obtain h3 | hdisp := Bool.or_eq_true_iff.mp h2
      · obtain h4 | hbr := Bool.or_eq_true_iff.mp h3
        · obtain hlsj | hhdr := Bool.or_eq_true_iff.mp h4
          · exact lift_scratch_cert (rf := rf) (nf := nf)
              (fun ks x ms ic cs hsr _ habi _ _ =>
                LowerCursorHeader.loopScalarJoinReturn_sim_core hn hlsj ks x ms ic cs hsr habi)
          · exact lift_scratch_cert (rf := rf) (nf := nf)
              (fun ks x ms ic cs hsr hrf habi _ _ =>
                let ⟨hh, hnext⟩ := LowerCursorHeader.recursiveScalarHeaderCert_sim rf.cert rf.hCheck
                  hn hhdr ks x ms ic cs hsr hrf habi
                ⟨hh, Or.inl hnext⟩)
        · exact lift_scratch_cert (rf := rf) (nf := nf)
            (fun ks x ms ic cs hsr hrf _ _ hclock =>
              LowerCursorDisplacedBranched.branchedClock_sim_cert rf.cert hn hbr
                ks x ms ic cs hsr hrf hclock)
      · exact lift_scratch_cert (rf := rf) (nf := nf)
          (fun ks x ms ic cs hsr hrf _ _ hclock =>
            LowerCursorDisplaced.displacedClock_sim_cert rf.cert hn hdisp
              ks x ms ic cs hsr hrf hclock)
    · exact lift_scratch_cert (rf := rf) (nf := nf)
        (fun ks x ms ic cs hsr hrf _ hready _ =>
          let ⟨hh, hnext⟩ := allocationABI_core_cert rf.cert hn halloc ks x ms ic cs hsr hrf hready
          ⟨hh, Or.inl hnext⟩)
  · obtain ⟨hsafe, hcore⟩ := Bool.and_eq_true_iff.mp habi
    obtain habiCore | hsys := Bool.or_eq_true_iff.mp hcore
    · exact cert_scratch_ordinary (rf := rf) (nf := nf)
        (checkABICoreFactsCert_sound ctx n rf nf hkind hn habiCore) hn (of_decide_eq_true hsafe)
    · exact lift_scratch_cert (rf := rf) (nf := nf)
        (fun ks x ms ic cs hsr _ habi _ _ =>
          LowerCursorDisplaced.checkSafeSyscallABI_scratch_sim_core hn (of_decide_eq_true hsafe) hsys
            ks x ms ic cs hsr habi)

private theorem cert_scratch_star (rf : RegFactsCert) (nf : NarrowFactsCert)
    (priv : Input → Ptr → Prop) (ctx : LowerCtx)
    (hsim : ∀ n ∈ ctx.cert.nodes.toList, CertScratchNodeSim rf nf priv ctx n) :
    ∀ k ms y n ks x ic cs,
      LowerCursorDisplaced.MonoStepN ctx.source ctx.rodata k ms (.halted y) →
      n ∈ ctx.cert.nodes.toList →
      CertScratchRel rf nf priv ctx n ks x ms ic cs →
      StackGood ctx.target (ic :: cs) →
      (∀ s, MonoStepStar ctx.source ctx.rodata ms s →
        LowerCursorDisplaced.BoundaryABIInvariant ctx { x with privateRegion := priv x } s) →
      (∀ s, MonoStepStar ctx.source ctx.rodata ms s → AllocationReadyCert rf ctx x s) →
      (∀ s, MonoStepStar ctx.source ctx.rodata ms s →
        LowerCursorDisplaced.DisplacedClockReady priv ctx x s) →
      ∃ ic' z, IRSegs ctx.target (bottom ic cs) ic' ∧
        ic'.Ret z.retCode z.finalMem z.finalHost ∧ CursorObsEqOutside priv x y z := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro ms y n ks x ic cs hsteps hn hr hg habi hready hclock
    obtain ⟨hh, hnext⟩ := hsim n hn ks x ms ic cs hr
      (habi ms (.refl _)) (hready ms (.refl _)) (hclock ms (.refl _))
    cases hsteps with
    | zero =>
      obtain ⟨⟨code, env, k', mc, hms, _⟩, _⟩ := hr
      cases hms
    | @succ k' _ mid _ hs hrest =>
      rcases hnext with h1step | ⟨kMid, mid', hpos, hmulti, j, _, n', ks', ic', cs', hn', hseg, hr'⟩
      · cases mid with
        | halted o =>
          have ho : o = y := by
            cases hrest with
            | zero => rfl
            | succ h _ => cases h
          subst o
          have hcs : cs = [] := by
            obtain ⟨⟨code, env, kont, mc, hms, _, hsr⟩, _⟩ := hr
            obtain ⟨c, e, kt, mach, he, _, hk, _⟩ := hsr
            cases he
            subst ms
            cases hs
            exact (withFacts_empty LowerABIEndToEnd.abi_empty hk).2
          subst cs
          exact hh y hs
        | trapped =>
          cases hrest with
          | succ h _ => cases h
        | running code env kont mc =>
          obtain ⟨j, _, n', ks', ic', cs', hn', hseg, hr'⟩ := h1step code env kont mc hs
          have hmem : n' ∈ ctx.cert.nodes.toList :=
            Array.mem_toList_iff.mpr (Array.mem_of_getElem? hn')
          obtain ⟨hg', hbot⟩ := hseg.good_bottom hg
          obtain ⟨last, z, hrun, hret, ho⟩ := ih k' (Nat.lt_succ_self k')
            (.running code env kont mc) y n' ks' x ic' cs' hrest hmem hr' hg'
            (fun s h => habi s (.step hs h))
            (fun s h => hready s (.step hs h))
            (fun s h => hclock s (.step hs h))
          exact ⟨last, z, (hbot ic cs ic' cs' rfl rfl).trans hrun, hret, ho⟩
      · obtain ⟨_, hrem⟩ := LowerCursorDisplaced.monoStepN_prefix_halted hmulti (.succ hs hrest)
        have hlt : k' + 1 - kMid < k' + 1 := Nat.sub_lt (Nat.succ_pos k') hpos
        have hmem : n' ∈ ctx.cert.nodes.toList :=
          Array.mem_toList_iff.mpr (Array.mem_of_getElem? hn')
        obtain ⟨hg', hbot⟩ := hseg.good_bottom hg
        have hstarMid : MonoStepStar ctx.source ctx.rodata ms mid' :=
          LowerCursorDisplaced.monoStepN_to_star hmulti
        obtain ⟨last, z, hrun, hret, ho⟩ := ih (k' + 1 - kMid) hlt
          mid' y n' ks' x ic' cs' hrem hmem hr' hg'
          (fun s h => habi s (LowerCursorDisplaced.monoStepStar_trans hstarMid h))
          (fun s h => hready s (LowerCursorDisplaced.monoStepStar_trans hstarMid h))
          (fun s h => hclock s (LowerCursorDisplaced.monoStepStar_trans hstarMid h))
        exact ⟨last, z, (hbot ic cs ic' cs' rfl rfl).trans hrun, hret, ho⟩

private theorem cert_scratch_compose (priv : Input → Ptr → Prop) (ctx : LowerCtx)
    (rf : CheckedRegFacts ctx.target) (nf : CheckedNarrowFacts ctx.target)
    (he : EntryRelWith LowerABIEndToEnd.abiK ctx)
    (hsim : ∀ n ∈ ctx.cert.nodes.toList, CertScratchNodeSim rf.cert nf.cert priv ctx n)
    (x : Input)
    (habi : ∀ s, MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s →
      LowerCursorDisplaced.BoundaryABIInvariant ctx { x with privateRegion := priv x } s)
    (hready : ReachableFrontierCertAt rf.cert ctx x)
    (hclock : ∀ s, MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s →
      LowerCursorDisplaced.DisplacedClockReady priv ctx x s) :
    LowerRefinesCursorAt priv ctx.source ctx.rodata ctx.target x := by
  intro y hy
  unfold MonoHalts at hy
  unfold ReachableFrontierCertAt at hready
  generalize hinit : MonoState.init ctx.source x = s at hy habi hready hclock
  cases s with
  | halted o =>
    unfold MonoState.init at hinit
    split at hinit
    · split at hinit
      all_goals cases hinit
    · cases hinit
  | trapped =>
    cases hy with
    | step h _ => cases h
  | running code env k mc =>
    have heAll := nf.lift_entry (ctx := ctx)
      (rf.lift_entry (ctx := ctx) (lift_entry (ctx := ctx) (compute_checked ctx.target) he))
    obtain ⟨blk, hb, n, hn, hrAll⟩ := heAll { x with privateRegion := priv x } code env k mc hinit
    obtain ⟨hrRF, hnf⟩ := withNarrowFactsCert_rel.mp hrAll
    obtain ⟨hrC, hrf⟩ := withRegFactsCert_rel.mp hrRF
    have hm : n ∈ ctx.cert.nodes.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hn)
    obtain ⟨steps, hsteps⟩ := LowerCursorDisplaced.monoStepN_of_star hy
    obtain ⟨last, z, hrun, hret, ho⟩ := cert_scratch_star rf.cert nf.cert priv ctx hsim steps
      (.running code env k mc) y n [] x _ [] hsteps hm
      ⟨LowerCursorDisplaced.scratchRel_of_exact hrC, hrf, hnf⟩ True.intro habi hready hclock
    exact ⟨z, irRun_to_halts ⟨blk, hb, last, hrun, hret⟩, ho⟩

/-! ### Programs with stack buffers (#173) -/

open LowerStackCell LowerStackAlloc.Cursor Proofs in
private theorem checkCellNode_sound (ctx : LowerCtx) (n : LowerNode) (x : Input)
    (rf : CheckedRegFacts ctx.target) (nf : CheckedNarrowFacts ctx.target)
    (hkind : checkFunctionKinds ctx.target = true) (hscratch : checkNoScratch ctx = true)
    (hn : n ∈ ctx.cert.nodes.toList) (clean : CellClean ctx.target x)
    (h : checkCellNode (helperOutSummaries ctx.target nf.cert) rf.cert nf.cert ctx n = true) :
    NodeStep rf.cert nf.cert ctx x n := by
  obtain alloc | rest := Bool.or_eq_true_iff.mp h
  · exact node_alloc rf nf alloc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at rest
  obtain ⟨⟨⟨safe, hmem⟩, hext⟩, hsim⟩ := rest
  refine node_ordinary ?_ clean (by simpa using safe) (by simpa using hmem) (by simpa using hext)
  obtain core | sys := Bool.or_eq_true_iff.mp hsim
  · intro ks y ms ic cs hr he
    exact checkABICoreFactsCert_sound ctx n rf nf hkind hn core ks y ms ic cs hr
      ⟨checkNoScratch_sound hscratch y ms, LowerMemory.loadsOutsidePrivate_no_private y he ms⟩
  · apply nf.lift_simulation
    apply rf.lift_simulation
    intro ks y ms ic cs hr he
    refine OrdinaryLift.Effects.checkSyscall_sound_framed (Bool.and_eq_true_iff.mp sys).1 y ks ms ic cs ?_ hr
    intro _ _ _ _ _ _ mc _ _ _ mem _ mem2 _ _ _ hm hcall
    have same : mc.mem = mem2 := funext fun a => hm a (he a)
    exact ⟨mem, same ▸ hcall, fun _ _ => rfl⟩

/-- A replayed program with stack buffers refines its IR; the stack cell is the only private memory. The source run
must not let a statement or a syscall read the cell (`CellClean`), and starts with an empty stack. -/
theorem LowerProgramReplay.cell_sound (r : LowerProgramReplay .cell) (x : Input)
    (hscratch : checkNoScratch r.ctx = true) (clean : LowerStackCell.CellClean r.target x)
    (start : x.hostState.stackSp = stackCell) (zero : Proofs.loadBytes x.initMem stackCell .b8 = 0) :
    LowerRefinesCursorAt LowerStackCell.cellPriv r.monoProg r.rodata r.target x := by
  have hcov : checkNodeCoverage r.cert ((r.entryReplay :: r.helperReplays).map (·.label?)) = true := by
    simpa only [List.map_cons, r.hEntryLabel] using r.hCoverage
  have hall := List.all_eq_true.mp (all_nodes_of_replays (r.entryReplay :: r.helperReplays) hcov)
  exact LowerStackCell.replay_with_cell (ctx := r.ctx) r.regFacts r.narrowFacts r.hRoot
    (fun n hn => checkCellNode_sound r.ctx n x r.regFacts r.narrowFacts r.hKinds hscratch hn clean (hall n hn))
    start zero

/-! ### Refused runs (#173) -/

open LowerRefusal LowerCursorDisplaced in
/-- `cert_scratch_star` for a source run that reaches a refused syscall: the node
    simulation is followed up to the refusing node. A region of several source steps cannot
    pass it, because a refusing state steps only to `trapped`. -/
private theorem cert_scratch_refuses (rf : RegFactsCert) (nf : NarrowFactsCert)
    (priv : Input → Ptr → Prop) (ctx : LowerCtx)
    (hsim : ∀ n ∈ ctx.cert.nodes.toList, CertScratchNodeSim rf nf priv ctx n)
    (hext : checkExternNodes ctx = true) :
    ∀ k ms s n ks x ic cs,
      MonoStepN ctx.source ctx.rodata k ms s → Refusing ctx.source ctx.rodata s →
      n ∈ ctx.cert.nodes.toList →
      CertScratchRel rf nf priv ctx n ks x ms ic cs →
      StackGood ctx.target (ic :: cs) →
      (∀ s, MonoStepStar ctx.source ctx.rodata ms s →
        BoundaryABIInvariant ctx { x with privateRegion := priv x } s) →
      (∀ s, MonoStepStar ctx.source ctx.rodata ms s → AllocationReadyCert rf ctx x s) →
      (∀ s, MonoStepStar ctx.source ctx.rodata ms s → DisplacedClockReady priv ctx x s) →
      Refuses ctx.target (bottom ic cs) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro ms s n ks x ic cs hsteps href hn hr hg habi hready hclock
    cases hsteps with
    | zero =>
      obtain ⟨code, env, k', mc, hms, _, hsr⟩ := hr.1
      have hcode : code = n.srcCode := by
        obtain ⟨_, _, _, _, he, hc, _⟩ := hsr
        cases he
        exact hc
      have hnode := List.all_eq_true.mp hext n hn
      obtain ⟨dst, sym, args, body, env', k'', mc', hat, _⟩ := id href
      rw [hms] at hat
      injection hat with hce
      rw [← hcode, hce] at hnode
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hnode
      exact stack_refuses hg (checkSyscall_refuses hnode.1 (hcode ▸ hce ▸ hnode.2) ks x ms ic cs hr.1
        ((habi ms (.refl _)).2 ⟨n, hn, _, _, _, hcode ▸ hms⟩).2.2 href)
    | @succ k' _ mid _ hs hrest =>
      obtain ⟨_, hnext⟩ := hsim n hn ks x ms ic cs hr
        (habi ms (.refl _)) (hready ms (.refl _)) (hclock ms (.refl _))
      rcases hnext with h1step | ⟨kMid, mid', hpos, hmulti, j, _, n', ks', ic', cs', hn', hseg, hr'⟩
      · cases mid with
        | halted o =>
          cases hrest with
          | zero =>
            obtain ⟨_, _, _, _, _, _, _, hat, _⟩ := href
            cases hat
          | succ h _ => cases h
        | trapped =>
          cases hrest with
          | zero =>
            obtain ⟨_, _, _, _, _, _, _, hat, _⟩ := href
            cases hat
          | succ h _ => cases h
        | running code env kont mc =>
          obtain ⟨j, _, n', ks', ic', cs', hn', hseg, hr'⟩ := h1step code env kont mc hs
          have hmem : n' ∈ ctx.cert.nodes.toList :=
            Array.mem_toList_iff.mpr (Array.mem_of_getElem? hn')
          obtain ⟨hg', hbot⟩ := hseg.good_bottom hg
          exact segs_refuses (hbot ic cs ic' cs' rfl rfl) (ih k' (Nat.lt_succ_self k')
            (.running code env kont mc) s n' ks' x ic' cs' hrest href hmem hr' hg'
            (fun s h => habi s (.step hs h))
            (fun s h => hready s (.step hs h))
            (fun s h => hclock s (.step hs h)))
      · obtain ⟨_, _, _, _, hmid, _⟩ := hr'.1
        obtain ⟨hle, hrem⟩ := monoStepN_prefix_refusing hmulti (.succ hs hrest) href
          (by rw [hmid]; exact fun h => by cases h)
        have hlt : k' + 1 - kMid < k' + 1 := Nat.sub_lt (Nat.succ_pos k') hpos
        have hmem : n' ∈ ctx.cert.nodes.toList :=
          Array.mem_toList_iff.mpr (Array.mem_of_getElem? hn')
        obtain ⟨hg', hbot⟩ := hseg.good_bottom hg
        have hstarMid : MonoStepStar ctx.source ctx.rodata ms mid' := monoStepN_to_star hmulti
        exact segs_refuses (hbot ic cs ic' cs' rfl rfl) (ih (k' + 1 - kMid) hlt
          mid' s n' ks' x ic' cs' hrem href hmem hr' hg'
          (fun s h => habi s (monoStepStar_trans hstarMid h))
          (fun s h => hready s (monoStepStar_trans hstarMid h))
          (fun s h => hclock s (monoStepStar_trans hstarMid h)))

open LowerRefusal LowerCursorDisplaced in
private theorem cursor_refuses_core (ctx : LowerCtx)
    (rf : CheckedRegFacts ctx.target) (nf : CheckedNarrowFacts ctx.target)
    (priv : Input → Ptr → Prop) (x : Input)
    (hkind : checkFunctionKinds ctx.target = true)
    (hroot : checkRootBindingABI ctx.source ctx.rodata ctx.target ctx.cert = true)
    (hnodes : ctx.cert.nodes.toList.all
      (checkCursorScratchNodeCertWithTbl (buildABITables ctx)
        (helperOutSummaries ctx.target nf.cert) rf.cert nf.cert ctx) = true)
    (hscratch : ReachableScratchAt priv ctx x)
    (haccess : ∀ s, MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s →
      BoundaryLoadsOutsidePrivate ctx { x with privateRegion := priv x } s)
    (hfrontier : ReachableFrontierCertAt rf.cert ctx x)
    (hclock : ReachableDisplacedClockAt priv ctx x)
    (hext : checkExternNodes ctx = true)
    (href : SourceRefuses ctx.source ctx.rodata x) :
    ∃ fuel, ProgramRefinement.runIRProg ctx.target CompileProofs.solanaSyscallSem fuel x.ptr x.initMem
      x.initStackSp x.rodataBase x.hostState = .refused := by
  have hAll := List.all_eq_true.mp hnodes
  have hsim : ∀ n ∈ ctx.cert.nodes.toList, CertScratchNodeSim rf.cert nf.cert priv ctx n := by
    intro n hn
    have hnode := (checkCursorScratchNodeCertWithTbl_build (helperOutSummaries ctx.target nf.cert)
      rf.cert nf.cert ctx n).symm.trans (hAll n hn)
    exact checkCursorScratchNodeCert_sound rf nf hkind hn hnode
  have he : EntryRelWith LowerABIEndToEnd.abiK ctx :=
    checkRootBindingABI_sound ctx.source ctx.rodata ctx.target ctx.cert hroot
  have habi : ∀ s, MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s →
      BoundaryABIInvariant ctx { x with privateRegion := priv x } s :=
    fun s h => ⟨hscratch s h, haccess s h⟩
  obtain ⟨v, sym, args, body, e, kont, mach, hstar, htrap⟩ := href
  have hs : Refusing ctx.source ctx.rodata
      (.running (.letBind v (.externCall sym args) body) e kont mach) :=
    ⟨_, _, _, _, _, _, _, rfl, htrap⟩
  generalize (MonoState.running (.letBind v (.externCall sym args) body) e kont mach) = s
    at hstar hs
  unfold ReachableFrontierCertAt at hfrontier
  replace hclock : ∀ s, MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s →
      DisplacedClockReady priv ctx x s := hclock
  generalize hinit : MonoState.init ctx.source x = s0 at hstar habi hfrontier hclock
  cases s0 with
  | halted o =>
    unfold MonoState.init at hinit
    split at hinit
    · split at hinit
      all_goals cases hinit
    · cases hinit
  | trapped =>
    cases hstar with
    | refl =>
      obtain ⟨_, _, _, _, _, _, _, hat, _⟩ := hs
      cases hat
    | step h _ => cases h
  | running code env k mc =>
    have heAll := nf.lift_entry (ctx := ctx)
      (rf.lift_entry (ctx := ctx) (lift_entry (ctx := ctx) (compute_checked ctx.target) he))
    obtain ⟨blk, hb, n, hn, hrAll⟩ := heAll { x with privateRegion := priv x } code env k mc hinit
    obtain ⟨hrRF, hnf⟩ := withNarrowFactsCert_rel.mp hrAll
    obtain ⟨hrC, hrf⟩ := withRegFactsCert_rel.mp hrRF
    have hm : n ∈ ctx.cert.nodes.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hn)
    obtain ⟨steps, hsteps⟩ := monoStepN_of_star hstar
    exact refuses_entry ctx.target x blk hb
      (cert_scratch_refuses rf.cert nf.cert priv ctx hsim hext steps
        (.running code env k mc) s n [] x _ [] hsteps hs hm
        ⟨scratchRel_of_exact hrC, hrf, hnf⟩ True.intro habi hfrontier hclock)

open LowerRefusal LowerCursorDisplaced in
/-- **A refused source run is a refused IR run.** The premises are those of
    `cursor_sound_checked`, plus one about the certificate: every `externCall`
    node is checked as a syscall. -/
theorem LowerProgramReplay.cursor_refuses_checked (r : LowerProgramReplay .cursorScratch)
    (priv : Input → Ptr → Prop) (x : Input)
    (hscratch : ReachableScratchAt priv r.ctx x)
    (haccess : ∀ s, MonoStepStar r.monoProg r.rodata (MonoState.init r.monoProg x) s →
      BoundaryLoadsOutsidePrivate r.ctx { x with privateRegion := priv x } s)
    (hfrontier : ReachableFrontierCertAt r.regFacts.cert r.ctx x)
    (hclock : ReachableDisplacedClockAt priv r.ctx x)
    (hext : checkExternNodes r.ctx = true)
    (href : SourceRefuses r.monoProg r.rodata x) :
    ∃ fuel, ProgramRefinement.runIRProg r.target CompileProofs.solanaSyscallSem fuel x.ptr x.initMem
      x.initStackSp x.rodataBase x.hostState = .refused := by
  have hCov :
      checkNodeCoverage r.cert ((r.entryReplay :: r.helperReplays).map (·.label?)) = true := by
    simpa only [List.map_cons, r.hEntryLabel] using r.hCoverage
  exact cursor_refuses_core ⟨r.monoProg, r.rodata, r.target, r.cert⟩ r.regFacts r.narrowFacts
    priv x r.hKinds r.hRoot (all_nodes_of_replays (r.entryReplay :: r.helperReplays) hCov)
    hscratch haccess hfrontier hclock hext href

private theorem cursor_sound_core (ctx : LowerCtx)
    (rf : CheckedRegFacts ctx.target) (nf : CheckedNarrowFacts ctx.target)
    (priv : Input → Ptr → Prop) (x : Input)
    (hkind : checkFunctionKinds ctx.target = true)
    (hroot : checkRootBindingABI ctx.source ctx.rodata ctx.target ctx.cert = true)
    (hnodes : ctx.cert.nodes.toList.all
      (checkCursorScratchNodeCertWithTbl (buildABITables ctx)
        (helperOutSummaries ctx.target nf.cert) rf.cert nf.cert ctx) = true)
    (hscratch : ReachableScratchAt priv ctx x)
    (haccess : ∀ s, MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s →
      LowerCursorDisplaced.BoundaryLoadsOutsidePrivate ctx
        { x with privateRegion := priv x } s)
    (hfrontier : ReachableFrontierCertAt rf.cert ctx x)
    (hclock : ReachableDisplacedClockAt priv ctx x) :
    LowerRefinesCursorAt priv ctx.source ctx.rodata ctx.target x := by
  have hAll := List.all_eq_true.mp hnodes
  refine cert_scratch_compose priv ctx rf nf
    (checkRootBindingABI_sound ctx.source ctx.rodata ctx.target ctx.cert hroot) ?_ x
    (fun s hs => ⟨hscratch s hs, haccess s hs⟩) hfrontier hclock
  intro n hn
  have hnode := (checkCursorScratchNodeCertWithTbl_build (helperOutSummaries ctx.target nf.cert)
    rf.cert nf.cert ctx n).symm.trans (hAll n hn)
  exact checkCursorScratchNodeCert_sound rf nf hkind hn hnode

/-- **Cursor-Scratch Soundness via External Facts (`LowerProgramReplay.cursor_sound_checked`)**:
    Lifts any cursor-scratch `LowerProgramReplay` directly to `LowerRefinesCursorAt` using its
    externally validated `regFacts` / `narrowFacts` without requiring equality with
    `computeRegFacts` or `computeNarrowFacts`. -/
theorem LowerProgramReplay.cursor_sound_checked (r : LowerProgramReplay .cursorScratch)
    (priv : Input → Ptr → Prop) (x : Input)
    (hscratch : ReachableScratchAt priv r.ctx x)
    (haccess : ∀ s, MonoStepStar r.monoProg r.rodata (MonoState.init r.monoProg x) s →
      LowerCursorDisplaced.BoundaryLoadsOutsidePrivate r.ctx
        { x with privateRegion := priv x } s)
    (hfrontier : ReachableFrontierCertAt r.regFacts.cert r.ctx x)
    (hclock : ReachableDisplacedClockAt priv r.ctx x) :
    LowerRefinesCursorAt priv r.monoProg r.rodata r.target x := by
  have hCov :
      checkNodeCoverage r.cert ((r.entryReplay :: r.helperReplays).map (·.label?)) = true := by
    simpa only [List.map_cons, r.hEntryLabel] using r.hCoverage
  exact cursor_sound_core ⟨r.monoProg, r.rodata, r.target, r.cert⟩ r.regFacts r.narrowFacts priv x
    r.hKinds r.hRoot (all_nodes_of_replays (r.entryReplay :: r.helperReplays) hCov)
    hscratch haccess hfrontier hclock

/-- Universal cursor-scratch soundness via externally validated `regFacts` / `narrowFacts`. -/
theorem LowerProgramReplay.cursor_sound_all_checked (r : LowerProgramReplay .cursorScratch)
    (priv : Input → Ptr → Prop)
    (hscratch : ReachableScratch priv r.ctx)
    (haccess : ∀ x s, MonoStepStar r.monoProg r.rodata (MonoState.init r.monoProg x) s →
      LowerCursorDisplaced.BoundaryLoadsOutsidePrivate r.ctx
        { x with privateRegion := priv x } s)
    (hfrontier : ∀ x, ReachableFrontierCertAt r.regFacts.cert r.ctx x)
    (hclock : ∀ x, ReachableDisplacedClockAt priv r.ctx x) :
    ∀ x, LowerRefinesCursorAt priv r.monoProg r.rodata r.target x :=
  fun x => r.cursor_sound_checked priv x (hscratch x) (haccess x) (hfrontier x) (hclock x)

/-- **Cursor-Scratch Soundness (`LowerProgramReplay.cursor_sound`)**:
    Lifts a cursor-scratch `LowerProgramReplay` directly to `LowerRefinesCursorAt`. -/
theorem LowerProgramReplay.cursor_sound (r : LowerProgramReplay .cursorScratch)
    (hRf : r.regFacts.cert = computeRegFacts r.target)
    (_hNf : r.narrowFacts.cert = computeNarrowFacts r.target)
    (priv : Input → Ptr → Prop) (x : Input)
    (hscratch : ReachableScratchAt priv r.ctx x)
    (haccess : ∀ s, MonoStepStar r.monoProg r.rodata (MonoState.init r.monoProg x) s →
      LowerCursorDisplaced.BoundaryLoadsOutsidePrivate r.ctx
        { x with privateRegion := priv x } s)
    (hfrontier : Cursor.ReachableFrontierAt r.ctx x)
    (hclock : ReachableDisplacedClockAt priv r.ctx x) :
    LowerRefinesCursorAt priv r.monoProg r.rodata r.target x :=
  r.cursor_sound_checked priv x hscratch haccess
    (fun s hs => by rw [hRf]
                    exact hfrontier s hs) hclock

/-! ### Concrete Kernel-Checked Direct-ABI and Cursor-Scratch Witnesses -/

private def mixUnitBody : MonoCode :=
  .cases 10 [(0, [], .letBind 11 (.ctor 0 [.erased, .erased]) (.ret 11))]
    (some (.letBind 12 (.ctor 0 []) (.letBind 13 (.ctor 0 [.var 12, .erased]) (.ret 13))))

private def mixUnitHelper : Func :=
  { name := "mixUnit", labelPrefix := "mixUnit", isEntry := false, params := #[0, 1],
    blocks := #[⟨0, #[], #[], .brCmpImm .eq 0 0 1 #[] 2 #[]⟩,
      ⟨1, #[], #[.constImm 2 0, .store .b8 1 0 2, .constImm 3 0], .ret 3⟩,
      ⟨2, #[], #[.constImm 4 0, .store .b8 1 0 4, .constImm 5 0], .ret 5⟩] }

private def directEntry : MonoCode :=
  .letBind 1 (.app `mixUnit [.var 0])
    (.cases 1 [(0, [2, 3], .letBind 4 (.atom (.lit (.uint64 0))) (.ret 4)), (1, [2, 3], .ret 2)]
      none)

def directWitnessSrc : MonoProgram :=
  ⟨`entry, [⟨`entry, [0], directEntry⟩, ⟨`mixUnit, [10], mixUnitBody⟩]⟩

def directWitnessIR : Program :=
  { entry := { name := "entry", params := #[0], stackAllocBytes := 16, blocks := #[
      ⟨0, #[], #[.stackAddr 1 (-16), .call (some 2) "mixUnit" #[0, 1]],
        .brCmpImm .eq 2 0 1 #[] 2 #[]⟩,
      ⟨1, #[], #[.constImm 4 0], .ret 4⟩, ⟨2, #[], #[.loadStack .b8 3 (-8)], .ret 3⟩] },
    helpers := #[mixUnitHelper], rodata := ByteArray.empty }

def directWitnessCert (arm0Pay : VarRep := .erased) : LowerCert :=
  let cont := match directEntry with | .letBind _ _ b => b | _ => .unreach
  ⟨#[⟨0, directEntry, ⟨none, 0, 0⟩, [(0, .reg 0)], [], some 0, .helperCall, [1, 6, 9], .direct none⟩,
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
       .fallibleRet, List.range 12, .direct none⟩], 0, #[⟨`mixUnit, "mixUnit", 1⟩]⟩

private def directRegFacts : CheckedRegFacts directWitnessIR :=
  CheckedRegFacts.ofParts directWitnessIR (computeRegFacts directWitnessIR)
    (by decide) (by decide) [⟨mixUnitHelper, by decide, by decide⟩] rfl

private def directNarrowFacts : CheckedNarrowFacts directWitnessIR :=
  CheckedNarrowFacts.ofParts directWitnessIR (computeNarrowFacts directWitnessIR)
    (by decide) (by decide) [⟨mixUnitHelper, by decide, by decide⟩] rfl

private def directCtx : LowerCtx :=
  ⟨directWitnessSrc, [], directWitnessIR, directWitnessCert⟩

private theorem directEntry_nodes_valid :
    (funcNodes directWitnessCert none).all
      (replayNodePred .direct (buildABITables directCtx)
        (helperOutSummaries directWitnessIR directNarrowFacts.cert)
        directRegFacts.cert directNarrowFacts.cert directCtx) = true := by decide

private theorem directHelper_nodes_valid :
    (funcNodes directWitnessCert (some "mixUnit")).all
      (replayNodePred .direct (buildABITables directCtx)
        (helperOutSummaries directWitnessIR directNarrowFacts.cert)
        directRegFacts.cert directNarrowFacts.cert directCtx) = true := by decide

/-- Assembled direct-ABI `LowerProgramReplay` composing entry and `mixUnit` independently. -/
def directWitnessReplay : LowerProgramReplay .direct :=
  { monoProg := directWitnessSrc, rodata := [], target := directWitnessIR,
    cert := directWitnessCert, regFacts := directRegFacts, narrowFacts := directNarrowFacts,
    hMono := by decide, hCFG := by decide, hCertProg := by decide, hRodata := by decide,
    hKinds := by decide, hRoot := by decide, hLinks := by decide,
    entryReplay := ⟨none, directEntry_nodes_valid⟩,
    helperReplays := [⟨some "mixUnit", directHelper_nodes_valid⟩],
    hEntryLabel := rfl, hCoverage := by decide }

/-- Direct-ABI witness validation via `LowerProgramReplay.direct_validate` (decomposed). -/
theorem directWitness_validate :
    validateLowerProgramABICert directRegFacts.cert directNarrowFacts.cert
      directWitnessSrc [] directWitnessIR directWitnessCert .exactHost = true :=
  directWitnessReplay.direct_validate

/-- Direct-ABI witness semantic soundness via `LowerProgramReplay.direct_sound`. -/
theorem directWitness_sound (priv : Input → Ptr → Prop) (x : Input)
    (hscratch : ReachableScratchAt priv directWitnessReplay.ctx x)
    (haccess : ∀ s, MonoStepStar directWitnessSrc [] (MonoState.init directWitnessSrc x) s →
      LowerMemory.LoadsOutsidePrivate { x with privateRegion := priv x } s) :
    LowerRefinesOutsideAt priv directWitnessSrc [] directWitnessIR x :=
  directWitnessReplay.direct_sound (by decide) rfl (Or.inr rfl) priv x hscratch haccess

private def directExternalRegFacts : CheckedRegFacts directWitnessIR :=
  CheckedRegFacts.ofParts directWitnessIR []
    (by decide) (by decide) [⟨mixUnitHelper, by decide, by decide⟩] rfl

private def directExternalNarrowFacts : CheckedNarrowFacts directWitnessIR :=
  CheckedNarrowFacts.ofParts directWitnessIR []
    (by decide) (by decide) [⟨mixUnitHelper, by decide, by decide⟩] rfl

private theorem directExternalEntry_nodes_valid :
    (funcNodes directWitnessCert none).all
      (replayNodePred .direct (buildABITables directCtx)
        (helperOutSummaries directWitnessIR directExternalNarrowFacts.cert)
        directExternalRegFacts.cert directExternalNarrowFacts.cert directCtx) = true := by decide

private theorem directExternalHelper_nodes_valid :
    (funcNodes directWitnessCert (some "mixUnit")).all
      (replayNodePred .direct (buildABITables directCtx)
        (helperOutSummaries directWitnessIR directExternalNarrowFacts.cert)
        directExternalRegFacts.cert directExternalNarrowFacts.cert directCtx) = true := by decide

/-- Direct-ABI replay using externally supplied empty fact tables (not `computeRegFacts` or
    `computeNarrowFacts`). -/
def directExternalReplay : LowerProgramReplay .direct :=
  { monoProg := directWitnessSrc, rodata := [], target := directWitnessIR,
    cert := directWitnessCert, regFacts := directExternalRegFacts,
    narrowFacts := directExternalNarrowFacts,
    hMono := by decide, hCFG := by decide, hCertProg := by decide, hRodata := by decide,
    hKinds := by decide, hRoot := by decide, hLinks := by decide,
    entryReplay := ⟨none, directExternalEntry_nodes_valid⟩,
    helperReplays := [⟨some "mixUnit", directExternalHelper_nodes_valid⟩],
    hEntryLabel := rfl, hCoverage := by decide }

/-- Direct-ABI soundness with externally supplied fact tables via `direct_sound_checked`,
    requiring zero definitional equality with `computeRegFacts` or `computeNarrowFacts`. -/
theorem directExternal_sound (priv : Input → Ptr → Prop) (x : Input)
    (hscratch : ReachableScratchAt priv directExternalReplay.ctx x)
    (haccess : ∀ s, MonoStepStar directWitnessSrc [] (MonoState.init directWitnessSrc x) s →
      LowerMemory.LoadsOutsidePrivate { x with privateRegion := priv x } s) :
    LowerRefinesOutsideAt priv directWitnessSrc [] directWitnessIR x :=
  directExternalReplay.direct_sound_checked priv x hscratch haccess

private def cursorEntry : MonoCode :=
  .letBind 1 (.app `LeanSVM.rawStackAlloc [.lit (.uint64 8), .erased])
    (.letBind 2 (.app `mixUnit [.var 0])
      (.cases 2 [(0, [3, 4], .letBind 5 (.atom (.lit (.uint64 0))) (.ret 5)), (1, [3, 4], .ret 3)]
        none))

def cursorWitnessSrc : MonoProgram :=
  ⟨`entry, [⟨`entry, [0], cursorEntry⟩, ⟨`mixUnit, [10], mixUnitBody⟩]⟩

def cursorWitnessIR (allocOff : Int16 := -8) : Program :=
  { entry := { name := "entry", params := #[0], stackAllocBytes := 24, blocks := #[
      ⟨0, #[], #[.stackAddr 6 allocOff, .stackAddr 1 (-24), .call (some 2) "mixUnit" #[0, 1]],
        .brCmpImm .eq 2 0 1 #[] 2 #[]⟩,
      ⟨1, #[], #[.constImm 4 0], .ret 4⟩, ⟨2, #[], #[.loadStack .b8 3 (-16)], .ret 3⟩] },
    helpers := #[mixUnitHelper], rodata := ByteArray.empty }

def cursorWitnessCert : LowerCert :=
  let afterAlloc := match cursorEntry with | .letBind _ _ b => b | _ => .unreach
  let cont := match afterAlloc with | .letBind _ _ b => b | _ => .unreach
  ⟨#[⟨0, cursorEntry, ⟨none, 0, 0⟩, [(0, .reg 0)], [], some 0, .mem, [1], .direct none⟩,
     ⟨1, afterAlloc, ⟨none, 0, 1⟩, [(1, .ctorTag 0 [.reg 6, .erased]), (0, .reg 0)], [], some 0,
       .helperCall, [2, 7, 10], .direct none⟩,
     ⟨2, mixUnitBody, ⟨some "mixUnit", 0, 0⟩, [(10, .reg 0)], [], some 1, .control, [3, 5], .direct none⟩,
     ⟨3, .letBind 11 (.ctor 0 [.erased, .erased]) (.ret 11), ⟨some "mixUnit", 1, 0⟩,
       [(10, .reg 0)], [], some 1, .layout, [4], .direct none⟩,
     ⟨4, .ret 11, ⟨some "mixUnit", 1, 0⟩, [(11, .ctorTag 0 [.erased, .erased])], [], some 1,
       .fallibleRet, List.range 13, .direct none⟩,
     ⟨5, .letBind 12 (.ctor 0 []) (.letBind 13 (.ctor 0 [.var 12, .erased]) (.ret 13)),
       ⟨some "mixUnit", 2, 0⟩, [(10, .reg 0)], [], some 1, .layout, [6], .direct none⟩,
     ⟨6, .letBind 13 (.ctor 0 [.var 12, .erased]) (.ret 13), ⟨some "mixUnit", 2, 0⟩,
       [(12, .ctorTag 0 [])], [], some 1, .layout, [12], .direct none⟩,
     ⟨7, cont, ⟨none, 1, 0⟩, [(2, .ctorTag 0 [.unitAny, .erased])], [], some 0, .control, [8], .direct none⟩,
     ⟨8, .letBind 5 (.atom (.lit (.uint64 0))) (.ret 5), ⟨none, 1, 0⟩,
       [(3, .unitAny), (4, .erased)], [], some 0, .val, [9], .direct none⟩,
     ⟨9, .ret 5, ⟨none, 1, 1⟩, [(5, .reg 4)], [], some 0, .ret, [], .direct none⟩,
     ⟨10, cont, ⟨none, 2, 1⟩, [(2, .ctorTag 1 [.reg 3, .erased])], [], some 0, .control, [11], .direct none⟩,
     ⟨11, .ret 3, ⟨none, 2, 1⟩, [(3, .reg 3), (4, .erased)], [], some 0, .ret, [], .direct none⟩,
     ⟨12, .ret 13, ⟨some "mixUnit", 2, 0⟩, [(13, .ctorTag 0 [.ctorTag 0 [], .erased])], [], some 1,
       .fallibleRet, List.range 13, .direct none⟩], 0, #[⟨`mixUnit, "mixUnit", 2⟩]⟩

private def cursorRegFacts : CheckedRegFacts (cursorWitnessIR (-8)) :=
  CheckedRegFacts.ofParts (cursorWitnessIR (-8)) (computeRegFacts (cursorWitnessIR (-8)))
    (by decide) (by decide) [⟨mixUnitHelper, by decide, by decide⟩] rfl

private def cursorNarrowFacts : CheckedNarrowFacts (cursorWitnessIR (-8)) :=
  CheckedNarrowFacts.ofParts (cursorWitnessIR (-8)) (computeNarrowFacts (cursorWitnessIR (-8)))
    (by decide) (by decide) [⟨mixUnitHelper, by decide, by decide⟩] rfl

private def cursorCtx : LowerCtx :=
  ⟨cursorWitnessSrc, [], cursorWitnessIR (-8), cursorWitnessCert⟩

private theorem cursorEntry_nodes_valid :
    (funcNodes cursorWitnessCert none).all
      (replayNodePred .cursorScratch (buildABITables cursorCtx)
        (helperOutSummaries (cursorWitnessIR (-8)) cursorNarrowFacts.cert)
        cursorRegFacts.cert cursorNarrowFacts.cert cursorCtx) = true := by decide

private theorem cursorHelper_nodes_valid :
    (funcNodes cursorWitnessCert (some "mixUnit")).all
      (replayNodePred .cursorScratch (buildABITables cursorCtx)
        (helperOutSummaries (cursorWitnessIR (-8)) cursorNarrowFacts.cert)
        cursorRegFacts.cert cursorNarrowFacts.cert cursorCtx) = true := by decide

/-- Assembled cursor-scratch `LowerProgramReplay` composing entry and `mixUnit` independently. -/
def cursorWitnessReplay : LowerProgramReplay .cursorScratch :=
  { monoProg := cursorWitnessSrc, rodata := [], target := cursorWitnessIR (-8),
    cert := cursorWitnessCert, regFacts := cursorRegFacts, narrowFacts := cursorNarrowFacts,
    hMono := by decide, hCFG := by decide, hCertProg := by decide, hRodata := by decide,
    hKinds := by decide, hRoot := by decide, hLinks := by decide,
    entryReplay := ⟨none, cursorEntry_nodes_valid⟩,
    helperReplays := [⟨some "mixUnit", cursorHelper_nodes_valid⟩],
    hEntryLabel := rfl, hCoverage := by decide }

/-- Cursor-scratch witness validation via `LowerProgramReplay.cursor_validate` (decomposed). -/
theorem cursorWitness_validate :
    validateLowerProgramABICursorScratchWith cursorRegFacts.cert cursorNarrowFacts.cert
      cursorWitnessSrc [] (cursorWitnessIR (-8)) cursorWitnessCert = true :=
  cursorWitnessReplay.cursor_validate

/-- Cursor-scratch witness semantic soundness via `LowerProgramReplay.cursor_sound`. -/
theorem cursorWitness_sound (priv : Input → Ptr → Prop) (x : Input)
    (hscratch : ReachableScratchAt priv cursorWitnessReplay.ctx x)
    (haccess : ∀ s, MonoStepStar cursorWitnessSrc [] (MonoState.init cursorWitnessSrc x) s →
      LowerCursorDisplaced.BoundaryLoadsOutsidePrivate cursorWitnessReplay.ctx
        { x with privateRegion := priv x } s)
    (hfrontier : Cursor.ReachableFrontierAt cursorWitnessReplay.ctx x)
    (hclock : ReachableDisplacedClockAt priv cursorWitnessReplay.ctx x) :
    LowerRefinesCursorAt priv cursorWitnessSrc [] (cursorWitnessIR (-8)) x :=
  cursorWitnessReplay.cursor_sound rfl rfl priv x hscratch haccess hfrontier hclock

private def cursorExternalRegFacts : CheckedRegFacts (cursorWitnessIR (-8)) :=
  CheckedRegFacts.ofParts (cursorWitnessIR (-8)) []
    (by decide) (by decide) [⟨mixUnitHelper, by decide, by decide⟩] rfl

private def cursorExternalNarrowFacts : CheckedNarrowFacts (cursorWitnessIR (-8)) :=
  CheckedNarrowFacts.ofParts (cursorWitnessIR (-8)) []
    (by decide) (by decide) [⟨mixUnitHelper, by decide, by decide⟩] rfl

private theorem cursorExternalEntry_nodes_valid :
    (funcNodes cursorWitnessCert none).all
      (replayNodePred .cursorScratch (buildABITables cursorCtx)
        (helperOutSummaries (cursorWitnessIR (-8)) cursorExternalNarrowFacts.cert)
        cursorExternalRegFacts.cert cursorExternalNarrowFacts.cert cursorCtx) = true := by decide

private theorem cursorExternalHelper_nodes_valid :
    (funcNodes cursorWitnessCert (some "mixUnit")).all
      (replayNodePred .cursorScratch (buildABITables cursorCtx)
        (helperOutSummaries (cursorWitnessIR (-8)) cursorExternalNarrowFacts.cert)
        cursorExternalRegFacts.cert cursorExternalNarrowFacts.cert cursorCtx) = true := by decide

/-- Cursor-scratch replay using externally supplied empty fact tables (not `computeRegFacts` or
    `computeNarrowFacts`). -/
def cursorExternalReplay : LowerProgramReplay .cursorScratch :=
  { monoProg := cursorWitnessSrc, rodata := [], target := cursorWitnessIR (-8),
    cert := cursorWitnessCert, regFacts := cursorExternalRegFacts,
    narrowFacts := cursorExternalNarrowFacts,
    hMono := by decide, hCFG := by decide, hCertProg := by decide, hRodata := by decide,
    hKinds := by decide, hRoot := by decide, hLinks := by decide,
    entryReplay := ⟨none, cursorExternalEntry_nodes_valid⟩,
    helperReplays := [⟨some "mixUnit", cursorExternalHelper_nodes_valid⟩],
    hEntryLabel := rfl, hCoverage := by decide }

/-- Cursor-scratch soundness with externally supplied fact tables via `cursor_sound_checked`,
    requiring zero definitional equality with `computeRegFacts` or `computeNarrowFacts`. -/
theorem cursorExternal_sound (priv : Input → Ptr → Prop) (x : Input)
    (hscratch : ReachableScratchAt priv cursorExternalReplay.ctx x)
    (haccess : ∀ s, MonoStepStar cursorWitnessSrc [] (MonoState.init cursorWitnessSrc x) s →
      LowerCursorDisplaced.BoundaryLoadsOutsidePrivate cursorExternalReplay.ctx
        { x with privateRegion := priv x } s)
    (hfrontier : ReachableFrontierCertAt cursorExternalReplay.regFacts.cert cursorExternalReplay.ctx x)
    (hclock : ReachableDisplacedClockAt priv cursorExternalReplay.ctx x) :
    LowerRefinesCursorAt priv cursorWitnessSrc [] (cursorWitnessIR (-8)) x :=
  cursorExternalReplay.cursor_sound_checked priv x hscratch haccess hfrontier hclock

/-! ### Negative Kernel Checks (Corrupted Lowering Certificates Rejected) -/

/-- Negative check: corrupted direct-ABI helper return representation is rejected. -/
theorem negative_corrupted_direct_rejected :
    validateLowerProgramABICert directRegFacts.cert directNarrowFacts.cert
      directWitnessSrc [] directWitnessIR (directWitnessCert (.reg 0)) .exactHost ≠ true := by
  decide

/-- Negative check: corrupted cursor-scratch stack allocation offset (`+8`) is rejected. -/
theorem negative_corrupted_cursor_rejected :
    validateLowerProgramABICursorScratchWith (computeRegFacts (cursorWitnessIR 8))
      (computeNarrowFacts (cursorWitnessIR 8))
      cursorWitnessSrc [] (cursorWitnessIR 8) cursorWitnessCert ≠ true := by
  decide

/-- Negative check: `decide` cannot certify corrupted direct-ABI or cursor-scratch inputs. -/
example : True := by
  fail_if_success
    (have _ : validateLowerProgramABICert directRegFacts.cert directNarrowFacts.cert
        directWitnessSrc [] directWitnessIR (directWitnessCert (.reg 0)) .exactHost = true := by
      decide)
  fail_if_success
    (have _ : validateLowerProgramABICursorScratchWith (computeRegFacts (cursorWitnessIR 8))
        (computeNarrowFacts (cursorWitnessIR 8))
        cursorWitnessSrc [] (cursorWitnessIR 8) cursorWitnessCert = true := by
      decide)
  trivial

end LeanSVM.Compiler.LowerProgramReplay

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerProgramReplay.")
