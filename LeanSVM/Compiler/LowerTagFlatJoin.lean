import LeanSVM.Compiler.LowerABIFrames
import LeanSVM.Verify.Hygiene

/-!
An inline return of a several-word success value into a join that does not test the tag (#224).

The compiler drops the tag test when the inlined function cannot fail, so the arm is
`constImm tr 0; jmp tgt (tr :: words)`, and `tgt` only passes control on to `next`.
-/

namespace LeanSVM.Compiler.LowerTagFlatJoin

open LeanSVM.SBPF LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.LowerIRBridge
open LeanSVM.Compiler.LowerSource LeanSVM.Compiler.LowerSemantics
open LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.LowerCertificate
open LeanSVM.Compiler.LowerHelpers.Support
open LeanSVM.Compiler.LowerHelperABI LeanSVM.Compiler.LowerABIEndToEnd

attribute [local instance] LowerValue.instDecidableEqVarRep LowerValue.instDecidableEqMonoCode

/-- `tr` is the tag register, `regs` the words passed on, `tag` and `params` the join's parameters,
    `next` the block the join jumps to. -/
structure TagFlatArm where
  tr : VReg
  tgt : BlockId
  regs : List VReg
  tag : VReg
  params : List VReg
  next : BlockId
  deriving DecidableEq

/-- The arm that the block at `loc` would be, before checking. -/
private def candidate? (p : Program) (loc : IRLoc) : Option TagFlatArm := do
  let f ← loc.func? p
  let blk ← findBlock? f.blocks.toList loc.blockId
  match blk.term with
  | .jmp tgt args =>
    let tr :: regs := args.toList | none
    let tb ← findBlock? f.blocks.toList tgt
    let tag :: params := tb.params.toList | none
    let .jmp next _ := tb.term | none
    some ⟨tr, tgt, regs, tag, params, next⟩
  | _ => none

private def armOk (p : Program) (loc : IRLoc) (rep : VarRep) (arm : TagFlatArm) : Bool :=
  match loc.func? p with
  | none => false
  | some f =>
    match findBlock? f.blocks.toList loc.blockId, findBlock? f.blocks.toList arm.tgt,
        findBlock? f.blocks.toList arm.next with
    | some blk, some tb, some nb =>
      decide (blk.stmts.toList.drop loc.stmtIdx = [.constImm arm.tr 0] ∧
        blk.term = .jmp arm.tgt (arm.tr :: arm.regs).toArray ∧
        tb.params.toList = arm.tag :: arm.params ∧
        arm.tr ∉ arm.regs ∧ arm.params.length = arm.regs.length ∧
        listNoDup (arm.tag :: arm.params) = true ∧
        consumeRegs? rep arm.regs = some [] ∧
        tb.stmts.toList = [] ∧ tb.term = .jmp arm.next #[] ∧ nb.params.toList = [])
    | _, _, _ => false

/-- Only a success value: the join has no error arm to test for. -/
private def successRep : VarRep → Bool
  | .ctorTag 0 [_, .erased] => true
  | _ => false

def tagFlatArm? (p : Program) (loc : IRLoc) (rep : VarRep) : Option TagFlatArm :=
  (candidate? p loc).filter fun arm => armOk p loc rep arm && successRep rep

private theorem tagFlatArm?_spec {p : Program} {loc : IRLoc} {rep : VarRep} {arm : TagFlatArm}
    (h : tagFlatArm? p loc rep = some arm) :
    arm.tr ∉ arm.regs ∧ arm.params.length = arm.regs.length ∧
    listNoDup (arm.tag :: arm.params) = true ∧
    ∃ f blk tb nb, loc.func? p = some f ∧
      findBlock? f.blocks.toList loc.blockId = some blk ∧
      blk.stmts.toList.drop loc.stmtIdx = [.constImm arm.tr 0] ∧
      blk.term = .jmp arm.tgt (arm.tr :: arm.regs).toArray ∧
      findBlock? f.blocks.toList arm.tgt = some tb ∧
      tb.params.toList = arm.tag :: arm.params ∧
      tb.stmts.toList = [] ∧ tb.term = .jmp arm.next #[] ∧
      findBlock? f.blocks.toList arm.next = some nb ∧ nb.params.toList = [] := by
  have hok : armOk p loc rep arm = true := by
    have := (Option.filter_eq_some_iff.mp h).2
    exact (Bool.and_eq_true_iff.mp this).1
  unfold armOk at hok
  split at hok
  · contradiction
  · rename_i f hf
    split at hok
    · rename_i blk tb nb hb htb hnb
      obtain ⟨h1, h2, h3, h4, h5, h6, _, h7, h8, h9⟩ := of_decide_eq_true hok
      exact ⟨h4, h5, h6, f, blk, tb, nb, hf, hb, h1, h2, htb, h3, h7, h8, hnb, h9⟩
    · contradiction

def checkTagFlatReturn (ctx : LowerCtx) (n : LowerNode) : Bool :=
  match n.rule, n.kont, n.srcCode with
  | .inline, .direct (some (j, dst)), .ret v => Id.run do
    let some t := ctx.cert.nodes[j]? | return false
    let some rep := n.varMap.lookup? v | return false
    let some arm := tagFlatArm? ctx.target n.irLoc rep | return false
    let some rep' := t.varMap.lookup? dst | return false
    let some im := bindReps [] arm.params (arm.regs.map VarRep.reg) | return false
    return decide (
      j ∈ n.succs ∧
      t.irLoc = ⟨n.irLoc.helperLabel?, arm.next, 0⟩ ∧
      repMatchesMap im rep' rep = true ∧
      (dst, rep') ∈ t.varMap ∧
      (∀ p ∈ t.varMap, p.1 = dst → p.2 = rep') ∧
      pendingNotAt ctx n.kont.site n.irLoc = true ∧
      pendingNotAt ctx n.kont.site { n.irLoc with stmtIdx := n.irLoc.stmtIdx + 1 } = true ∧
      pendingNotAt ctx n.kont.site ⟨n.irLoc.helperLabel?, arm.tgt, 0⟩ = true ∧
      ∀ sg ∈ (modeOf ctx n.irLoc.helperLabel?).toList,
        sg.out ≠ arm.tr ∧ sg.out ≠ arm.tag ∧ ∀ r ∈ arm.params, sg.out ≠ r)
  | _, _, _ => false

theorem checkTagFlatReturn_sound (ctx : LowerCtx) (n : LowerNode)
    (h : checkTagFlatReturn ctx n = true) :
    LowerABIEndToEnd.NodeSimulationABI ctx n := by
  unfold checkTagFlatReturn at h
  split at h
  next j dst v hrule hmode hcode =>
    dsimp only [Id.run, Bind.bind, Pure.pure] at h
    split at h
    all_goals try contradiction
    rename_i t ht
    split at h
    all_goals try contradiction
    rename_i rep hr
    split at h
    all_goals try contradiction
    rename_i arm harm
    split at h
    all_goals try contradiction
    rename_i rep' hrep'
    split at h
    all_goals try contradiction
    rename_i im him
    obtain ⟨hj, hloc, hrm, _, hdst, hguard, hguardMid, hguardJoin, hsafe⟩ := of_decide_eq_true h
    obtain ⟨htrNotIn, hlen, hnd, f, blk0, tb, nb, hf0, hb0, hss, hterm, htb, hparams,
      htbStmts, htbTerm, hnb, hnbParams⟩ :=
      tagFlatArm?_spec harm
    intro ks x ms ic cs hrel _
    obtain ⟨code, env, k, mc, hms, hc, hk, hd, hf, hb1, ⟨blk, hblk, hstmts⟩,
      hmem, hen, hsp, hro, hv, hjp⟩ := hrel
    have hff : ic.func = f := Option.some.inj (hf.symm.trans hf0)
    have hbb : blk = blk0 := by
      apply Option.some.inj
      rw [hff, hb1] at hblk
      exact hblk.symm.trans hb0
    subst blk
    have hstmts' : ic.stmts = [.constImm arm.tr 0] := hstmts.trans hss
    let mid : IRCursor := { ic with stmts := [], st := ic.st.setVReg arm.tr 0 }
    have hstep1 : IRStep ctx.target ic mid := IRStep.plain hstmts' rfl rfl
    have hfind : findBlock? ic.func.blocks.toList arm.tgt = some tb := by
      rw [hff]
      exact htb
    let out : IRCursor :=
      { mid with
        bid := arm.tgt
        stmts := tb.stmts.toList
        st := LowerProofs.bindBlockParams tb.params (arm.tr :: arm.regs).toArray mid.st }
    have hpsSize : tb.params.size = (arm.tr :: arm.regs).toArray.size := by
      have := congrArg List.length hparams
      simpa [hlen] using this
    have hstep2 : IRStep ctx.target mid out := by
      apply IRStep.jump (c := mid) (blk := blk0) (tb := tb)
        (args := (arm.tr :: arm.regs).toArray) rfl hblk (by simp [hterm, evalIRTerm]) hfind
      simp [hpsSize]
    have hfindNext : findBlock? ic.func.blocks.toList arm.next = some nb := by
      rw [hff]
      exact hnb
    let fin : IRCursor := { out with bid := arm.next, stmts := nb.stmts.toList }
    have hnbArr : nb.params = #[] := by
      apply Array.ext'
      exact hnbParams
    have hstep3 : IRStep ctx.target out fin := by
      have h := IRStep.jump (p := ctx.target) (c := out) (blk := tb) (tb := nb) (tgt := arm.next)
        (args := #[]) htbStmts hfind (by simp [htbTerm, evalIRTerm]) hfindNext (by simp [hnbArr])
      simpa [fin, hnbArr, LowerProofs.bindBlockParams, LowerProofs.bindParallelVals] using h
    have hguarded : GuardedFuture ctx n.kont.site ic fin := by
      have hg := GuardedFuture.single_checked hguard ⟨hf, hb1, blk0, hblk, hstmts⟩ hstep1
      apply hg.trans
      refine (?_ : GuardedFuture ctx n.kont.site mid out).trans
        (GuardedFuture.single_checked (loc := ⟨n.irLoc.helperLabel?, arm.tgt, 0⟩) hguardJoin
          ⟨by simpa [IRLoc.func?] using hf, rfl, tb, hfind, rfl⟩ hstep3)
      apply GuardedFuture.single_checked hguardMid ?_ hstep2
      refine ⟨hf, hb1, blk0, hblk, ?_⟩
      change [] = blk0.stmts.toList.drop (n.irLoc.stmtIdx + 1)
      have hm : (blk0.stmts.toList.drop n.irLoc.stmtIdx).drop 1 = [] := by
        rw [hss]
        rfl
      simpa only [List.drop_drop] using hm.symm
    rw [hmode] at hguarded
    change ABIFramesScoped ctx x _ _ n.irLoc.helperLabel? n.kont _ _ _ at hk
    rw [hmode] at hk
    cases hk with
    | inline ht' hbody htjp hdepth hsave hrest =>
      cases Option.some.inj (ht.symm.trans ht')
      subst ms
      rw [hc, hcode]
      refine ⟨?_, ?_⟩
      · intro y hy
        cases hy
      · intro code' env' k' mc' hs
        cases hs with
        | retFrame hx =>
          have hseg : IRSegs ctx.target ic fin :=
            IRSegs.step hstep1 (IRSegs.step hstep2 (IRSegs.single hstep3))
          refine ⟨j, (ctx.mem_succsOf_of_mem hj), t, ks, fin, cs, ht, StackSegs.of_segs hseg cs, ?_⟩
          refine ⟨_, _, _, _, rfl, hbody.symm, ?_, hdepth, ?_, ?_, ⟨nb, hfindNext, ?_⟩,
            ?_, hen, ?_, ?_, ?_, ?_⟩
          · change ABIFramesScoped ctx x (modeOf ctx t.irLoc.helperLabel?) fin t.irLoc.helperLabel? t.kont _ _ _
            rw [hloc]
            apply ABIFramesScoped.transport hrest (hguarded.pop ht)
            intro sg hsg
            obtain ⟨h1, h2, h3⟩ := hsafe sg (by simp [hsg])
            have hmid : mid.st.vregs sg.out = ic.st.vregs sg.out := by
              simp [mid, IRState.setVReg, h1]
            have hout : out.st.vregs sg.out = mid.st.vregs sg.out := by
              apply bindParallelVals_vregs_not_mem
              intro r w hrw he
              have hm := (List.of_mem_zip hrw).1
              rw [hparams] at hm
              rcases List.mem_cons.mp hm with rfl | hm'
              · exact h2 he.symm
              · exact h3 r hm' he.symm
            exact (hout.trans hmid).symm
          · rw [hloc]
            exact hf
          · rw [hloc]
          · rw [hloc]
            rfl
          · simpa [fin, out, mid, LowerProofs.bindBlockParams, bindParallelVals_mem, IRState.setVReg] using hmem
          · simpa [fin, out, mid, LowerProofs.bindBlockParams,
              LowerProofs.bindParallelVals_stackPtr, IRState.setVReg] using hsp
          · simpa [fin, out, mid, LowerProofs.bindBlockParams, LowerProofs.bindParallelVals_rodataBytes,
              IRState.setVReg] using hro
          · intro p hp
            by_cases he : p.1 = dst
            · obtain ⟨val, hval, hm⟩ := hv _ (LowerInline.lookup_mem hr)
              refine ⟨val, by simpa [MonoEnv.bind, he] using hx.symm.trans hval, ?_⟩
              rw [hdst p hp he]
              apply repMatchesMap_transport (im := im) ?_ rep' rep val hrm hm
              apply bindReps_reg_sound (m := []) (ps := arm.params) (rs := arm.regs)
                (fun _ _ hnil => by simp [VarMap.lookup?] at hnil) ?_ him
              intro i hi pr ar hpr har
              have hsz : tb.params.size = arm.params.length + 1 := by
                simpa using congrArg List.length hparams
              have hi' : i + 1 < tb.params.size := by omega
              have htbNd : listNoDup tb.params.toList = true := by
                rw [hparams]
                exact hnd
              have hlookup := (ProgramRefinement.bindBlockParams_lookup mid.st tb.params
                (arm.tr :: arm.regs).toArray hpsSize htbNd).1 (i + 1) hi'
              have hpi : tb.params.toList[i + 1]? = some pr := by
                rw [hparams]
                simpa using hpr
              have hai : (arm.tr :: arm.regs).toArray.toList[i + 1]? = some ar := by
                simpa using har
              have hne : ar ≠ arm.tr := by
                intro h
                exact htrNotIn (h ▸ List.mem_of_getElem? har)
              rw [(List.getElem?_eq_some_iff.mp hpi).2, (List.getElem?_eq_some_iff.mp hai).2] at hlookup
              simpa [fin, out, mid, IRState.setVReg, hne] using hlookup
            · obtain ⟨val, hval, hm⟩ := hsave p hp he
              exact ⟨val, by simpa [MonoEnv.bind, he] using hval, hm fin (hguarded.2 _ (.head ht))⟩
          · exact htjp fin (hguarded.2 _ (.head ht))
  next => contradiction

end LeanSVM.Compiler.LowerTagFlatJoin

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerTagFlatJoin."
