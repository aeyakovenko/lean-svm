import LeanSVM.Compiler.LowerTagFlatJoin
import LeanSVM.Verify.Hygiene

/-!
Modular leaf checker and soundness proof for general N-register flattened-struct inline return
joins (`checkStructJoinReturn`, `checkStructJoinReturn_sound`, Ref #69, #70).
-/

namespace LeanSVM.Compiler.LowerStructJoinReturn

open LeanSVM.SBPF LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.LowerIRBridge
open LeanSVM.Compiler.LowerSource LeanSVM.Compiler.LowerSemantics
open LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.LowerCertificate
open LeanSVM.Compiler.LowerHelpers.Support
open LeanSVM.Compiler.LowerHelperABI LeanSVM.Compiler.LowerABIEndToEnd

attribute [local instance] LowerValue.instDecidableEqVarRep LowerValue.instDecidableEqMonoCode

/-- Parsed multi-register join block header for structured inline returns. -/
structure StructJoinHdr where
  joinBlk : BlockId
  tagParam : VReg
  valParams : List VReg
  errParam : VReg
  deriving DecidableEq, Repr

/-- Parsed ok-arm prefix before jumping into a structured join block. -/
structure StructOkArm where
  tr : VReg
  okRep : VarRep
  okRegs : List VReg
  hdr : StructJoinHdr
  deriving DecidableEq

/-- Parsed err-arm prefix (arbitrary zero-pad constants followed by tag 1) before jumping. -/
structure StructErrArm where
  pads : List VReg
  tr : VReg
  a : VReg
  args : List VReg
  hdr : StructJoinHdr
  deriving DecidableEq, Repr

/-- Parse the target join block: `tb(t :: e :: rest)` with `brCmpImm .eq t 0 ok [] err []`. -/
def parseStructJoinHdr (f : Func) (tgt : BlockId) : Option StructJoinHdr := do
  let tb ← findBlock? f.blocks.toList tgt
  let t :: valParams := tb.params.toList | none
  let e :: _ := valParams | none
  if !listNoDup (t :: valParams) || !tb.stmts.isEmpty then none
  let .brCmpImm .eq t' imm okBlk okArgs errBlk errArgs := tb.term | none
  if imm != 0 || t' != t || !okArgs.isEmpty || !errArgs.isEmpty then none
  let okB ← findBlock? f.blocks.toList okBlk
  let errB ← findBlock? f.blocks.toList errBlk
  if !okB.params.isEmpty || !errB.params.isEmpty then none
  some ⟨tgt, t, valParams, e⟩

/-- Parse a sequence of zero-padding `constImm p 0` statements terminated by `constImm tr 1`. -/
def parseErrConsts : List Stmt → Option (List VReg × VReg)
  | [.constImm tr imm] => if imm == 1 then some ([], tr) else none
  | .constImm pad imm :: rest =>
    if imm == 0 then
      (parseErrConsts rest).map fun (ps, tr) => (pad :: ps, tr)
    else none
  | _ => none

/-- Recognize the success arm of a flattened-struct inline return join. -/
def structOkArm? (p : Program) (loc : IRLoc) (rep : VarRep) : Option StructOkArm := do
  let .ctorTag 0 [okRep, .erased] := rep | none
  let f ← loc.func? p
  let blk ← findBlock? f.blocks.toList loc.blockId
  let [.constImm tr imm] := blk.stmts.toList.drop loc.stmtIdx | none
  if imm != 0 then none
  let .jmp tgt args := blk.term | none
  let tr' :: okRegs := args.toList | none
  if tr' != tr || tr ∈ okRegs then none
  let [] ← consumeRegs? okRep okRegs | none
  let hdr ← parseStructJoinHdr f tgt
  if hdr.valParams.length != okRegs.length then none
  some ⟨tr, okRep, okRegs, hdr⟩

/-- Recognize the error arm of a flattened-struct inline return join. -/
def structErrArm? (p : Program) (loc : IRLoc) (rep : VarRep) : Option StructErrArm := do
  let .ctorTag 1 [.reg a, .erased] := rep | none
  let f ← loc.func? p
  let blk ← findBlock? f.blocks.toList loc.blockId
  let (pads, tr) ← parseErrConsts (blk.stmts.toList.drop loc.stmtIdx)
  if a ∈ pads || a == tr then none
  let .jmp tgt args := blk.term | none
  let tr' :: a' :: restArgs := args.toList | none
  if tr' != tr || a' != a then none
  let hdr ← parseStructJoinHdr f tgt
  if 1 + restArgs.length != hdr.valParams.length then none
  some ⟨pads, tr, a, args.toList, hdr⟩

/-- Check `pendingNotAt` at `loc.stmtIdx + 0, ..., loc.stmtIdx + (count - 1)`. -/
def allPendingNotAt (ctx : LowerCtx) (site : InlineSite) (loc : IRLoc) : Nat → Bool
  | 0 => true
  | k + 1 => pendingNotAt ctx site { loc with stmtIdx := loc.stmtIdx + k } &&
      allPendingNotAt ctx site loc k

private theorem allPendingNotAt_get {ctx site loc} :
    ∀ {n k : Nat}, allPendingNotAt ctx site loc n = true → k < n →
      pendingNotAt ctx site { loc with stmtIdx := loc.stmtIdx + k } = true := by
  intro n
  induction n with
  | zero =>
    intro _ _ hk
    exact absurd hk (Nat.not_lt_zero _)
  | succ m ih =>
    intro k h hk
    obtain ⟨hm, hrest⟩ := Bool.and_eq_true_iff.mp h
    by_cases he : k = m
    · subst he
      exact hm
    · exact ih hrest (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) he)

/-- State produced by executing a sequence of zero-padding `constImm r 0` statements. -/
def execConstZeroList (st : IRState) : List VReg → IRState
  | [] => st
  | r :: rs => execConstZeroList (st.setVReg r 0) rs

private theorem execConstZeroList_vreg_not_mem (st : IRState) (rs : List VReg) (x : VReg)
    (hx : x ∉ rs) : (execConstZeroList st rs).vregs x = st.vregs x := by
  induction rs generalizing st with
  | nil => rfl
  | cons r rs ih =>
    have hne : x ≠ r := fun h => hx (h ▸ List.mem_cons_self)
    have hmem : x ∉ rs := fun h => hx (List.mem_cons_of_mem r h)
    rw [execConstZeroList, ih (st.setVReg r 0) hmem]
    simp [IRState.setVReg, hne]

private theorem execConstZeroList_mem (st : IRState) (rs : List VReg) :
    (execConstZeroList st rs).mem = st.mem := by
  induction rs generalizing st with
  | nil => rfl
  | cons r rs ih => exact ih (st.setVReg r 0)

private theorem execConstZeroList_stackPtr (st : IRState) (rs : List VReg) :
    (execConstZeroList st rs).stackPtr = st.stackPtr := by
  induction rs generalizing st with
  | nil => rfl
  | cons r rs ih => exact ih (st.setVReg r 0)

private theorem execConstZeroList_rodataBytes (st : IRState) (rs : List VReg) :
    (execConstZeroList st rs).rodataBytes = st.rodataBytes := by
  induction rs generalizing st with
  | nil => rfl
  | cons r rs ih => exact ih (st.setVReg r 0)

private theorem bindParallelVals_rodataBytes (st : IRState) (ps : List (VReg × UInt64)) :
    (LowerProofs.bindParallelVals st ps).rodataBytes = st.rodataBytes := by
  induction ps generalizing st with
  | nil => rfl
  | cons p ps ih => exact ih (st.setVReg p.1 p.2)

private theorem parseErrConsts_length :
    ∀ {ss : List Stmt} {pads : List VReg} {tr : VReg},
      parseErrConsts ss = some (pads, tr) → ss.length = pads.length + 1 := by
  intro ss
  induction ss with
  | nil =>
    intro _ _ h
    simp [parseErrConsts] at h
  | cons s rest ih =>
    intro pads tr h
    cases s with
    | constImm r imm =>
      cases rest with
      | nil =>
        simp only [parseErrConsts] at h
        split at h
        · cases h
          rfl
        · contradiction
      | cons s2 rest2 =>
        simp only [parseErrConsts] at h
        split at h
        · obtain ⟨⟨ps, tr'⟩, hp, heq⟩ := Option.map_eq_some_iff.mp h
          cases heq
          have hlen := ih hp
          simpa using congrArg Nat.succ hlen
        · contradiction
    | _ =>
      cases rest
      all_goals simp [parseErrConsts] at h

private theorem errConsts_run {ctx : LowerCtx} {site : InlineSite} {loc : IRLoc} {blk : Block} :
    ∀ {pads : List VReg} {tr : VReg} {idx : Nat} {ic : IRCursor},
      parseErrConsts (blk.stmts.toList.drop idx) = some (pads, tr) →
      loc.func? ctx.target = some ic.func →
      ic.bid = loc.blockId →
      findBlock? ic.func.blocks.toList ic.bid = some blk →
      ic.stmts = blk.stmts.toList.drop idx →
      (∀ k, k ≤ pads.length → pendingNotAt ctx site { loc with stmtIdx := idx + k } = true) →
      let mid : IRCursor :=
        { ic with stmts := [], st := (execConstZeroList ic.st pads).setVReg tr 1 }
      IRSegs ctx.target ic mid ∧ GuardedFuture ctx site ic mid := by
  intro pads
  induction pads with
  | nil =>
    intro tr idx ic hparse hf hb hblk hstmts hpend
    have hdrop : blk.stmts.toList.drop idx = [.constImm tr 1] := by
      cases hss : blk.stmts.toList.drop idx with
      | nil => simp [hss, parseErrConsts] at hparse
      | cons s rest =>
        cases rest with
        | nil =>
          cases s with
          | constImm r imm =>
            simp only [hss, parseErrConsts] at hparse
            split at hparse
            · rename_i himm
              have himm' : imm = 1 := beq_iff_eq.mp himm
              cases hparse
              simp [himm']
            · contradiction
          | _ => simp [hss, parseErrConsts] at hparse
        | cons s2 rest2 =>
          cases s with
          | constImm r imm =>
            simp only [hss, parseErrConsts] at hparse
            split at hparse
            · obtain ⟨⟨ps, tr'⟩, _, heq⟩ := Option.map_eq_some_iff.mp hparse
              cases heq
            · contradiction
          | _ => simp [hss, parseErrConsts] at hparse
    have hstep : IRStep ctx.target ic { ic with stmts := [], st := ic.st.setVReg tr 1 } :=
      IRStep.plain (hstmts.trans hdrop) rfl rfl
    have hg := GuardedFuture.single_checked (hpend 0 (Nat.zero_le _))
      ⟨hf, hb, blk, hblk, by simpa using hstmts⟩ hstep
    exact ⟨IRSegs.single hstep, hg⟩
  | cons p ps ih =>
    intro tr idx ic hparse hf hb hblk hstmts hpend
    cases hss : blk.stmts.toList.drop idx with
    | nil => simp [hss, parseErrConsts] at hparse
    | cons s rest =>
      cases rest with
      | nil =>
        cases s with
        | constImm r imm =>
          simp only [hss, parseErrConsts] at hparse
          split at hparse
          · cases hparse
          · contradiction
        | _ => simp [hss, parseErrConsts] at hparse
      | cons s2 rest2 =>
        cases s with
        | constImm r imm =>
          simp only [hss, parseErrConsts] at hparse
          split at hparse
          · rename_i himm
            have himm' : imm = 0 := beq_iff_eq.mp himm
            obtain ⟨⟨ps', tr'⟩, hrest, heq⟩ := Option.map_eq_some_iff.mp hparse
            cases heq
            have hdrop1 : blk.stmts.toList.drop (idx + 1) = s2 :: rest2 := by
              have hd := congrArg (List.drop 1) hss
              simpa only [List.drop_drop, List.drop_succ_cons, List.drop_zero] using hd
            let next : IRCursor := { ic with stmts := s2 :: rest2, st := ic.st.setVReg p 0 }
            have hstep : IRStep ctx.target ic next :=
              IRStep.plain (hstmts.trans (by simpa [himm'] using hss)) rfl rfl
            have hg0 := GuardedFuture.single_checked (hpend 0 (Nat.zero_le _))
              ⟨hf, hb, blk, hblk, by simpa using hstmts⟩ hstep
            have hrest' : parseErrConsts (blk.stmts.toList.drop (idx + 1)) = some (ps', tr') := by
              rw [hdrop1]
              exact hrest
            have hpend' : ∀ k, k ≤ ps'.length →
                pendingNotAt ctx site { loc with stmtIdx := idx + 1 + k } = true := by
              intro k hk
              have hle : k + 1 ≤ (p :: ps').length := Nat.succ_le_succ hk
              simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hpend (k + 1) hle
            obtain ⟨hseg, hgf⟩ := ih (ic := next) hrest' hf hb hblk hdrop1.symm hpend'
            exact ⟨IRSegs.step hstep hseg, hg0.trans hgf⟩
          · contradiction
        | _ => simp [hss, parseErrConsts] at hparse

private theorem parseStructJoinHdr_spec {f : Func} {tgt : BlockId} {hdr : StructJoinHdr}
    (h : parseStructJoinHdr f tgt = some hdr) :
    ∃ tb, findBlock? f.blocks.toList tgt = some tb ∧
      hdr.joinBlk = tgt ∧
      tb.params.toList = hdr.tagParam :: hdr.valParams ∧
      hdr.valParams.head? = some hdr.errParam ∧
      listNoDup tb.params.toList = true := by
  unfold parseStructJoinHdr at h
  dsimp only [Bind.bind, Option.bind] at h
  cases htb : findBlock? f.blocks.toList tgt with
  | none => simp [htb] at h
  | some tb =>
    simp only [htb] at h
    cases hps : tb.params.toList with
    | nil => simp [hps] at h
    | cons t valParams =>
      simp only [hps] at h
      cases valParams with
      | nil => simp at h
      | cons e rest =>
        simp only at h
        split at h
        · contradiction
        · rename_i hnd
          cases hterm : tb.term with
          | brCmpImm op t' imm okBlk okArgs errBlk errArgs =>
            cases op with
            | eq =>
              simp only [hterm] at h
              split at h
              · contradiction
              · cases hok : findBlock? f.blocks.toList okBlk with
                | none => simp [hok] at h
                | some okB =>
                  simp only [hok] at h
                  cases herr : findBlock? f.blocks.toList errBlk with
                  | none => simp [herr] at h
                  | some errB =>
                    simp only [herr] at h
                    split at h
                    · contradiction
                    · cases h
                      have hnd' : listNoDup (t :: e :: rest) = true := by
                        cases hnl : listNoDup (t :: e :: rest)
                        · simp [hnl] at hnd
                        · rfl
                      exact ⟨tb, rfl, rfl, hps, rfl, by simpa [hps] using hnd'⟩
            | _ => simp [hterm] at h
          | _ => simp [hterm] at h

private theorem structOkArm?_spec {p : Program} {loc : IRLoc} {rep : VarRep} {arm : StructOkArm}
    (h : structOkArm? p loc rep = some arm) :
    rep = .ctorTag 0 [arm.okRep, .erased] ∧
    arm.tr ∉ arm.okRegs ∧
    consumeRegs? arm.okRep arm.okRegs = some [] ∧
    arm.hdr.valParams.length = arm.okRegs.length ∧
    ∃ f blk tb, loc.func? p = some f ∧
      findBlock? f.blocks.toList loc.blockId = some blk ∧
      blk.stmts.toList.drop loc.stmtIdx = [.constImm arm.tr 0] ∧
      blk.term = .jmp arm.hdr.joinBlk (arm.tr :: arm.okRegs).toArray ∧
      findBlock? f.blocks.toList arm.hdr.joinBlk = some tb ∧
      tb.params.toList = arm.hdr.tagParam :: arm.hdr.valParams ∧
      arm.hdr.valParams.head? = some arm.hdr.errParam ∧
      listNoDup tb.params.toList = true := by
  unfold structOkArm? at h
  dsimp only [Bind.bind, Option.bind] at h
  cases rep with
  | ctorTag k fs =>
    cases k with
    | zero =>
      cases fs with
      | cons okRep rest =>
        cases rest with
        | cons stRep tail =>
          cases stRep with
          | erased =>
            cases tail with
            | nil =>
              simp only at h
              cases hf : loc.func? p with
              | none => simp [hf] at h
              | some f =>
                simp only [hf] at h
                cases hb : findBlock? f.blocks.toList loc.blockId with
                | none => simp [hb] at h
                | some blk =>
                  simp only [hb] at h
                  cases hss : blk.stmts.toList.drop loc.stmtIdx with
                  | cons s1 rest1 =>
                    cases rest1 with
                    | nil =>
                      cases s1 with
                      | constImm tr imm =>
                        simp only [hss] at h
                        split at h
                        · contradiction
                        · rename_i himm
                          have himm0 : imm = 0 := by simpa using himm
                          cases hterm : blk.term with
                          | jmp tgt args =>
                            simp only [hterm] at h
                            cases hargs : args.toList with
                            | cons tr' okRegs =>
                              simp only [hargs] at h
                              split at h
                              · contradiction
                              · rename_i htr
                                have htrEq : tr' = tr := by
                                  cases hbe : (tr' != tr)
                                  · exact beq_iff_eq.mp (by simpa [bne] using hbe)
                                  · simp [hbe] at htr
                                have htrNotIn : tr ∉ okRegs := by
                                  intro hm
                                  have hbe : (tr' != tr) = false := by simp [htrEq]
                                  simp [hbe, hm] at htr
                                cases hc : consumeRegs? okRep okRegs with
                                | none => simp [hc] at h
                                | some rem =>
                                  cases rem with
                                  | nil =>
                                    simp only [hc] at h
                                    cases hhdr : parseStructJoinHdr f tgt with
                                    | none => simp [hhdr] at h
                                    | some hdr =>
                                      simp only [hhdr] at h
                                      split at h
                                      · contradiction
                                      · rename_i hlen
                                        have hlen' : hdr.valParams.length = okRegs.length := by
                                          simpa using hlen
                                        cases h
                                        obtain ⟨tb, htb, hjb, htp, hhd, hnd⟩ :=
                                          parseStructJoinHdr_spec hhdr
                                        have hargsEq : args = (tr :: okRegs).toArray := by
                                          apply Array.ext'
                                          simpa [htrEq] using hargs
                                        refine ⟨rfl, htrNotIn, hc, hlen', f, blk, tb, rfl, hb,
                                          by simpa [himm0] using hss,
                                          by simpa [hjb, hargsEq] using hterm,
                                          by simpa [hjb] using htb, htp, hhd, hnd⟩
                                  | cons _ _ => simp [hc] at h
                            | nil => simp [hargs] at h
                          | _ => simp [hterm] at h
                      | _ => simp [hss] at h
                    | cons _ _ => simp [hss] at h
                  | nil => simp [hss] at h
            | cons _ _ => simp at h
          | _ => simp at h
        | nil => simp at h
      | nil => simp at h
    | succ _ => simp at h
  | _ => simp at h

private theorem structErrArm?_spec {p : Program} {loc : IRLoc} {rep : VarRep} {arm : StructErrArm}
    (h : structErrArm? p loc rep = some arm) :
    rep = .ctorTag 1 [.reg arm.a, .erased] ∧
    arm.a ∉ arm.pads ∧
    arm.a ≠ arm.tr ∧
    arm.args.length = 1 + arm.hdr.valParams.length ∧
    (∃ restArgs, arm.args = arm.tr :: arm.a :: restArgs) ∧
    ∃ f blk tb, loc.func? p = some f ∧
      findBlock? f.blocks.toList loc.blockId = some blk ∧
      parseErrConsts (blk.stmts.toList.drop loc.stmtIdx) = some (arm.pads, arm.tr) ∧
      blk.term = .jmp arm.hdr.joinBlk arm.args.toArray ∧
      findBlock? f.blocks.toList arm.hdr.joinBlk = some tb ∧
      tb.params.toList = arm.hdr.tagParam :: arm.hdr.valParams ∧
      arm.hdr.valParams.head? = some arm.hdr.errParam ∧
      listNoDup tb.params.toList = true := by
  unfold structErrArm? at h
  dsimp only [Bind.bind, Option.bind] at h
  cases rep with
  | ctorTag k fs =>
    cases k with
    | succ k' =>
      cases k' with
      | zero =>
        cases fs with
        | cons r0 rest =>
          cases r0 with
          | reg a =>
            cases rest with
            | cons stRep tail =>
              cases stRep with
              | erased =>
                cases tail with
                | nil =>
                  simp only at h
                  cases hf : loc.func? p with
                  | none => simp [hf] at h
                  | some f =>
                    simp only [hf] at h
                    cases hb : findBlock? f.blocks.toList loc.blockId with
                    | none => simp [hb] at h
                    | some blk =>
                      simp only [hb] at h
                      cases hpc : parseErrConsts (blk.stmts.toList.drop loc.stmtIdx) with
                      | none => simp [hpc] at h
                      | some pr =>
                        rcases pr with ⟨pads, tr⟩
                        simp only [hpc] at h
                        split at h
                        · contradiction
                        · rename_i haSafe
                          have haNotIn : a ∉ pads := by
                            intro hm
                            simp [hm] at haSafe
                          have haNe : a ≠ tr := by
                            intro he
                            simp [he] at haSafe
                          cases hterm : blk.term with
                          | jmp tgt args =>
                            simp only [hterm] at h
                            cases hargs : args.toList with
                            | cons tr' tail1 =>
                              cases tail1 with
                              | cons a' restArgs =>
                                simp only [hargs] at h
                                split at h
                                · contradiction
                                · rename_i hta
                                  have htrEq : tr' = tr := by
                                    cases hbe : (tr' != tr)
                                    · exact beq_iff_eq.mp (by simpa [bne] using hbe)
                                    · simp [hbe] at hta
                                  have haEq : a' = a := by
                                    have hbe : (tr' != tr) = false := by simp [htrEq]
                                    simp only [hbe, Bool.false_or] at hta
                                    cases hae : (a' != a)
                                    · exact beq_iff_eq.mp (by simpa [bne] using hae)
                                    · simp [hae] at hta
                                  cases hhdr : parseStructJoinHdr f tgt with
                                  | none => simp [hhdr] at h
                                  | some hdr =>
                                    simp only [hhdr] at h
                                    split at h
                                    · contradiction
                                    · rename_i hlen
                                      have hlen' : 1 + restArgs.length = hdr.valParams.length := by
                                        simpa using hlen
                                      cases h
                                      obtain ⟨tb, htb, hjb, htp, hhd, hnd⟩ :=
                                        parseStructJoinHdr_spec hhdr
                                      have hargsArr : args = (tr' :: a' :: restArgs).toArray := by
                                        apply Array.ext'
                                        exact hargs
                                      refine ⟨rfl, haNotIn, haNe,
                                        by simp [← hlen', Nat.add_comm],
                                        ⟨restArgs, by simp [htrEq, haEq]⟩,
                                        f, blk, tb, rfl, hb, hpc,
                                        by simpa [hjb, hargsArr] using hterm,
                                        by simpa [hjb] using htb, htp, hhd, hnd⟩
                              | nil => simp [hargs] at h
                            | nil => simp [hargs] at h
                          | _ => simp [hterm] at h
                | cons _ _ => simp at h
              | _ => simp at h
            | nil => simp at h
          | _ => simp at h
        | nil => simp at h
      | succ _ => simp at h
    | zero => simp at h
  | _ => simp at h

theorem struct_ok_joinedStruct_match (st : IRState) (tr tagP errP : VReg)
    (okRep okRep' : VarRep) (okRegs valParams : List VReg) (im : VarMap) (v : MonoVal)
    (hnd : listNoDup (tagP :: valParams) = true)
    (hlen : valParams.length = okRegs.length)
    (htr : tr ∉ okRegs)
    (_hcons : consumeRegs? okRep okRegs = some [])
    (him : bindReps [] valParams (okRegs.map VarRep.reg) = some im)
    (hrm : repMatchesMap im okRep' okRep = true)
    (hok : (VarRep.ctorTag 0 [okRep, .erased]).Matches st v) :
    (VarRep.joinedStruct tagP okRep' errP).Matches
      (LowerProofs.bindBlockParams (tagP :: valParams).toArray (tr :: okRegs).toArray
        (st.setVReg tr 0)) v := by
  cases v with
  | ctor tag fs =>
    obtain ⟨rfl, hfs⟩ := hok
    cases fs with
    | nil => simp [VarRep.MatchesList] at hfs
    | cons payload rest =>
      cases rest with
      | nil => simp [VarRep.MatchesList] at hfs
      | cons stVal tail =>
        cases tail with
        | cons _ _ => simp [VarRep.MatchesList] at hfs
        | nil =>
          obtain ⟨hpay, hst, _⟩ := hfs
          have hstEr : stVal = .erased := by
            cases stVal
            all_goals simp_all [VarRep.Matches]
          subst stVal
          have hlenArr : (tagP :: valParams).toArray.size = (tr :: okRegs).toArray.size := by
            simp [hlen]
          have hlookup := ProgramRefinement.bindBlockParams_lookup (st.setVReg tr 0)
            (tagP :: valParams).toArray (tr :: okRegs).toArray hlenArr (by simpa using hnd)
          have htag0 : (LowerProofs.bindBlockParams (tagP :: valParams).toArray
              (tr :: okRegs).toArray (st.setVReg tr 0)).vregs tagP = 0 := by
            have h0 := hlookup.1 0 (by simp)
            simpa [IRState.setVReg] using h0
          simp only [VarRep.Matches, htag0, ite_true]
          refine ⟨payload, rfl, ?_⟩
          apply repMatchesMap_transport (im := im) ?_ okRep' okRep payload hrm hpay
          apply bindReps_reg_sound (m := []) (ps := valParams) (rs := okRegs)
            (fun _ _ hnil => by simp [VarMap.lookup?] at hnil) ?_ him
          intro i hi p r hp hr
          have hi' : i + 1 < (tagP :: valParams).toArray.size := by simpa using Nat.succ_lt_succ hi
          have hstep := hlookup.1 (i + 1) hi'
          have hpi : valParams[i] = p := (List.getElem?_eq_some_iff.mp hp).2
          have hri : okRegs[i]'(hlen ▸ hi) = r := (List.getElem?_eq_some_iff.mp hr).2
          have hrNe : r ≠ tr := fun he => htr (he ▸ hri ▸ List.getElem_mem (hlen ▸ hi))
          have hstep' : (LowerProofs.bindBlockParams (tagP :: valParams).toArray
              (tr :: okRegs).toArray (st.setVReg tr 0)).vregs p = (st.setVReg tr 0).vregs r := by
            simpa [hpi, hri] using hstep
          simpa [IRState.setVReg, hrNe] using hstep'
  | _ => simp [VarRep.Matches] at hok

theorem struct_err_joinedStruct_match (st : IRState) (pads : List VReg) (tr a tagP errP : VReg)
    (okRep' : VarRep) (valParams restArgs : List VReg) (v : MonoVal)
    (hnd : listNoDup (tagP :: valParams) = true)
    (hhead : valParams.head? = some errP)
    (hlen : 1 + restArgs.length = valParams.length)
    (haPads : a ∉ pads)
    (haTr : a ≠ tr)
    (herr : (VarRep.ctorTag 1 [.reg a, .erased]).Matches st v) :
    (VarRep.joinedStruct tagP okRep' errP).Matches
      (LowerProofs.bindBlockParams (tagP :: valParams).toArray (tr :: a :: restArgs).toArray
        ((execConstZeroList st pads).setVReg tr 1)) v := by
  cases v with
  | ctor tag fs =>
    obtain ⟨rfl, hfs⟩ := herr
    cases fs with
    | nil => simp [VarRep.MatchesList] at hfs
    | cons ev rest =>
      cases rest with
      | nil => simp [VarRep.MatchesList] at hfs
      | cons stVal tail =>
        cases tail with
        | cons _ _ => simp [VarRep.MatchesList] at hfs
        | nil =>
          obtain ⟨hev, hst, _⟩ := hfs
          have hstEr : stVal = .erased := by
            cases stVal
            all_goals simp_all [VarRep.Matches]
          subst stVal
          cases ev with
          | scalar w =>
            simp only [VarRep.Matches] at hev
            have hlenArr : (tagP :: valParams).toArray.size = (tr :: a :: restArgs).toArray.size := by
              simp [← hlen, Nat.add_comm]
            have hlookup := ProgramRefinement.bindBlockParams_lookup
              ((execConstZeroList st pads).setVReg tr 1)
              (tagP :: valParams).toArray (tr :: a :: restArgs).toArray hlenArr (by simpa using hnd)
            have htag1 : (LowerProofs.bindBlockParams (tagP :: valParams).toArray
                (tr :: a :: restArgs).toArray ((execConstZeroList st pads).setVReg tr 1)).vregs tagP = 1 := by
              have h0 := hlookup.1 0 (by simp)
              simpa [IRState.setVReg] using h0
            have htagNz : (LowerProofs.bindBlockParams (tagP :: valParams).toArray
                (tr :: a :: restArgs).toArray ((execConstZeroList st pads).setVReg tr 1)).vregs tagP ≠ 0 := by
              rw [htag1]
              decide
            cases valParams with
            | nil => simp at hhead
            | cons e' vrest =>
              simp only [List.head?_cons, Option.some.injEq] at hhead
              subst e'
              have herrEq : (LowerProofs.bindBlockParams (tagP :: errP :: vrest).toArray
                  (tr :: a :: restArgs).toArray ((execConstZeroList st pads).setVReg tr 1)).vregs errP = w := by
                have h1 := hlookup.1 1 (by simp)
                have h1' : (LowerProofs.bindBlockParams (tagP :: errP :: vrest).toArray
                    (tr :: a :: restArgs).toArray ((execConstZeroList st pads).setVReg tr 1)).vregs errP =
                    ((execConstZeroList st pads).setVReg tr 1).vregs a := by
                  simpa using h1
                rw [h1']
                simp only [IRState.setVReg, beq_iff_eq, haTr, ite_false]
                rw [execConstZeroList_vreg_not_mem st pads a haPads, hev]
              simp only [VarRep.Matches, htagNz, ite_false, herrEq]
          | _ => simp [VarRep.Matches] at hev
  | _ => simp [VarRep.Matches] at herr

def checkStructJoinOkSyntax (ctx : LowerCtx) (n : LowerNode) : Bool :=
  match n.rule, n.kont, n.srcCode with
  | .inline, .direct (some (j, dst)), .ret v => Id.run do
    let some t := ctx.cert.nodes[j]? | return false
    let some rep := n.varMap.lookup? v | return false
    let some arm := structOkArm? ctx.target n.irLoc rep | return false
    let some (.joinedStruct tagP okRep' errP) := t.varMap.lookup? dst | return false
    let some im := bindReps [] arm.hdr.valParams (arm.okRegs.map VarRep.reg) | return false
    let want := VarRep.joinedStruct tagP okRep' errP
    return decide (
      j ∈ n.succs ∧
      t.irLoc = ⟨n.irLoc.helperLabel?, arm.hdr.joinBlk, 0⟩ ∧
      tagP = arm.hdr.tagParam ∧ errP = arm.hdr.errParam ∧
      repMatchesMap im okRep' arm.okRep = true ∧
      (dst, want) ∈ t.varMap ∧
      (∀ p ∈ t.varMap, p.1 = dst → p.2 = want) ∧
      ∀ sg ∈ (modeOf ctx n.irLoc.helperLabel?).toList,
        sg.out ≠ arm.tr ∧ sg.out ≠ arm.hdr.tagParam ∧ ∀ r ∈ arm.hdr.valParams, sg.out ≠ r)
  | _, _, _ => false

def checkStructJoinOkReturn (ctx : LowerCtx) (n : LowerNode) : Bool :=
  checkStructJoinOkSyntax ctx n &&
    pendingNotAt ctx n.kont.site n.irLoc &&
    pendingNotAt ctx n.kont.site { n.irLoc with stmtIdx := n.irLoc.stmtIdx + 1 }

def checkStructJoinErrSyntax (ctx : LowerCtx) (n : LowerNode) : Bool :=
  match n.rule, n.kont, n.srcCode with
  | .inline, .direct (some (j, dst)), .ret v => Id.run do
    let some t := ctx.cert.nodes[j]? | return false
    let some rep := n.varMap.lookup? v | return false
    let some arm := structErrArm? ctx.target n.irLoc rep | return false
    let some (.joinedStruct tagP okRep' errP) := t.varMap.lookup? dst | return false
    let want := VarRep.joinedStruct tagP okRep' errP
    return decide (
      j ∈ n.succs ∧
      t.irLoc = ⟨n.irLoc.helperLabel?, arm.hdr.joinBlk, 0⟩ ∧
      tagP = arm.hdr.tagParam ∧ errP = arm.hdr.errParam ∧
      (dst, want) ∈ t.varMap ∧
      (∀ p ∈ t.varMap, p.1 = dst → p.2 = want) ∧
      allPendingNotAt ctx n.kont.site n.irLoc (arm.pads.length + 2) = true ∧
      ∀ sg ∈ (modeOf ctx n.irLoc.helperLabel?).toList,
        (∀ r ∈ arm.pads, sg.out ≠ r) ∧ sg.out ≠ arm.tr ∧
        sg.out ≠ arm.hdr.tagParam ∧ ∀ r ∈ arm.hdr.valParams, sg.out ≠ r)
  | _, _, _ => false

/-- Parsed erased/unit-payload 2-register joined-step return:
    `constImm p 0`, `constImm tr 0`, `jmp tgt #[tr, p]` into `tb(tagReg, payloadReg)`. -/
structure UnitJoinedArm where
  pay : VarRep
  p : VReg
  tr : VReg
  tgt : BlockId
  tagReg : VReg
  payloadReg : VReg
  deriving DecidableEq

/-- Recognize an erased, zero-field unit-ctor, or `unitAny` joined-step ok return. -/
def unitJoinedArm? (p : Program) (loc : IRLoc) (rep : VarRep) : Option UnitJoinedArm := do
  let .ctorTag 0 [pay, .erased] := rep | none
  if pay != .erased && pay != .ctorTag 0 [] && pay != .unitAny then none
  let f ← loc.func? p
  let blk ← findBlock? f.blocks.toList loc.blockId
  let [.constImm pr immP, .constImm tr immT] := blk.stmts.toList.drop loc.stmtIdx | none
  if immP != 0 || immT != 0 then none
  let .jmp tgt args := blk.term | none
  if args != #[tr, pr] then none
  let tb ← findBlock? f.blocks.toList tgt
  let [tagReg, payloadReg] := tb.params.toList | none
  if tagReg == payloadReg then none
  some ⟨pay, pr, tr, tgt, tagReg, payloadReg⟩

private theorem unitJoinedArm?_spec {p : Program} {loc : IRLoc} {rep : VarRep}
    {arm : UnitJoinedArm} (h : unitJoinedArm? p loc rep = some arm) :
    rep = .ctorTag 0 [arm.pay, .erased] ∧
    (arm.pay = .erased ∨ arm.pay = .ctorTag 0 [] ∨ arm.pay = .unitAny) ∧
    ∃ f blk tb, loc.func? p = some f ∧
      findBlock? f.blocks.toList loc.blockId = some blk ∧
      blk.stmts.toList.drop loc.stmtIdx = [.constImm arm.p 0, .constImm arm.tr 0] ∧
      blk.term = .jmp arm.tgt #[arm.tr, arm.p] ∧
      findBlock? f.blocks.toList arm.tgt = some tb ∧
      tb.params = #[arm.tagReg, arm.payloadReg] := by
  unfold unitJoinedArm? at h
  dsimp only [Bind.bind, Option.bind] at h
  cases rep with
  | ctorTag k fs =>
    cases k with
    | zero =>
      cases fs with
      | cons pay rest =>
        cases rest with
        | cons stRep tail =>
          cases stRep with
          | erased =>
            cases tail with
            | nil =>
              simp only at h
              split at h
              · contradiction
              · rename_i hpay
                have hpay' : pay = .erased ∨ pay = .ctorTag 0 [] ∨ pay = .unitAny := by
                  by_cases h1 : pay = .erased
                  · exact Or.inl h1
                  · by_cases h2 : pay = .ctorTag 0 []
                    · exact Or.inr (Or.inl h2)
                    · by_cases h3 : pay = .unitAny
                      · exact Or.inr (Or.inr h3)
                      · have hb1 : (pay != .erased) = true := bne_iff_ne.mpr h1
                        have hb2 : (pay != .ctorTag 0 []) = true := bne_iff_ne.mpr h2
                        have hb3 : (pay != .unitAny) = true := bne_iff_ne.mpr h3
                        simp [hb1, hb2, hb3] at hpay
                cases hf : loc.func? p with
                | none => simp [hf] at h
                | some f =>
                  simp only [hf] at h
                  cases hb : findBlock? f.blocks.toList loc.blockId with
                  | none => simp [hb] at h
                  | some blk =>
                    simp only [hb] at h
                    cases hss : blk.stmts.toList.drop loc.stmtIdx with
                    | cons s1 r1 =>
                      cases r1 with
                      | cons s2 r2 =>
                        cases r2 with
                        | nil =>
                          cases s1 with
                          | constImm pr immP =>
                            cases s2 with
                            | constImm tr immT =>
                              simp only [hss] at h
                              split at h
                              · contradiction
                              · rename_i himm
                                have himmP : immP = 0 := by
                                  cases hbe : (immP != 0)
                                  · exact beq_iff_eq.mp (by simpa [bne] using hbe)
                                  · simp [hbe] at himm
                                have himmT : immT = 0 := by
                                  have hbe : (immP != 0) = false := by simp [himmP]
                                  simp only [hbe, Bool.false_or] at himm
                                  cases hbt : (immT != 0)
                                  · exact beq_iff_eq.mp (by simpa [bne] using hbt)
                                  · simp [hbt] at himm
                                cases hterm : blk.term with
                                | jmp tgt args =>
                                  simp only [hterm] at h
                                  split at h
                                  · contradiction
                                  · rename_i hargs
                                    have hargsEq : args = #[tr, pr] := by
                                      cases hba : (args != #[tr, pr])
                                      · exact beq_iff_eq.mp (by simpa [bne] using hba)
                                      · simp [hba] at hargs
                                    cases htb : findBlock? f.blocks.toList tgt with
                                    | none => simp [htb] at h
                                    | some tb =>
                                      simp only [htb] at h
                                      cases hps : tb.params.toList with
                                      | cons tg restp =>
                                        cases restp with
                                        | cons pl tailp =>
                                          cases tailp with
                                          | nil =>
                                            simp only [hps] at h
                                            split at h
                                            · contradiction
                                            · cases h
                                              have htbArr : tb.params = #[tg, pl] := by
                                                apply Array.ext'
                                                exact hps
                                              exact ⟨rfl, hpay', f, blk, tb, rfl, hb,
                                                by simpa [himmP, himmT] using hss,
                                                by simpa [hargsEq] using hterm, htb, htbArr⟩
                                          | cons _ _ => simp [hps] at h
                                        | nil => simp [hps] at h
                                      | nil => simp [hps] at h
                                | _ => simp [hterm] at h
                            | _ => simp [hss] at h
                          | _ => simp [hss] at h
                        | cons _ _ => simp [hss] at h
                      | nil => simp [hss] at h
                    | nil => simp [hss] at h
            | cons _ _ => simp at h
          | _ => simp at h
        | nil => simp at h
      | nil => simp at h
    | succ _ => simp at h
  | _ => simp at h

private theorem static_step_matches_any (st st' : IRState) (pay : VarRep) (v : MonoVal)
    (hpay : pay = .erased ∨ pay = .ctorTag 0 [] ∨ pay = .unitAny)
    (hm : (VarRep.ctorTag 0 [pay, .erased]).Matches st v) :
    (VarRep.ctorTag 0 [pay, .erased]).Matches st' v := by
  cases v with
  | ctor tag fs =>
    obtain ⟨rfl, hfs⟩ := hm
    cases fs with
    | nil => simp [VarRep.MatchesList] at hfs
    | cons a rest =>
      cases rest with
      | nil => simp [VarRep.MatchesList] at hfs
      | cons b tail =>
        cases tail with
        | cons _ _ => simp [VarRep.MatchesList] at hfs
        | nil =>
          obtain ⟨ha, hb, _⟩ := hfs
          refine ⟨rfl, ?_, ?_, True.intro⟩
          · rcases hpay with rfl | rfl | rfl
            · cases a
              all_goals simp_all [VarRep.Matches]
            · cases a with
              | ctor t as =>
                obtain ⟨rfl, has⟩ := ha
                cases as with
                | nil => exact ⟨rfl, True.intro⟩
                | cons _ _ => simp [VarRep.MatchesList] at has
              | _ => simp [VarRep.Matches] at ha
            · exact ha
          · cases b
            all_goals simp_all [VarRep.Matches]
  | _ => simp [VarRep.Matches] at hm

def checkUnitJoinedReturn (ctx : LowerCtx) (n : LowerNode) : Bool :=
  match n.rule, n.kont, n.srcCode with
  | .inline, .direct (some (j, dst)), .ret v => Id.run do
    let some t := ctx.cert.nodes[j]? | return false
    let some rep := n.varMap.lookup? v | return false
    let some arm := unitJoinedArm? ctx.target n.irLoc rep | return false
    let wantStatic := VarRep.ctorTag 0 [arm.pay, .erased]
    let wantJoined := VarRep.joinedStruct arm.tagReg arm.pay arm.payloadReg
    let wantAny := VarRep.joinedStruct arm.tagReg .unitAny arm.payloadReg
    return decide (
      j ∈ n.succs ∧
      t.irLoc = ⟨n.irLoc.helperLabel?, arm.tgt, 0⟩ ∧
      arm.tagReg ≠ arm.payloadReg ∧
      (((dst, wantStatic) ∈ t.varMap ∧ ∀ p ∈ t.varMap, p.1 = dst → p.2 = wantStatic) ∨
        ((dst, wantJoined) ∈ t.varMap ∧ ∀ p ∈ t.varMap, p.1 = dst → p.2 = wantJoined) ∨
        ((dst, wantAny) ∈ t.varMap ∧ ∀ p ∈ t.varMap, p.1 = dst → p.2 = wantAny)) ∧
      allPendingNotAt ctx n.kont.site n.irLoc 3 = true ∧
      ∀ sg ∈ (modeOf ctx n.irLoc.helperLabel?).toList,
        sg.out ≠ arm.p ∧ sg.out ≠ arm.tr ∧ sg.out ≠ arm.tagReg ∧ sg.out ≠ arm.payloadReg)
  | _, _, _ => false

theorem checkUnitJoinedReturn_sound (ctx : LowerCtx) (n : LowerNode)
    (h : checkUnitJoinedReturn ctx n = true) :
    LowerABIEndToEnd.NodeSimulationABI ctx n := by
  unfold checkUnitJoinedReturn at h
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
    obtain ⟨hj, hloc, hneTP, hdstChoice, hpendAll, hsafe⟩ := of_decide_eq_true h
    obtain ⟨hrepEq, hpay, f, blk0, tb, hf0, hb0, hss, hterm, htb, hparams⟩ :=
      unitJoinedArm?_spec harm
    intro ks x ms ic cs hrel _
    obtain ⟨code, env, k, mc, hms, hc, hk, hd, hf, hb1, ⟨blk, hblk, hstmts⟩,
      hmem, hen, hsp, hro, hv, hjp⟩ := hrel
    have hff : ic.func = f := Option.some.inj (hf.symm.trans hf0)
    have hbb : blk = blk0 := by
      apply Option.some.inj
      rw [hff, hb1] at hblk
      exact hblk.symm.trans hb0
    subst blk
    have hstmts' : ic.stmts = [.constImm arm.p 0, .constImm arm.tr 0] := hstmts.trans hss
    let mid0 : IRCursor := { ic with stmts := [.constImm arm.tr 0], st := ic.st.setVReg arm.p 0 }
    let mid1 : IRCursor := { mid0 with stmts := [], st := mid0.st.setVReg arm.tr 0 }
    have hstep0 : IRStep ctx.target ic mid0 := IRStep.plain hstmts' rfl rfl
    have hstep1 : IRStep ctx.target mid0 mid1 := IRStep.plain rfl rfl rfl
    have hfind : findBlock? ic.func.blocks.toList arm.tgt = some tb := by
      rw [hff]
      exact htb
    let out : IRCursor :=
      { mid1 with
        bid := arm.tgt
        stmts := tb.stmts.toList
        st := LowerProofs.bindBlockParams tb.params #[arm.tr, arm.p] mid1.st }
    have hstep2 : IRStep ctx.target mid1 out := by
      apply IRStep.jump (c := mid1) (blk := blk0) (tb := tb) (args := #[arm.tr, arm.p]) rfl hblk
        (by simp [hterm, evalIRTerm]) hfind
      simp [hparams]
    have hguarded : GuardedFuture ctx n.kont.site ic out := by
      have hg0 : GuardedFuture ctx n.kont.site ic mid0 := by
        apply GuardedFuture.single_checked (allPendingNotAt_get hpendAll (k := 0) (by decide)) ?_ hstep0
        exact ⟨hf, hb1, blk0, hblk, by simpa using hstmts⟩
      have hg1 : GuardedFuture ctx n.kont.site mid0 mid1 := by
        apply GuardedFuture.single_checked (allPendingNotAt_get hpendAll (k := 1) (by decide)) ?_ hstep1
        refine ⟨hf, hb1, blk0, hblk, ?_⟩
        change [.constImm arm.tr 0] = blk0.stmts.toList.drop (n.irLoc.stmtIdx + 1)
        have hm : (blk0.stmts.toList.drop n.irLoc.stmtIdx).drop 1 = [.constImm arm.tr 0] := by
          rw [hss]
          rfl
        simpa only [List.drop_drop] using hm.symm
      have hg2 : GuardedFuture ctx n.kont.site mid1 out := by
        apply GuardedFuture.single_checked (allPendingNotAt_get hpendAll (k := 2) (by decide)) ?_ hstep2
        refine ⟨hf, hb1, blk0, hblk, ?_⟩
        change [] = blk0.stmts.toList.drop (n.irLoc.stmtIdx + 2)
        have hm : (blk0.stmts.toList.drop n.irLoc.stmtIdx).drop 2 = [] := by
          rw [hss]
          rfl
        simpa only [List.drop_drop] using hm.symm
      exact (hg0.trans hg1).trans hg2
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
          have hseg : IRSegs ctx.target ic out :=
            IRSegs.step hstep0 (IRSegs.step hstep1 (IRSegs.single hstep2))
          refine ⟨j, (ctx.mem_succsOf_of_mem hj), t, ks, out, cs, ht, StackSegs.of_segs hseg cs, ?_⟩
          refine ⟨_, _, _, _, rfl, hbody.symm, ?_, hdepth, ?_, ?_, ⟨tb, hfind, ?_⟩,
            ?_, hen, ?_, ?_, ?_, ?_⟩
          · change ABIFramesScoped ctx x (modeOf ctx t.irLoc.helperLabel?) out t.irLoc.helperLabel? t.kont _ _ _
            rw [hloc]
            apply ABIFramesScoped.transport hrest (hguarded.pop ht)
            intro sg hsg
            obtain ⟨h1, h2, h3, h4⟩ := hsafe sg (by simp [hsg])
            simp [out, mid1, mid0, LowerProofs.bindBlockParams, bindParallelVals, hparams,
              IRState.setVReg, h1, h2, h3, h4]
          · rw [hloc]
            exact hf
          · rw [hloc]
          · rw [hloc]
            rfl
          · simpa [out, mid1, mid0, LowerProofs.bindBlockParams, bindParallelVals_mem,
              IRState.setVReg] using hmem
          · simpa [out, mid1, mid0, LowerProofs.bindBlockParams,
              LowerProofs.bindParallelVals_stackPtr, IRState.setVReg] using hsp
          · simpa [out, mid1, mid0, LowerProofs.bindBlockParams, bindParallelVals_rodataBytes,
              IRState.setVReg] using hro
          · intro p hp
            by_cases he : p.1 = dst
            · obtain ⟨val, hval, hm⟩ := hv _ (LowerInline.lookup_mem hr)
              refine ⟨val, by simpa [MonoEnv.bind, he] using hx.symm.trans hval, ?_⟩
              rw [hrepEq] at hm
              have hstatic := static_step_matches_any ic.st out.st arm.pay val hpay hm
              rcases hdstChoice with ⟨_, hdst⟩ | hdstRest
              · rw [hdst p hp he]
                exact hstatic
              · have htag0 : out.st.vregs arm.tagReg = 0 := by
                  simp [out, mid1, LowerProofs.bindBlockParams, bindParallelVals, hparams,
                    IRState.setVReg, hneTP]
                have hex : ∃ a, val = .ctor 0 [a, .erased] ∧ arm.pay.Matches out.st a := by
                  cases val with
                  | ctor tag vs =>
                    obtain ⟨rfl, hvs⟩ := hstatic
                    cases vs with
                    | nil => simp [VarRep.MatchesList] at hvs
                    | cons a rest =>
                      cases rest with
                      | nil => simp [VarRep.MatchesList] at hvs
                      | cons b tail =>
                        cases tail with
                        | cons _ _ => simp [VarRep.MatchesList] at hvs
                        | nil =>
                          obtain ⟨ha, hb', _⟩ := hvs
                          have hbEq : b = .erased := by
                            cases b
                            all_goals simp_all [VarRep.Matches]
                          subst hbEq
                          exact ⟨a, rfl, ha⟩
                  | _ => simp [VarRep.Matches] at hstatic
                obtain ⟨a, rfl, ha⟩ := hex
                rcases hdstRest with ⟨_, hdst⟩ | ⟨_, hdst⟩
                · rw [hdst p hp he]
                  simp only [VarRep.Matches, htag0, ↓reduceIte]
                  exact ⟨a, rfl, ha⟩
                · rw [hdst p hp he]
                  simp only [VarRep.Matches, htag0, ↓reduceIte]
                  refine ⟨a, rfl, ?_⟩
                  rcases hpay with hpe | hpe | hpe
                  · rw [hpe] at ha
                    cases a
                    all_goals simp_all [VarRep.Matches]
                  · rw [hpe] at ha
                    cases a with
                    | ctor t' fs' =>
                      obtain ⟨rfl, hfs'⟩ := ha
                      cases fs' with
                      | nil => exact Or.inr rfl
                      | cons _ _ => simp [VarRep.MatchesList] at hfs'
                    | _ => simp [VarRep.Matches] at ha
                  · rw [hpe] at ha
                    exact ha
            · obtain ⟨val, hval, hm⟩ := hsave p hp he
              exact ⟨val, by simpa [MonoEnv.bind, he] using hval, hm out (hguarded.2 _ (.head ht))⟩
          · exact htjp out (hguarded.2 _ (.head ht))
  next => contradiction

/-- Parsed pure-jump flattened-struct inline return join: at block end, `jmp tgt args` into `tb`
    where `args` are the exact flattened registers of the returned `VarRep`. -/
structure FlatJoinArm where
  rep : VarRep
  tgt : BlockId
  args : List VReg
  params : List VReg
  deriving DecidableEq

/-- Recognize a pure-jump flattened-struct inline return join (e.g. `Prod` into 2-param block). -/
def flatJoinArm? (p : Program) (loc : IRLoc) (rep : VarRep) : Option FlatJoinArm := do
  let f ← loc.func? p
  let blk ← findBlock? f.blocks.toList loc.blockId
  if loc.stmtIdx != blk.stmts.size then none
  let .jmp tgt args := blk.term | none
  if args.isEmpty then none
  let [] ← consumeRegs? rep args.toList | none
  let tb ← findBlock? f.blocks.toList tgt
  if tb.params.size != args.size || !listNoDup tb.params.toList then none
  some ⟨rep, tgt, args.toList, tb.params.toList⟩

private theorem flatJoinArm?_spec {p : Program} {loc : IRLoc} {rep : VarRep} {arm : FlatJoinArm}
    (h : flatJoinArm? p loc rep = some arm) :
    arm.rep = rep ∧
    consumeRegs? rep arm.args = some [] ∧
    arm.params.length = arm.args.length ∧
    listNoDup arm.params = true ∧
    ∃ f blk tb, loc.func? p = some f ∧
      findBlock? f.blocks.toList loc.blockId = some blk ∧
      loc.stmtIdx = blk.stmts.size ∧
      blk.term = .jmp arm.tgt arm.args.toArray ∧
      findBlock? f.blocks.toList arm.tgt = some tb ∧
      tb.params.toList = arm.params := by
  unfold flatJoinArm? at h
  dsimp only [Bind.bind, Option.bind] at h
  cases hf : loc.func? p with
  | none => simp [hf] at h
  | some f =>
    simp only [hf] at h
    cases hb : findBlock? f.blocks.toList loc.blockId with
    | none => simp [hb] at h
    | some blk =>
      simp only [hb] at h
      split at h
      · contradiction
      · rename_i hidx
        have hidxEq : loc.stmtIdx = blk.stmts.size := by simpa using hidx
        cases hterm : blk.term with
        | jmp tgt args =>
          simp only [hterm] at h
          split at h
          · contradiction
          · cases hc : consumeRegs? rep args.toList with
            | none => simp [hc] at h
            | some rem =>
              cases rem with
              | cons _ _ => simp [hc] at h
              | nil =>
                simp only [hc] at h
                cases htb : findBlock? f.blocks.toList tgt with
                | none => simp [htb] at h
                | some tb =>
                  simp only [htb] at h
                  split at h
                  · contradiction
                  · rename_i hok
                    have hlen : tb.params.size = args.size := by
                      cases hbl : (tb.params.size != args.size)
                      · exact beq_iff_eq.mp (by simpa [bne] using hbl)
                      · simp [hbl] at hok
                    have hnd : listNoDup tb.params.toList = true := by
                      have hbl : (tb.params.size != args.size) = false := by simp [hlen]
                      simp only [hbl, Bool.false_or] at hok
                      cases hnl : listNoDup tb.params.toList
                      · simp [hnl] at hok
                      · rfl
                    cases h
                    refine ⟨rfl, hc, by simpa using hlen, hnd, f, blk, tb, rfl, hb, hidxEq,
                      hterm, htb, rfl⟩
        | _ => simp [hterm] at h

def checkFlatJoinReturn (ctx : LowerCtx) (n : LowerNode) : Bool :=
  match n.rule, n.kont, n.srcCode with
  | .inline, .direct (some (j, dst)), .ret v => Id.run do
    let some t := ctx.cert.nodes[j]? | return false
    let some rep := n.varMap.lookup? v | return false
    let some arm := flatJoinArm? ctx.target n.irLoc rep | return false
    let some rep' := t.varMap.lookup? dst | return false
    let some im := bindReps [] arm.params (arm.args.map VarRep.reg) | return false
    return decide (
      j ∈ n.succs ∧
      t.irLoc = ⟨n.irLoc.helperLabel?, arm.tgt, 0⟩ ∧
      repMatchesMap im rep' rep = true ∧
      (dst, rep') ∈ t.varMap ∧
      (∀ p ∈ t.varMap, p.1 = dst → p.2 = rep') ∧
      pendingNotAt ctx n.kont.site n.irLoc = true ∧
      ∀ sg ∈ (modeOf ctx n.irLoc.helperLabel?).toList, ∀ r ∈ arm.params, sg.out ≠ r)
  | _, _, _ => false

theorem checkFlatJoinReturn_sound (ctx : LowerCtx) (n : LowerNode)
    (h : checkFlatJoinReturn ctx n = true) :
    LowerABIEndToEnd.NodeSimulationABI ctx n := by
  unfold checkFlatJoinReturn at h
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
    obtain ⟨hj, hloc, hrm, _, hdst, hguard, hsafe⟩ := of_decide_eq_true h
    obtain ⟨_, hcons, hlen, hnd, f, blk0, tb, hf0, hb0, hidx, hterm, htb, hparams⟩ :=
      flatJoinArm?_spec harm
    intro ks x ms ic cs hrel _
    obtain ⟨code, env, k, mc, hms, hc, hk, hd, hf, hb1, ⟨blk, hblk, hstmts⟩,
      hmem, hen, hsp, hro, hv, hjp⟩ := hrel
    have hff : ic.func = f := Option.some.inj (hf.symm.trans hf0)
    have hbb : blk = blk0 := by
      apply Option.some.inj
      rw [hff, hb1] at hblk
      exact hblk.symm.trans hb0
    subst blk
    have hstmtsEmpty : ic.stmts = [] := by
      rw [hstmts, hidx]
      exact List.drop_of_length_le (by simp)
    have hfind : findBlock? ic.func.blocks.toList arm.tgt = some tb := by
      rw [hff]
      exact htb
    let out : IRCursor :=
      { ic with
        bid := arm.tgt
        stmts := tb.stmts.toList
        st := LowerProofs.bindBlockParams tb.params arm.args.toArray ic.st }
    have hpsLen : tb.params.size = arm.args.toArray.size := by
      have := congrArg List.length hparams
      simpa [hlen] using this
    have hstep : IRStep ctx.target ic out :=
      IRStep.jump hstmtsEmpty hblk (by simp [hterm, evalIRTerm]) hfind (by simp [hpsLen])
    have hguarded : GuardedFuture ctx n.kont.site ic out :=
      GuardedFuture.single_checked hguard ⟨hf, hb1, blk0, hblk, hstmts⟩ hstep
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
          refine ⟨j, (ctx.mem_succsOf_of_mem hj), t, ks, out, cs, ht, StackSegs.of_segs (IRSegs.single hstep) cs, ?_⟩
          refine ⟨_, _, _, _, rfl, hbody.symm, ?_, hdepth, ?_, ?_, ⟨tb, hfind, ?_⟩,
            ?_, hen, ?_, ?_, ?_, ?_⟩
          · change ABIFramesScoped ctx x (modeOf ctx t.irLoc.helperLabel?) out t.irLoc.helperLabel? t.kont _ _ _
            rw [hloc]
            apply ABIFramesScoped.transport hrest (hguarded.pop ht)
            intro sg hsg
            have hout : out.st.vregs sg.out = ic.st.vregs sg.out := by
              apply bindParallelVals_vregs_not_mem
              intro r w hrw he
              have hmem := (List.of_mem_zip hrw).1
              rw [hparams] at hmem
              exact hsafe sg (by simp [hsg]) r hmem he.symm
            exact hout.symm
          · rw [hloc]
            exact hf
          · rw [hloc]
          · rw [hloc]
            rfl
          · simpa [out, LowerProofs.bindBlockParams, bindParallelVals_mem] using hmem
          · simpa [out, LowerProofs.bindBlockParams,
              LowerProofs.bindParallelVals_stackPtr] using hsp
          · simpa [out, LowerProofs.bindBlockParams, bindParallelVals_rodataBytes] using hro
          · intro p hp
            by_cases he : p.1 = dst
            · obtain ⟨val, hval, hm⟩ := hv _ (LowerInline.lookup_mem hr)
              refine ⟨val, by simpa [MonoEnv.bind, he] using hx.symm.trans hval, ?_⟩
              rw [hdst p hp he]
              apply repMatchesMap_transport (im := im) ?_ rep' rep val hrm hm
              apply bindReps_reg_sound (m := []) (ps := arm.params) (rs := arm.args)
                (fun _ _ hnil => by simp [VarMap.lookup?] at hnil) ?_ him
              intro i hi pr ar hpr har
              have hi' : i < tb.params.size := by
                have hsz : tb.params.size = arm.params.length := by
                  simpa [Array.length_toList] using congrArg List.length hparams
                omega
              have hlookup := (ProgramRefinement.bindBlockParams_lookup ic.st tb.params
                arm.args.toArray hpsLen (by simpa [hparams] using hnd)).1 i hi'
              have hpi : tb.params.toList[i] = pr := by
                have hp0 := (List.getElem?_eq_some_iff.mp hpr).2
                simpa [hparams] using hp0
              have hai : arm.args[i]'(hlen ▸ hi) = ar := (List.getElem?_eq_some_iff.mp har).2
              simpa only [out, hpi, hai] using hlookup
            · obtain ⟨val, hval, hm⟩ := hsave p hp he
              exact ⟨val, by simpa [MonoEnv.bind, he] using hval, hm out (hguarded.2 _ (.head ht))⟩
          · exact htjp out (hguarded.2 _ (.head ht))
  next => contradiction

def checkStructJoinReturn (ctx : LowerCtx) (n : LowerNode) : Bool :=
  checkStructJoinOkReturn ctx n || checkStructJoinErrSyntax ctx n ||
    checkUnitJoinedReturn ctx n || checkFlatJoinReturn ctx n ||
    LowerTagFlatJoin.checkTagFlatReturn ctx n

theorem checkStructJoinOkReturn_sound (ctx : LowerCtx) (n : LowerNode)
    (h : checkStructJoinOkReturn ctx n = true) :
    LowerABIEndToEnd.NodeSimulationABI ctx n := by
  unfold checkStructJoinOkReturn at h
  obtain ⟨hfirst, hguardMid⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hsyn, hguard⟩ := Bool.and_eq_true_iff.mp hfirst
  unfold checkStructJoinOkSyntax at hsyn
  split at hsyn
  next j dst v hrule hmode hcode =>
    dsimp only [Id.run, Bind.bind, Pure.pure] at hsyn
    split at hsyn
    all_goals try contradiction
    rename_i t ht
    split at hsyn
    all_goals try contradiction
    rename_i rep hr
    split at hsyn
    all_goals try contradiction
    rename_i arm harm
    split at hsyn
    all_goals try contradiction
    rename_i tagP okRep' errP hwant
    split at hsyn
    all_goals try contradiction
    rename_i im him
    obtain ⟨hj, hloc, htagEq, herrEq, hrm, _, hdst, hsafe⟩ := of_decide_eq_true hsyn
    subst htagEq
    subst herrEq
    obtain ⟨hrepEq, htrNotIn, hcons, hlen, f, blk0, tb, hf0, hb0, hss, hterm, htb,
      hparams, hhead, hnd⟩ := structOkArm?_spec harm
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
    have hfind : findBlock? ic.func.blocks.toList arm.hdr.joinBlk = some tb := by
      rw [hff]
      exact htb
    let out : IRCursor :=
      { mid with
        bid := arm.hdr.joinBlk
        stmts := tb.stmts.toList
        st := LowerProofs.bindBlockParams tb.params (arm.tr :: arm.okRegs).toArray mid.st }
    have hstep2 : IRStep ctx.target mid out := by
      apply IRStep.jump (c := mid) (blk := blk0) (tb := tb)
        (args := (arm.tr :: arm.okRegs).toArray) rfl hblk (by simp [hterm, evalIRTerm]) hfind
      have hpsSize : tb.params.size = 1 + arm.hdr.valParams.length := by
        have := congrArg List.length hparams
        simpa [Nat.add_comm] using this
      simp [hpsSize, hlen, Nat.add_comm]
    have hguarded : GuardedFuture ctx n.kont.site ic out := by
      have hg := GuardedFuture.single_checked hguard ⟨hf, hb1, blk0, hblk, hstmts⟩ hstep1
      apply hg.trans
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
          have hseg : IRSegs ctx.target ic out := IRSegs.step hstep1 (IRSegs.single hstep2)
          refine ⟨j, (ctx.mem_succsOf_of_mem hj), t, ks, out, cs, ht, StackSegs.of_segs hseg cs, ?_⟩
          refine ⟨_, _, _, _, rfl, hbody.symm, ?_, hdepth, ?_, ?_, ⟨tb, hfind, ?_⟩,
            ?_, hen, ?_, ?_, ?_, ?_⟩
          · change ABIFramesScoped ctx x (modeOf ctx t.irLoc.helperLabel?) out t.irLoc.helperLabel? t.kont _ _ _
            rw [hloc]
            apply ABIFramesScoped.transport hrest (hguarded.pop ht)
            intro sg hsg
            obtain ⟨h1, h2, h3⟩ := hsafe sg (by simp [hsg])
            have hmid : mid.st.vregs sg.out = ic.st.vregs sg.out := by
              simp [mid, IRState.setVReg, h1]
            have hout : out.st.vregs sg.out = mid.st.vregs sg.out := by
              apply bindParallelVals_vregs_not_mem
              intro r v hr he
              have hmem := (List.of_mem_zip hr).1
              rw [hparams] at hmem
              rcases List.mem_cons.mp hmem with rfl | hmem'
              · exact h2 he.symm
              · exact h3 r hmem' he.symm
            exact (hout.trans hmid).symm
          · rw [hloc]
            exact hf
          · rw [hloc]
          · rw [hloc]
            rfl
          · simpa [out, mid, LowerProofs.bindBlockParams, bindParallelVals_mem, IRState.setVReg] using hmem
          · simpa [out, mid, LowerProofs.bindBlockParams,
              LowerProofs.bindParallelVals_stackPtr, IRState.setVReg] using hsp
          · simpa [out, mid, LowerProofs.bindBlockParams, bindParallelVals_rodataBytes,
              IRState.setVReg] using hro
          · intro p hp
            by_cases he : p.1 = dst
            · obtain ⟨val, hval, hm⟩ := hv _ (LowerInline.lookup_mem hr)
              refine ⟨val, by simpa [MonoEnv.bind, he] using hx.symm.trans hval, ?_⟩
              rw [hdst p hp he]
              rw [hrepEq] at hm
              have htbArr : tb.params = (arm.hdr.tagParam :: arm.hdr.valParams).toArray := by
                apply Array.ext'
                exact hparams
              simpa only [out, mid, htbArr] using
                struct_ok_joinedStruct_match ic.st arm.tr arm.hdr.tagParam arm.hdr.errParam
                  arm.okRep okRep' arm.okRegs arm.hdr.valParams im val
                  (by simpa [hparams] using hnd) hlen htrNotIn hcons him hrm hm
            · obtain ⟨val, hval, hm⟩ := hsave p hp he
              exact ⟨val, by simpa [MonoEnv.bind, he] using hval, hm out (hguarded.2 _ (.head ht))⟩
          · exact htjp out (hguarded.2 _ (.head ht))
  next => contradiction

theorem checkStructJoinErrSyntax_sound (ctx : LowerCtx) (n : LowerNode)
    (h : checkStructJoinErrSyntax ctx n = true) :
    LowerABIEndToEnd.NodeSimulationABI ctx n := by
  unfold checkStructJoinErrSyntax at h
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
    rename_i tagP okRep' errP hwant
    obtain ⟨hj, hloc, htagEq, herrEq, _, hdst, hpendAll, hsafe⟩ := of_decide_eq_true h
    subst htagEq
    subst herrEq
    obtain ⟨hrepEq, haPads, haTr, hargsLen, ⟨restArgs, hargsEq⟩, f, blk0, tb, hf0, hb0, hpc,
      hterm, htb, hparams, hhead, hnd⟩ := structErrArm?_spec harm
    intro ks x ms ic cs hrel _
    obtain ⟨code, env, k, mc, hms, hc, hk, hd, hf, hb1, ⟨blk, hblk, hstmts⟩,
      hmem, hen, hsp, hro, hv, hjp⟩ := hrel
    have hff : ic.func = f := Option.some.inj (hf.symm.trans hf0)
    have hbb : blk = blk0 := by
      apply Option.some.inj
      rw [hff, hb1] at hblk
      exact hblk.symm.trans hb0
    subst blk
    have hpendPrefix : ∀ k, k ≤ arm.pads.length →
        pendingNotAt ctx n.kont.site { n.irLoc with stmtIdx := n.irLoc.stmtIdx + k } = true := by
      intro k hk
      exact allPendingNotAt_get hpendAll (Nat.lt_trans (Nat.lt_succ_of_le hk) (Nat.lt_succ_self _))
    obtain ⟨hsegPrefix, hgfPrefix⟩ := errConsts_run hpc hf hb1 hblk hstmts hpendPrefix
    let mid : IRCursor :=
      { ic with stmts := [], st := (execConstZeroList ic.st arm.pads).setVReg arm.tr 1 }
    have hfind : findBlock? ic.func.blocks.toList arm.hdr.joinBlk = some tb := by
      rw [hff]
      exact htb
    let out : IRCursor :=
      { mid with
        bid := arm.hdr.joinBlk
        stmts := tb.stmts.toList
        st := LowerProofs.bindBlockParams tb.params arm.args.toArray mid.st }
    have hstepJump : IRStep ctx.target mid out := by
      apply IRStep.jump (c := mid) (blk := blk0) (tb := tb)
        (args := arm.args.toArray) rfl hblk (by simp [hterm, evalIRTerm]) hfind
      have hpsSize : tb.params.size = 1 + arm.hdr.valParams.length := by
        have := congrArg List.length hparams
        simpa [Nat.add_comm] using this
      simp [hpsSize, hargsLen]
    have hguardJump : pendingNotAt ctx n.kont.site
        { n.irLoc with stmtIdx := n.irLoc.stmtIdx + (arm.pads.length + 1) } = true :=
      allPendingNotAt_get hpendAll (Nat.lt_succ_self _)
    have hguarded : GuardedFuture ctx n.kont.site ic out := by
      apply hgfPrefix.trans
      apply GuardedFuture.single_checked hguardJump ?_ hstepJump
      refine ⟨hf, hb1, blk0, hblk, ?_⟩
      change [] = blk0.stmts.toList.drop (n.irLoc.stmtIdx + (arm.pads.length + 1))
      have hlenDrop := parseErrConsts_length hpc
      have hm : (blk0.stmts.toList.drop n.irLoc.stmtIdx).drop (arm.pads.length + 1) = [] :=
        List.drop_eq_nil_of_le (Nat.le_of_eq hlenDrop)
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
          have hseg : IRSegs ctx.target ic out := hsegPrefix.trans (IRSegs.single hstepJump)
          refine ⟨j, (ctx.mem_succsOf_of_mem hj), t, ks, out, cs, ht, StackSegs.of_segs hseg cs, ?_⟩
          refine ⟨_, _, _, _, rfl, hbody.symm, ?_, hdepth, ?_, ?_, ⟨tb, hfind, ?_⟩,
            ?_, hen, ?_, ?_, ?_, ?_⟩
          · change ABIFramesScoped ctx x (modeOf ctx t.irLoc.helperLabel?) out t.irLoc.helperLabel? t.kont _ _ _
            rw [hloc]
            apply ABIFramesScoped.transport hrest (hguarded.pop ht)
            intro sg hsg
            obtain ⟨hpads, htr, htag, hvals⟩ := hsafe sg (by simp [hsg])
            have hmid : mid.st.vregs sg.out = ic.st.vregs sg.out := by
              simp only [mid, IRState.setVReg, beq_iff_eq, htr, ite_false]
              exact execConstZeroList_vreg_not_mem ic.st arm.pads sg.out
                (fun hm => hpads sg.out hm rfl)
            have hout : out.st.vregs sg.out = mid.st.vregs sg.out := by
              apply bindParallelVals_vregs_not_mem
              intro r v hr he
              have hmem := (List.of_mem_zip hr).1
              rw [hparams] at hmem
              rcases List.mem_cons.mp hmem with rfl | hmem'
              · exact htag he.symm
              · exact hvals r hmem' he.symm
            exact (hout.trans hmid).symm
          · rw [hloc]
            exact hf
          · rw [hloc]
          · rw [hloc]
            rfl
          · simpa [out, mid, LowerProofs.bindBlockParams, bindParallelVals_mem,
              execConstZeroList_mem, IRState.setVReg] using hmem
          · simpa [out, mid, LowerProofs.bindBlockParams, LowerProofs.bindParallelVals_stackPtr,
              execConstZeroList_stackPtr, IRState.setVReg] using hsp
          · simpa [out, mid, LowerProofs.bindBlockParams, bindParallelVals_rodataBytes,
              execConstZeroList_rodataBytes, IRState.setVReg] using hro
          · intro p hp
            by_cases he : p.1 = dst
            · obtain ⟨val, hval, hm⟩ := hv _ (LowerInline.lookup_mem hr)
              refine ⟨val, by simpa [MonoEnv.bind, he] using hx.symm.trans hval, ?_⟩
              rw [hdst p hp he]
              rw [hrepEq] at hm
              have htbArr : tb.params = (arm.hdr.tagParam :: arm.hdr.valParams).toArray := by
                apply Array.ext'
                exact hparams
              have hrestLen : 1 + restArgs.length = arm.hdr.valParams.length := by
                have := hargsLen
                rw [hargsEq] at this
                simp [Nat.add_comm] at this
                omega
              simpa only [out, mid, htbArr, hargsEq] using
                struct_err_joinedStruct_match ic.st arm.pads arm.tr arm.a
                  arm.hdr.tagParam arm.hdr.errParam okRep' arm.hdr.valParams restArgs val
                  (by simpa [hparams] using hnd) hhead hrestLen haPads haTr hm
            · obtain ⟨val, hval, hm⟩ := hsave p hp he
              exact ⟨val, by simpa [MonoEnv.bind, he] using hval, hm out (hguarded.2 _ (.head ht))⟩
          · exact htjp out (hguarded.2 _ (.head ht))
  next => contradiction

theorem checkStructJoinReturn_sound (ctx : LowerCtx) (n : LowerNode)
    (h : checkStructJoinReturn ctx n = true) :
    LowerABIEndToEnd.NodeSimulationABI ctx n := by
  unfold checkStructJoinReturn at h
  rcases Bool.or_eq_true_iff.mp h with hfour | htag
  · rcases Bool.or_eq_true_iff.mp hfour with hprev | hflat
    · rcases Bool.or_eq_true_iff.mp hprev with hprev2 | hunit
      · rcases Bool.or_eq_true_iff.mp hprev2 with hok | herr
        · exact checkStructJoinOkReturn_sound ctx n hok
        · exact checkStructJoinErrSyntax_sound ctx n herr
      · exact checkUnitJoinedReturn_sound ctx n hunit
    · exact checkFlatJoinReturn_sound ctx n hflat
  · exact LowerTagFlatJoin.checkTagFlatReturn_sound ctx n htag

end LeanSVM.Compiler.LowerStructJoinReturn

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerStructJoinReturn."

#print axioms LeanSVM.Compiler.LowerStructJoinReturn.checkStructJoinOkReturn_sound
#print axioms LeanSVM.Compiler.LowerStructJoinReturn.checkStructJoinErrSyntax_sound
#print axioms LeanSVM.Compiler.LowerStructJoinReturn.checkStructJoinReturn_sound
