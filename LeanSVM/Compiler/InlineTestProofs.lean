/-
  LeanSVM.Compiler.InlineTestProofs
  Translation validation of the two steps of `Optimize.invertLoop?` that no other pass has:
    - `OptPassKind.addParams`: block parameters that nothing reads, added;
    - `OptPassKind.inlineTest`: a block that jumps to a block without statements takes the terminator of that
      block itself.
  The step between them is a copy propagation, checked as `OptPassKind.forwardOpt`.
-/
import LeanSVM.Compiler.OptimizeProofs
import LeanSVM.Verify.Hygiene

namespace LeanSVM.Compiler.OptimizeProofs

open LeanSVM
open LeanSVM.SBPF
open LeanSVM.Compiler
open LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.LowerProofs
open LeanSVM.Compiler.ProgramRefinement

/-- The terminator of a block is unchanged, or it was a jump to a block `h` without statements and is now
    the terminator of `h`, which reads the arguments of the jump where it read the parameters of `h`. -/
def checkInlineTestTerm (get : BlockId → Option Block) (private_ : List VReg) (t t' : Term) : Bool :=
  decide (t' = t) ||
  match t with
  | .jmp tgt args =>
    match get tgt with
    | some h =>
      h.stmts.isEmpty && !h.term.edges.isEmpty && h.params.toList.all private_.contains &&
      decide (t' = h.term.mapUses (edgeArg h.params args))
    | none => false
  | _ => false

/-- `checkInlineTestStep` with the block lookup of `f` as a function. `private_`: registers that no block
    reads but the one that has them as parameters. After the step they are no longer set on every path. -/
def checkInlineTestStepWith (get : BlockId → Option Block) (f f' : Func) (private_ : List VReg) : Bool :=
  (f.params == f'.params) &&
  checkBlocksCFG f.params f.blocks.toList &&
  checkBlocksCFG f'.params f'.blocks.toList &&
  (f.blocks.size == f'.blocks.size) &&
  (List.zip f.blocks.toList f'.blocks.toList).all fun (b, b') =>
    let reads (u : VReg) := !private_.contains u || b.params.toList.contains u
    (b.id == b'.id) &&
    sameArr b.params b'.params &&
    decide (b.stmts.toList = b'.stmts.toList) &&
    b.stmts.toList.all (fun s => s.usedRegs.toList.all reads) &&
    b.term.usedRegs.toList.all reads &&
    checkInlineTestTerm get private_ b.term b'.term

/-- Translation validator for `Optimize.mergeTestPass` and the last step of `Optimize.invertLoop?`. -/
def checkInlineTestStep (f f' : Func) (private_ : List VReg) : Bool :=
  checkInlineTestStepWith (blockTable f.blocks.toList).get f f' private_

theorem checkInlineTestStep_eq (f f' : Func) (private_ : List VReg) :
    checkInlineTestStep f f' private_ =
      checkInlineTestStepWith (findBlock? f.blocks.toList) f f' private_ := by
  rw [checkInlineTestStep, funext (blockTable_get f.blocks.toList)]

/-- Certificate producer: the parameters of the blocks whose terminator was put in place of a jump. -/
def computeInlineTestCert (f f' : Func) : List VReg :=
  (f.blocks.toList.zip f'.blocks.toList).flatMap fun (b, b') =>
    match b.term with
    | .jmp tgt _ =>
      if b'.term == b.term then []
      else ((findBlock? f.blocks.toList tgt).map (·.params.toList)).getD []
    | _ => []

/-- What `runIRBlocks` does with the result of a terminator. -/
private def finishTerm {σ : Type} (P : Program) (sys : IRSyscallSem σ) (f : Func) (k : Nat) (st : IRState)
    (env : σ) : IRTermResult → IREnd σ
  | .ret v => .halted v st.mem env
  | .retTagWord t w => .haltedTagWord t w st.mem env
  | .trap => .stuck
  | .jump tgt args =>
    match findBlock? f.blocks.toList tgt with
    | none => .stuck
    | some tb =>
      if args.size == tb.params.size then runIRBlocks P sys f k tgt (LowerProofs.bindBlockParams tb.params args st) env
      else .stuck

private theorem runIRBlocks_succ {σ : Type} (P : Program) (sys : IRSyscallSem σ) (f : Func) (k : Nat)
    (bid : BlockId) (b : Block) (st : IRState) (env : σ) (h : findBlock? f.blocks.toList bid = some b) :
    runIRBlocks P sys f (k + 1) bid st env =
      match runIRBlocks.runIRStmts P sys k b.stmts.toList st env with
      | .refused r => .refused r
      | .stuck => .stuck
      | .ok st1 env1 => finishTerm P sys f k st1 env1 (evalIRTerm b.term st1) := by
  rw [runIRBlocks.eq_2, h]
  dsimp only
  cases runIRBlocks.runIRStmts P sys k b.stmts.toList st env with
  | refused _ => rfl
  | stuck => rfl
  | ok st1 env1 =>
    dsimp only
    cases evalIRTerm b.term st1 with
    | jump tgt args =>
      simp only [finishTerm]
      cases findBlock? f.blocks.toList tgt with
      | none => rfl
      | some tb => rfl
    | _ => rfl

/-- The result of a terminator with its edge arguments renamed. -/
private def renameArgs (s : VReg → VReg) : IRTermResult → IRTermResult
  | .jump tgt args => .jump tgt (mapRegs s args)
  | r => r

private theorem evalIRTerm_mapUses (t : Term) (s : VReg → VReg) (st1 st2 : IRState)
    (h : ∀ u ∈ t.usedRegs.toList, st2.vregs (s u) = st1.vregs u) :
    evalIRTerm (t.mapUses s) st2 = renameArgs s (evalIRTerm t st1) := by
  cases t with
  | jmp tgt args => rfl
  | br c t ta e ea =>
    have hc := h c (by simp [Term.usedRegs])
    simp only [Term.mapUses, evalIRTerm, hc]
    split <;> rfl
  | brCmp op l r t ta e ea =>
    have hl := h l (by simp [Term.usedRegs])
    have hr := h r (by simp [Term.usedRegs])
    simp only [Term.mapUses, evalIRTerm, hl, hr]
    split <;> rfl
  | brCmpImm op l imm t ta e ea =>
    have hl := h l (by simp [Term.usedRegs])
    simp only [Term.mapUses, evalIRTerm, hl]
    split <;> rfl
  | ret v =>
    have hv := h v (by simp [Term.usedRegs])
    simp only [Term.mapUses, evalIRTerm, hv, renameArgs]
  | unreach => rfl
  | retTagWord a b =>
    have ha := h a (by simp [Term.usedRegs])
    have hb := h b (by simp [Term.usedRegs])
    simp only [Term.mapUses, evalIRTerm, ha, hb, renameArgs]

private theorem evalIRTerm_congr (t : Term) (st1 st2 : IRState)
    (h : ∀ u ∈ t.usedRegs.toList, st2.vregs u = st1.vregs u) :
    evalIRTerm t st2 = evalIRTerm t st1 := by
  have hId : t.mapUses id = t := by
    cases t
    all_goals simp [Term.mapUses, mapRegs]
  have hE := evalIRTerm_mapUses t id st1 st2 h
  rw [hId] at hE
  rw [hE]
  cases evalIRTerm t st1 with
  | jump tgt args => simp [renameArgs, mapRegs]
  | _ => rfl

private theorem args_of_evalIRTerm (t : Term) (st : IRState) (tgt : BlockId) (args : Array VReg)
    (h : evalIRTerm t st = .jump tgt args) :
    (tgt, args) ∈ t.edges ∧ ∀ u ∈ args.toList, u ∈ t.usedRegs.toList := by
  cases t with
  | jmp a b => cases h; exact ⟨by simp [Term.edges], fun u hu => hu⟩
  | br c t ta e ea =>
    simp only [evalIRTerm] at h
    split at h
    all_goals
      cases h
      exact ⟨by simp [Term.edges], fun u hu => by
        rw [Array.mem_toList_iff] at hu ⊢
        simp [Term.usedRegs, hu]⟩
  | brCmp op l r t ta e ea =>
    simp only [evalIRTerm] at h
    split at h
    all_goals
      cases h
      exact ⟨by simp [Term.edges], fun u hu => by
        rw [Array.mem_toList_iff] at hu ⊢
        simp [Term.usedRegs, hu]⟩
  | brCmpImm op l imm t ta e ea =>
    simp only [evalIRTerm] at h
    split at h
    all_goals
      cases h
      exact ⟨by simp [Term.edges], fun u hu => by
        rw [Array.mem_toList_iff] at hu ⊢
        simp [Term.usedRegs, hu]⟩
  | ret v => cases h
  | unreach => cases h
  | retTagWord a b => cases h

/-- The private registers that `b` does not have as parameters. -/
private def unset (private_ : List VReg) (b : Block) : List VReg :=
  private_.filter (fun u => !b.params.toList.contains u)

private theorem not_unset_of_reads (private_ : List VReg) (b : Block) (u : VReg)
    (h : (!private_.contains u || b.params.toList.contains u) = true) : u ∉ unset private_ b := by
  intro hm
  obtain ⟨hIn, hNot⟩ := List.mem_filter.mp hm
  have hc := List.contains_iff_mem.mpr hIn
  rw [hc] at h
  rw [Bool.not_eq_true'] at hNot
  rw [hNot] at h
  cases h

/-- The value that `edgeArg` finds is the one that the edge binds. -/
private theorem bind_vregs_edgeArg (ps args : Array VReg) (st : IRState) (u : VReg)
    (hLen : args.size = ps.size) (hNoDup : listNoDup ps.toList = true) :
    (LowerProofs.bindBlockParams ps args st).vregs u = st.vregs (edgeArg ps args u) := by
  unfold LowerProofs.bindBlockParams edgeArg
  cases hF : (ps.toList.zip args.toList).find? (fun p => p.1 == u) with
  | some q =>
    obtain ⟨r, a⟩ := q
    have hr : r = u := by simpa using List.find?_some hF
    subst hr
    exact bindParallelVals_find_vreg ps.toList (args.toList.map st.vregs) st r (st.vregs a) (by simp [hLen]) hNoDup
      (find_zip_map ps.toList args.toList st.vregs r a hF)
  | none =>
    refine bindParallelVals_vregs_not_mem ps.toList _ st u (fun hu => ?_)
    obtain ⟨i, hi, hiu⟩ := List.getElem_of_mem hu
    have hia : i < args.toList.length := by
      have := hi; simp only [Array.length_toList] at this ⊢; omega
    have hz : (u, args.toList[i]) ∈ ps.toList.zip args.toList := by
      rw [← hiu, ← List.getElem_zip (h := by simp only [List.length_zip]; omega)]
      exact List.getElem_mem _
    have := List.find?_eq_none.mp hF _ hz
    simp at this

private theorem edgeArg_mem (ps args : Array VReg) (u : VReg) :
    edgeArg ps args u ∈ args.toList ∨ (edgeArg ps args u = u ∧ (args.size = ps.size → u ∉ ps.toList)) := by
  unfold edgeArg
  cases hF : (ps.toList.zip args.toList).find? (fun p => p.1 == u) with
  | some q =>
    obtain ⟨r, a⟩ := q
    exact Or.inl (List.of_mem_zip (List.mem_of_find?_eq_some hF)).2
  | none =>
    refine Or.inr ⟨rfl, fun hLen hu => ?_⟩
    obtain ⟨i, hi, hiu⟩ := List.getElem_of_mem hu
    have hia : i < args.toList.length := by
      have := hi; simp only [Array.length_toList] at this ⊢; omega
    have hz : (u, args.toList[i]) ∈ ps.toList.zip args.toList := by
      rw [← hiu, ← List.getElem_zip (h := by simp only [List.length_zip]; omega)]
      exact List.getElem_mem _
    have := List.find?_eq_none.mp hF _ hz
    simp at this

/-- Two edges into `b` that bind the same values, from states that agree on every register that is not
    private, give states that agree on every register that `b` may read. -/
private theorem bind_agree (private_ : List VReg) (b : Block) (a1 a2 : Array VReg) (s1 s2 : IRState)
    (hMem : s1.mem = s2.mem) (hSp : s1.stackPtr = s2.stackPtr)
    (hRo : s1.rodataBase = s2.rodataBase ∧ s1.rodataBytes = s2.rodataBytes)
    (hVal : a1.toList.map s1.vregs = a2.toList.map s2.vregs) (hLen : a1.size = b.params.size)
    (hRest : ∀ u, u ∉ private_ → s1.vregs u = s2.vregs u) :
    VRegsAgreeOutside (unset private_ b) (LowerProofs.bindBlockParams b.params a1 s1)
      (LowerProofs.bindBlockParams b.params a2 s2) := by
  unfold LowerProofs.bindBlockParams
  rw [← hVal]
  refine ⟨by simp [hMem], by simp [hSp], by simp [hRo.1, hRo.2], fun u hu => ?_⟩
  by_cases hP : u ∈ b.params.toList
  · exact bindParallelVals_eq_of_mem b.params.toList _ s1 s2 (by simp [hLen]) u hP
  · rw [bindParallelVals_vregs_not_mem _ _ _ _ hP, bindParallelVals_vregs_not_mem _ _ _ _ hP]
    refine hRest u (fun hIn => hu (List.mem_filter.mpr ⟨hIn, ?_⟩))
    rw [Bool.not_eq_true']
    exact Bool.eq_false_iff.mpr (fun hc => hP (List.contains_iff_mem.mp hc))

/-- The blocks of `F` and `G` with the same number have the same parameters. -/
private def SameParams (F G : Func) : Prop :=
  ∀ bid, (findBlock? F.blocks.toList bid = none ∧ findBlock? G.blocks.toList bid = none) ∨
    ∃ b b', findBlock? F.blocks.toList bid = some b ∧ findBlock? G.blocks.toList bid = some b' ∧
      b.params = b'.params

/-- Runs of `F` from a block are runs of `G` from it, with fuel `k` and `m`. -/
private def Follows {σ : Type} (P : Program) (sys : IRSyscallSem σ) (private_ : List VReg) (F G : Func)
    (k m : Nat) : Prop :=
  ∀ (bid : BlockId) (b : Block) (s1 s2 : IRState) (env : σ) (o : IREnd σ), o ≠ .stuck →
    findBlock? F.blocks.toList bid = some b → VRegsAgreeOutside (unset private_ b) s1 s2 →
    runIRBlocks P sys F k bid s1 env = o → runIRBlocks P sys G m bid s2 env = o

/-- The same result of a terminator, up to the names of the edge arguments, is followed alike. -/
private theorem finishTerm_follows {σ : Type} (P : Program) (sys : IRSyscallSem σ) (private_ : List VReg)
    (F G : Func) (k m : Nat) (hSame : SameParams F G) (hF : Follows P sys private_ F G k m)
    (r1 r2 : IRTermResult) (s1 s2 : IRState) (env : σ) (o : IREnd σ) (ho : o ≠ .stuck)
    (hMem : s1.mem = s2.mem) (hSp : s1.stackPtr = s2.stackPtr)
    (hRo : s1.rodataBase = s2.rodataBase ∧ s1.rodataBytes = s2.rodataBytes)
    (hRest : ∀ u, u ∉ private_ → s1.vregs u = s2.vregs u)
    (hR : r1 = r2 ∧ (∀ tgt args, r1 = .jump tgt args → args.toList.map s1.vregs = args.toList.map s2.vregs) ∨
      ∃ tgt a1 a2, r1 = .jump tgt a1 ∧ r2 = .jump tgt a2 ∧ a1.toList.map s1.vregs = a2.toList.map s2.vregs)
    (h : finishTerm P sys F k s1 env r1 = o) : finishTerm P sys G m s2 env r2 = o := by
  have hJump : ∀ tgt (a1 a2 : Array VReg), a1.toList.map s1.vregs = a2.toList.map s2.vregs →
      finishTerm P sys F k s1 env (.jump tgt a1) = o → finishTerm P sys G m s2 env (.jump tgt a2) = o := by
    intro tgt a1 a2 hVal h
    have hSz : a1.size = a2.size := by simpa using congrArg List.length hVal
    simp only [finishTerm] at h ⊢
    rcases hSame tgt with ⟨hn, _⟩ | ⟨b, b', hb, hb', hp⟩
    · rw [hn] at h; exact absurd h.symm ho
    · rw [hb] at h
      rw [hb']
      dsimp only at h ⊢
      rw [← hp, ← hSz]
      split at h
      · rename_i hAr
        rw [ite_eq_left hAr]
        exact hF tgt b _ _ env o ho hb
          (bind_agree private_ b a1 a2 s1 s2 hMem hSp hRo hVal (beq_iff_eq.mp hAr) hRest) h
      · exact absurd h.symm ho
  rcases hR with ⟨rfl, hArgs⟩ | ⟨tgt, a1, a2, rfl, rfl, hVal⟩
  · cases r1 with
    | jump tgt args => exact hJump tgt args args (hArgs tgt args rfl) h
    | ret v => simpa only [finishTerm, hMem] using h
    | retTagWord a b => simpa only [finishTerm, hMem] using h
    | trap => exact h
  · exact hJump tgt a1 a2 hVal h

/-- What the checker gives for a pair of blocks with the same place. -/
private structure PairOk (f : Func) (private_ : List VReg) (b b' : Block) : Prop where
  params : b.params = b'.params
  stmts : b.stmts = b'.stmts
  stmtUses : ∀ s ∈ b.stmts.toList, ∀ u ∈ s.usedRegs.toList, u ∉ unset private_ b
  termUses : ∀ u ∈ b.term.usedRegs.toList, u ∉ unset private_ b
  term : checkInlineTestTerm (findBlock? f.blocks.toList) private_ b.term b'.term = true

/-- A jump of `f` to an empty block `h`, and the terminator of `h` in its place: the states and the results
    from which both go on. -/
private theorem inlined_result (private_ : List VReg) (b h : Block) (args : Array VReg) (st1 st2 : IRState)
    (hAg : VRegsAgreeOutside (unset private_ b) st1 st2) (hLen : args.size = h.params.size)
    (hNoDup : listNoDup h.params.toList = true) (hPriv : ∀ p ∈ h.params.toList, p ∈ private_)
    (hArgs : ∀ u ∈ args.toList, u ∉ unset private_ b) (hUses : ∀ u ∈ h.term.usedRegs.toList, u ∉ unset private_ h) :
    let sh := LowerProofs.bindBlockParams h.params args st1
    evalIRTerm (h.term.mapUses (edgeArg h.params args)) st2 =
        renameArgs (edgeArg h.params args) (evalIRTerm h.term sh) ∧
      (∀ tgt a, evalIRTerm h.term sh = .jump tgt a →
        a.toList.map sh.vregs = (mapRegs (edgeArg h.params args) a).toList.map st2.vregs) ∧
      sh.mem = st2.mem ∧ sh.stackPtr = st2.stackPtr ∧
      (sh.rodataBase = st2.rodataBase ∧ sh.rodataBytes = st2.rodataBytes) ∧
      ∀ u, u ∉ private_ → sh.vregs u = st2.vregs u := by
  intro sh
  have hOut : ∀ u, u ∉ private_ → u ∉ unset private_ b := fun u hu hm => hu (List.mem_filter.mp hm).1
  have hVal : ∀ u ∈ h.term.usedRegs.toList, st2.vregs (edgeArg h.params args u) = sh.vregs u := by
    intro u hu
    rw [bind_vregs_edgeArg h.params args st1 u hLen hNoDup]
    rcases edgeArg_mem h.params args u with hm | ⟨he, hn⟩
    · exact (hAg.2.2.2 _ (hArgs _ hm)).symm
    · rw [he]
      refine (hAg.2.2.2 u (hOut u (fun hIn => ?_))).symm
      refine hUses u hu (List.mem_filter.mpr ⟨hIn, ?_⟩)
      rw [Bool.not_eq_true']
      exact Bool.eq_false_iff.mpr (fun hc => hn hLen (List.contains_iff_mem.mp hc))
  refine ⟨evalIRTerm_mapUses _ _ sh st2 hVal, fun tgt a hJ => ?_, ?_, ?_, ?_, fun u hu => ?_⟩
  · simp only [mapRegs, List.map_map]
    refine List.map_congr_left (fun u hu => ?_)
    exact (hVal u ((args_of_evalIRTerm _ _ _ _ hJ).2 u hu)).symm
  · simp [sh, LowerProofs.bindBlockParams, hAg.1]
  · simp [sh, LowerProofs.bindBlockParams, hAg.2.1]
  · simp [sh, LowerProofs.bindBlockParams, hAg.2.2.1.1, hAg.2.2.1.2]
  · have hn : u ∉ h.params.toList := fun hm => hu (hPriv u hm)
    simp only [sh, LowerProofs.bindBlockParams]
    rw [bindParallelVals_vregs_not_mem _ _ _ _ hn]
    exact hAg.2.2.2 u (hOut u hu)

private theorem follows_mono {σ : Type} {P : Program} {sys : IRSyscallSem σ} {private_ : List VReg} {F G : Func}
    {k m n : Nat} (hmn : m ≤ n) (h : Follows P sys private_ F G k m) : Follows P sys private_ F G k n :=
  fun bid b s1 s2 env o ho hb hAg hRun =>
    (runIRBlocks_fuel_mono P sys m n hmn).1 G bid s2 env o ho (h bid b s1 s2 env o ho hb hAg hRun)

/-- A block without statements is its terminator. -/
private theorem runIRBlocks_empty {σ : Type} (P : Program) (sys : IRSyscallSem σ) (f : Func) (k : Nat)
    (bid : BlockId) (b : Block) (st : IRState) (env : σ) (h : findBlock? f.blocks.toList bid = some b)
    (hE : b.stmts.isEmpty = true) :
    runIRBlocks P sys f (k + 1) bid st env = finishTerm P sys f k st env (evalIRTerm b.term st) := by
  have hNil : b.stmts.toList = [] := by
    rw [Array.isEmpty_iff] at hE; rw [hE]
  rw [runIRBlocks_succ P sys f k bid b st env h, hNil, runIRStmts_nil]

private theorem agreeOutside_symm {dead : List VReg} {s1 s2 : IRState} (h : VRegsAgreeOutside dead s1 s2) :
    VRegsAgreeOutside dead s2 s1 :=
  ⟨h.1.symm, h.2.1.symm, ⟨h.2.2.1.1.symm, h.2.2.1.2.symm⟩, fun u hu => (h.2.2.2 u hu).symm⟩

private theorem params_noDup (params : Array VReg) (blocks : List Block)
    (hCfg : checkBlocksCFG params blocks = true) (b : Block) (hb : b ∈ blocks) :
    listNoDup b.params.toList = true := by
  rw [checkBlocksCFG_eq] at hCfg
  unfold checkBlocksCFGWith at hCfg
  simp only [Bool.and_eq_true, List.all_eq_true] at hCfg
  exact (hCfg.2 b hb).1.1

/-- **`checkInlineTestStep` is sound**: `f` and `f'` end alike on every input, with every table of helpers
    and every model of the syscalls. -/
theorem checkInlineTestStep_sound {σ : Type} (sys : IRSyscallSem σ) (f f' : Func) (private_ : List VReg)
    (hCheck : checkInlineTestStep f f' private_ = true) : FuncSameProgEquiv sys f f' := by
  rw [checkInlineTestStep_eq] at hCheck
  unfold checkInlineTestStepWith at hCheck
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hCheck
  obtain ⟨⟨⟨⟨hPar, hCfg1⟩, _⟩, hSz⟩, hBlks⟩ := hCheck
  have hLen : f.blocks.toList.length = f'.blocks.toList.length := by simpa using hSz
  have hIds : ∀ p ∈ f.blocks.toList.zip f'.blocks.toList, p.1.id = p.2.id := fun p hp => (hBlks p hp).1.1.1.1.1
  have hPair : ∀ bid, (findBlock? f.blocks.toList bid = none ∧ findBlock? f'.blocks.toList bid = none) ∨
      ∃ b b', findBlock? f.blocks.toList bid = some b ∧ findBlock? f'.blocks.toList bid = some b' ∧
        PairOk f private_ b b' := by
    intro bid
    rcases findBlock_zip_corresp _ _ hLen hIds bid with hn | ⟨b, b', hm, hb, hb'⟩
    · exact Or.inl hn
    · obtain ⟨⟨⟨⟨⟨_, hP⟩, hS⟩, hSU⟩, hTU⟩, hT⟩ := hBlks (b, b') hm
      refine Or.inr ⟨b, b', hb, hb', ⟨?_, ?_, ?_, ?_, hT⟩⟩
      · exact (sameArr_iff ..).mp hP
      · exact Array.toList_inj.mp (of_decide_eq_true hS)
      · exact fun s hs u hu => not_unset_of_reads private_ b u (hSU s hs u hu)
      · exact fun u hu => not_unset_of_reads private_ b u (hTU u hu)
  have hSame : SameParams f f' := fun bid => by
    rcases hPair bid with hn | ⟨b, b', hb, hb', hOk⟩
    · exact Or.inl hn
    · exact Or.inr ⟨b, b', hb, hb', hOk.params⟩
  have hSame' : SameParams f' f := fun bid => by
    rcases hPair bid with hn | ⟨b, b', hb, hb', hOk⟩
    · exact Or.inl hn.symm
    · exact Or.inr ⟨b', b, hb', hb, hOk.params.symm⟩
  have hUnset : ∀ b b' : Block, b.params = b'.params → unset private_ b = unset private_ b' := fun b b' h => by
    unfold unset; rw [h]
  -- What the inlined terminator needs.
  have hInl : ∀ b b' : Block, PairOk f private_ b b' → b ∈ f.blocks.toList → b'.term = b.term ∨
      ∃ tgt args h, b.term = .jmp tgt args ∧ findBlock? f.blocks.toList tgt = some h ∧
        h.stmts.isEmpty = true ∧ b'.term = h.term.mapUses (edgeArg h.params args) ∧
        args.size = h.params.size ∧ listNoDup h.params.toList = true ∧ (∀ p ∈ h.params.toList, p ∈ private_) ∧
        (∀ u ∈ args.toList, u ∉ unset private_ b) ∧ ∀ u ∈ h.term.usedRegs.toList, u ∉ unset private_ h := by
    intro b b' hOk hbm
    have hT := hOk.term
    unfold checkInlineTestTerm at hT
    rw [Bool.or_eq_true, decide_eq_true_eq] at hT
    rcases hT with hEq | hT
    · exact Or.inl hEq
    · cases hTm : b.term with
      | jmp tgt args =>
        rw [hTm] at hT
        dsimp only at hT
        cases hF : findBlock? f.blocks.toList tgt with
        | none => rw [hF] at hT; cases hT
        | some h =>
          rw [hF] at hT
          simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hT
          obtain ⟨⟨⟨hE, _⟩, hPriv⟩, hEq⟩ := hT
          obtain ⟨tb, hTb, hAr⟩ := checkBlocksCFG_edge_arity f.params f.blocks.toList hCfg1 b hbm tgt args
            (by rw [hTm]; simp [Term.edges])
          rw [hF] at hTb; cases hTb
          have hOkH : ∀ u ∈ h.term.usedRegs.toList, u ∉ unset private_ h := by
            rcases hPair tgt with ⟨hn, _⟩ | ⟨c, c', hc, _, hcOk⟩
            · rw [hF] at hn; cases hn
            · rw [hF] at hc; cases hc; exact hcOk.termUses
          exact Or.inr ⟨tgt, args, h, rfl, hF, hE, hEq, hAr.symm,
            params_noDup f.params f.blocks.toList hCfg1 h (List.mem_of_find?_eq_some hF),
            fun p hp => List.contains_iff_mem.mp (hPriv p hp),
            fun u hu => hOk.termUses u (by rw [hTm]; exact hu), hOkH⟩
      | _ => rw [hTm] at hT; cases hT
  have hZero : ∀ (P : Program) (F : Func) bid st (env : σ), runIRBlocks P sys F 0 bid st env = .stuck := by
    intro P F bid st env; unfold runIRBlocks; rfl
  have hRest : ∀ (b : Block) (s1 s2 : IRState), VRegsAgreeOutside (unset private_ b) s1 s2 →
      ∀ u, u ∉ private_ → s1.vregs u = s2.vregs u := fun b s1 s2 h u hu =>
    h.2.2.2 u (fun hm => hu (List.mem_filter.mp hm).1)
  -- An unchanged terminator gives the same result.
  have hKeep : ∀ (b b' : Block), PairOk f private_ b b' → b'.term = b.term → ∀ s1 s2 : IRState,
      VRegsAgreeOutside (unset private_ b) s1 s2 → evalIRTerm b.term s1 = evalIRTerm b'.term s2 ∧
        ∀ tgt args, evalIRTerm b.term s1 = .jump tgt args → args.toList.map s1.vregs = args.toList.map s2.vregs := by
    intro b b' hOk hEq s1 s2 hAg
    refine ⟨?_, fun tgt args hJ => List.map_congr_left (fun u hu =>
      hAg.2.2.2 u (hOk.termUses u ((args_of_evalIRTerm _ _ _ _ hJ).2 u hu)))⟩
    rw [hEq]
    exact (evalIRTerm_congr b.term s1 s2 (fun u hu => (hAg.2.2.2 u (hOk.termUses u hu)).symm)).symm
  have hFwd : ∀ (P : Program) (k : Nat), Follows P sys private_ f f' k k := by
    intro P k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro bid b s1 s2 env o ho hb hAg hRun
      cases k with
      | zero => rw [hZero] at hRun; exact absurd hRun.symm ho
      | succ k =>
        rcases hPair bid with ⟨hn, _⟩ | ⟨c, b', hc, hb', hOk⟩
        · rw [hb] at hn; cases hn
        rw [hb] at hc; cases hc
        have hAl := runIRStmts_agreeOutside P sys _ k b.stmts.toList s1 s2 env hAg hOk.stmtUses
        rw [runIRBlocks_succ P sys f k bid b s1 env hb] at hRun
        rw [runIRBlocks_succ P sys f' k bid b' s2 env hb', ← hOk.stmts]
        cases h1 : runIRBlocks.runIRStmts P sys k b.stmts.toList s1 env
        all_goals
          cases h2 : runIRBlocks.runIRStmts P sys k b.stmts.toList s2 env
        all_goals simp only [h1, h2, StmtsAlike] at hAl hRun ⊢
        case refused.refused => subst hAl; exact hRun
        case stuck.stuck => exact hRun
        case ok.ok t1 e1 t2 e2 =>
          obtain ⟨rfl, hAgT⟩ := hAl
          rcases hInl b b' hOk (List.mem_of_find?_eq_some hb) with
            hEq | ⟨tgt, args, h, hTm, hF, hE, hTm', hAr, hND, hPriv, hArgs, hUses⟩
          · exact finishTerm_follows P sys private_ f f' k k hSame (ih k (Nat.lt_succ_self k)) _ _ t1 t2 e1 o ho
              hAgT.1 hAgT.2.1 hAgT.2.2.1 (hRest b t1 t2 hAgT) (Or.inl (hKeep b b' hOk hEq t1 t2 hAgT)) hRun
          · rw [hTm] at hRun
            simp only [evalIRTerm, finishTerm, hF, hAr, beq_self_eq_true, ↓reduceIte] at hRun
            cases k with
            | zero => rw [hZero] at hRun; exact absurd hRun.symm ho
            | succ j =>
              rw [runIRBlocks_empty P sys f j tgt h _ e1 hF hE] at hRun
              obtain ⟨hEv, hVal, hM, hS, hR, hO⟩ :=
                inlined_result private_ b h args t1 t2 hAgT hAr hND hPriv hArgs hUses
              rw [hTm', hEv]
              refine finishTerm_follows P sys private_ f f' j (j + 1) hSame
                (follows_mono (Nat.le_succ j) (ih j (by omega))) _ _ _ t2 e1 o ho hM hS hR hO ?_ hRun
              cases hEvH : evalIRTerm h.term (LowerProofs.bindBlockParams h.params args t1) with
              | jump tg a => exact Or.inr ⟨tg, a, _, rfl, rfl, hVal tg a hEvH⟩
              | _ => exact Or.inl ⟨rfl, fun _ _ hJ => by cases hJ⟩
  have hBwd : ∀ (P : Program) (k : Nat), Follows P sys private_ f' f k (2 * k) := by
    intro P k
    induction k with
    | zero =>
      intro bid b s1 s2 env o ho _ _ hRun
      rw [hZero] at hRun; exact absurd hRun.symm ho
    | succ k ih =>
      intro bid b0 s2 s1 env o ho hb0 hAg' hRun
      rcases hPair bid with ⟨_, hn⟩ | ⟨b, b', hb, hb', hOk⟩
      · rw [hb0] at hn; cases hn
      rw [hb0] at hb'; cases hb'
      rw [← hUnset b b0 hOk.params] at hAg'
      have hAg := agreeOutside_symm hAg'
      have hAl := runIRStmts_agreeOutside P sys _ k b.stmts.toList s1 s2 env hAg hOk.stmtUses
      rw [runIRBlocks_succ P sys f' k bid b0 s2 env hb0, ← hOk.stmts] at hRun
      have h2k : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [h2k, runIRBlocks_succ P sys f (2 * k + 1) bid b s1 env hb]
      have hMono := (runIRBlocks_fuel_mono P sys k (2 * k + 1) (by omega)).2 b.stmts.toList s1 env
      cases h1 : runIRBlocks.runIRStmts P sys k b.stmts.toList s1 env
      all_goals
        cases h2 : runIRBlocks.runIRStmts P sys k b.stmts.toList s2 env
      all_goals simp only [h1, h2, StmtsAlike] at hAl hRun
      case refused.refused r _ => subst hAl; rw [hMono (.refused r) (by simp) h1]; exact hRun
      case stuck.stuck => exact absurd hRun.symm ho
      case ok.ok t1 e1 t2 e2 =>
        obtain ⟨rfl, hAgT⟩ := hAl
        rw [hMono (.ok t1 e1) (by simp) h1]
        dsimp only
        rcases hInl b b0 hOk (List.mem_of_find?_eq_some hb) with
          hEq | ⟨tgt, args, h, hTm, hF, hE, hTm', hAr, hND, hPriv, hArgs, hUses⟩
        · obtain ⟨hEv, hVal⟩ := hKeep b b0 hOk hEq t1 t2 hAgT
          exact finishTerm_follows P sys private_ f' f k (2 * k + 1) hSame' (follows_mono (Nat.le_succ _) ih)
            _ _ t2 t1 e1 o ho hAgT.1.symm hAgT.2.1.symm ⟨hAgT.2.2.1.1.symm, hAgT.2.2.1.2.symm⟩
            (fun u hu => (hRest b t1 t2 hAgT u hu).symm)
            (Or.inl ⟨hEv.symm, fun tg a hJ => (hVal tg a (hEv.trans hJ)).symm⟩) hRun
        · obtain ⟨hEv, hVal, hM, hS, hR, hO⟩ :=
            inlined_result private_ b h args t1 t2 hAgT hAr hND hPriv hArgs hUses
          rw [hTm', hEv] at hRun
          rw [hTm]
          simp only [evalIRTerm, finishTerm, hF, hAr, beq_self_eq_true, ↓reduceIte]
          rw [runIRBlocks_empty P sys f (2 * k) tgt h _ e1 hF hE]
          refine finishTerm_follows P sys private_ f' f k (2 * k) hSame' ih _ _ t2 _ e1 o ho hM.symm hS.symm
            ⟨hR.1.symm, hR.2.symm⟩ (fun u hu => (hO u hu).symm) ?_ hRun
          cases hEvH : evalIRTerm h.term (LowerProofs.bindBlockParams h.params args t1) with
          | jump tg a => exact Or.inr ⟨tg, _, a, rfl, rfl, (hVal tg a hEvH).symm⟩
          | _ => exact Or.inl ⟨rfl, fun _ _ hJ => by cases hJ⟩
  intro P
  have hInit : ∀ args mem sp ro rb, initFuncIRState f args mem sp ro rb = initFuncIRState f' args mem sp ro rb := by
    intro args mem sp ro rb; unfold initFuncIRState; rw [hPar]
  have hRefl : ∀ dead st, VRegsAgreeOutside dead st st := fun _ _ => ⟨rfl, rfl, ⟨rfl, rfl⟩, fun _ _ => rfl⟩
  rcases hPair 0 with ⟨hn, _⟩ | ⟨b, b', hb, hb', _⟩
  · rw [checkBlocksCFG_eq] at hCfg1
    unfold checkBlocksCFGWith at hCfg1
    simp only [Bool.and_eq_true] at hCfg1
    have h0 := hCfg1.1.2
    rw [hn] at h0; cases h0
  · refine ⟨fun fuel args mem sp ro rb env o ho h => ⟨fuel, ?_⟩, fun fuel args mem sp ro rb env o ho h => ⟨2 * fuel, ?_⟩⟩
    · rw [← hInit]
      exact hFwd P fuel 0 b _ _ env o ho hb (hRefl _ _) h
    · rw [hInit]
      exact hBwd P fuel 0 b' _ _ env o ho hb' (hRefl _ _) h

/-! ### The first step: parameters that no block reads -/

theorem FuncSameProgEquiv.symm {σ : Type} {sys : IRSyscallSem σ} {f1 f2 : Func}
    (h : FuncSameProgEquiv sys f1 f2) : FuncSameProgEquiv sys f2 f1 := fun P => ⟨(h P).2, (h P).1⟩

/-- Translation validator for `OptPassKind.addParams`: `dcePass` takes `after` back to `before`. -/
def checkAddParamsStep (f f' : Func) (live : List VReg) : Bool := checkDceStep f' f live

theorem checkAddParamsStep_sound {σ : Type} (sys : IRSyscallSem σ) (f f' : Func) (live : List VReg)
    (h : checkAddParamsStep f f' live = true) : FuncSameProgEquiv sys f f' :=
  (checkDceStep_sound sys f' f live h).symm

/-- Certificate producer: every register of `f`, so that only what the step added is dead. -/
def computeAddParamsCert (f : Func) : List VReg :=
  (f.params.toList ++ f.blocks.toList.flatMap fun b =>
    b.params.toList ++ b.stmts.toList.flatMap (fun s => s.defRegs ++ s.usedRegs.toList) ++
      b.term.usedRegs.toList).eraseDups

end LeanSVM.Compiler.OptimizeProofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.OptimizeProofs.checkInlineTest"
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.OptimizeProofs.checkAddParams"
