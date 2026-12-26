/-
  LeanSVM.Compiler.ProgramRefusal (#173):
  the refused case of the machine simulation. `validateMachineProgram_sound` follows a
  halting IR run. Here the IR run ends at a syscall that refuses: the emitted code then
  traps, so it has no halting run.
-/
import LeanSVM.Compiler.ProgramEndToEnd
import LeanSVM.Compiler.RefusalSemantics

namespace LeanSVM.Compiler.ProgramEndToEnd
open LeanSVM
open LeanSVM.SBPF
open LeanSVM.Compiler
open LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.LowerProofs
open LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.ProgramRefinement
open LeanSVM.Compiler.ProgramBlockRefinement
open LeanSVM.Compiler.ProgramEdgeRefinement
open LeanSVM.Compiler.ProgramCallRefinement
open LeanSVM.Compiler.ProgramMachine
open LeanSVM.Compiler.CertifiedEmission
open LeanSVM.Compiler.LowerObservation


/-- The machine reaches a trap. -/
def Traps (W : Array Insn) (ro : ByteArray) (s : MachineState) : Prop :=
  ∃ z, RunsTo W ro s z ∧ z.status = .trapped

theorem Traps.prepend {W : Array Insn} {ro : ByteArray} {s t : MachineState}
    (h : RunsTo W ro s t) (ht : Traps W ro t) : Traps W ro s :=
  let ⟨z, hz, hs⟩ := ht
  ⟨z, h.trans hz, hs⟩

/-- A refused syscall traps the machine. -/
theorem syscall_trap (p : Program) (fc : FuncCert) (S : Saved)
    (D D' : UInt64 → Prop) (d : Option VReg) (sym : String) (args : Array VReg) (live : List VReg)
    (cnt : Nat) (W : Array Insn) (ro : ByteArray) (ir : IRState) (s : MachineState)
    (hcheck : checkStatement p fc (.syscall d sym args) live = true)
    (hp : Placed W s.pc (stmtCode fc (.syscall d sym args) cnt))
    (hr : BlockStateRel fc (liveBeforeStmt (.syscall d sym args) live) ir.stackPtr D ir s)
    (he : solanaSyscallSem.call sym (evalCallArgs ir args) ir.mem s.host = none)
    {cell : UInt64 → Prop} (hs : SyscallAdmissible cell (ActiveAndSaved fc ir.stackPtr S) D D' ir s.host sym args) :
    Traps W ro s := by
  have hsim : SyscallSim fc live d sym args := (checked_call p fc _ live rfl hcheck).2
  have hat : checkCallRefinementAt p fc live (.syscall d sym args) = true :=
    (Bool.and_eq_true_iff.mp hcheck).2
  simp only [checkCallRefinementAt, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hat
  have hphase := argMoves_phase fc.alloc (fcBase fc) (fcTotal fc) D
    _ args W s ir hr.2.2.2.2.2.2 hr.toRef (by omega)
    (fun a hm => ⟨ProgramCallRefinement.used_mem_liveBefore _ live a hm, hat.1.1.2 a hm⟩)
  let a := runInsns W s (argMoves fc.alloc args)
  have hcall : solanaSyscallSem.call sym (a.regs .r1, a.regs .r2, a.regs .r3,
      a.regs .r4, a.regs .r5) a.mem a.host = none := by
    rw [solanaSyscallSem_depends_only_on_arity sym args.size hsim.1 _ _
      (argsAgree_of_moves ir args a hphase.1)]
    rw [hphase.2.1, hphase.2.2.2.2.1]
    exact hs.2.2.2 s.mem hr.2.2.2.2.1 he
  have hcode : stmtCode fc (.syscall d sym args) cnt =
      argMoves fc.alloc args ++ [.callSyscall sym] ++ retStore fc.alloc d :=
    emitStmt_syscall_toList _ _ _ _ _ _
  rw [hcode, Placed_append, Placed_append] at hp
  have hrun1 := runsTo_runInsns W ro _ s hp.1.1 hr.2.2.2.2.2.2 (argMoves_safe _ _)
  have hpc1 := hphase.2.2.2.2.2.2.2
  have hrun2 : RunsTo W ro a (stepAt W a (.callSyscall sym)) :=
    ⟨1, machineRun_stepTo W ro 0 a a _ rfl hphase.2.2.2.2.2.2.1 (hpc1 ▸ hp.1.2.1)⟩
  refine ⟨_, hrun1.trans hrun2, ?_⟩
  simp only [stepAt, callSyscall, hcall]

/-- The block induction for a refused run, over functions and callers. -/
def BlocksTrap (p : Program) (ec : FuncCert) (hs : List FuncCert) (x : Input) (k : Nat) : Prop :=
  let W := certifiedInsns p ec hs
  ∀ (f : Func) (fc : FuncCert) (o depth : Nat) (S : Saved) (retD D : UInt64 → Prop)
    (bid : BlockId) (b : Block) (ir : IRState) (s : MachineState),
    Ready p W f fc o → findBlock? f.blocks.toList bid = some b →
    s.pc = bodyPc W fc o b → s.frames.length = depth →
    (∀ a, ActiveAndSaved fc ir.stackPtr S a → D a) →
    (∀ a, D a → x.privateRegion a) →
    BlockStateRel fc (need fc b) ir.stackPtr D ir s →
    BlocksAdmissible p hs x k f fc depth S retD D bid ir s.host →
    ∀ call, runIRBlocks p solanaSyscallSem f k bid ir s.host = .refused call →
    Traps W p.rodata s

/-- A callee that refuses traps the machine inside the call. -/
theorem local_trap (p : Program) (ec : FuncCert) (hs : List FuncCert) (fc : FuncCert)
    (x : Input) (fuel depth : Nat) (S : Saved) (D D' : UInt64 → Prop)
    (name : String) (args : Array VReg) (live : List VReg) (stmt : Stmt) (tail : List Insn)
    (cnt : Nat) (ir : IRState) (s : MachineState) (hf : Func)
    (hv : validateMachineProgram p ec hs = true) (ih : BlocksTrap p ec hs x fuel)
    (hlen7 : args.size ≤ 7)
    (hargs : ∀ a ∈ args.toList, vregLocValid (fcBase fc) (fcTotal fc) fc.alloc a = true)
    (hused : ∀ a ∈ args.toList, a ∈ liveBeforeStmt stmt live)
    (hcode : stmtCode fc stmt cnt = argMoves fc.alloc args ++ [.callLocal name] ++ tail)
    (hp : Placed (certifiedInsns p ec hs) s.pc (stmtCode fc stmt cnt))
    (hr : BlockStateRel fc (liveBeforeStmt stmt live) ir.stackPtr D ir s)
    (hAct : ∀ a, ActiveAndSaved fc ir.stackPtr S a → D a)
    (hPriv : ∀ a, D a → x.privateRegion a)
    (hd : s.frames.length = depth)
    (hh : findHelper? p.helpers.toList name = some hf) (harity : args.size = hf.params.size)
    (hsafe : ∀ hc ∈ hs, hc.func.name = hf.name →
      BlocksAdmissible p hs x fuel hf hc (depth + 1) ((ir.stackPtr, fcBase fc, fcTotal fc) :: S)
        D' (fun a => D a ∨ inFrameSpill (ir.stackPtr + 4096) (fcBase hc) (fcTotal hc) a) 0
        (initFuncIRState hf (args.toList.map ir.vregs) ir.mem (ir.stackPtr + 4096)
          ir.rodataBase ir.rodataBytes) s.host)
    (he : runIRBlocks p solanaSyscallSem hf fuel 0
      (initFuncIRState hf (args.toList.map ir.vregs) ir.mem (ir.stackPtr + 4096)
        ir.rodataBase ir.rodataBytes) s.host = .refused call) :
    Traps (certifiedInsns p ec hs) p.rodata s := by
  let W := certifiedInsns p ec hs
  let ci := initFuncIRState hf (args.toList.map ir.vregs) ir.mem (ir.stackPtr + 4096)
    ir.rodataBase ir.rodataBytes
  let saved := (ir.stackPtr, fcBase fc, fcTotal fc) :: S
  obtain ⟨hc, hcmem, o, hcname, hlabel, ready⟩ := ready_helper p ec hs name hf hv hh
  have hcSafe := hsafe hc hcmem hcname
  have hpos : fuel ≠ 0 := by
    intro h0
    subst h0
    simp [runIRBlocks] at he
  have hca : FrameAdmissible x hc (depth + 1) saved ci.stackPtr := by
    cases fuel with
    | zero => exact False.elim (hpos rfl)
    | succ fuel => exact hcSafe.1
  have hdepth : s.frames.length + 1 < ProgramMachine.maxCallDepth := hd ▸ hca.2.1
  have hphase := argMoves_phase fc.alloc (fcBase fc) (fcTotal fc) D
    _ args W s ir hr.2.2.2.2.2.2 hr.toRef hlen7
    (fun a hm => ⟨hused a hm, hargs a hm⟩)
  have hentry := localCall_entry fc [] none name args hlen7 hargs
    W s D ir o hr.2.2.2.2.2.2 hdepth hlabel (hr.toRef.mono (fun v hv => by
      have hv' : v ∈ args.toList := by
        simp only [liveBeforeStmt, Stmt.defRegs, Stmt.usedRegs, List.mem_append, List.mem_filter,
          List.not_mem_nil, false_and] at hv
        exact (hv.resolve_left id).1
      exact hused v hv'))
  let c := stepAt W (runInsns W s (argMoves fc.alloc args)) (.callLocal name)
  obtain ⟨hcpc, hcst, hcsp, hcm, hch, hcro, hcf, hcargs⟩ := hentry
  change c.pc = o at hcpc
  change c.status = .running at hcst
  change c.regs .r10 = ir.stackPtr + 4096 at hcsp
  change c.mem = s.mem at hcm
  change c.host = s.host at hch
  change c.rodataBase = s.rodataBase at hcro
  change c.frames = pushedFrame (runInsns W s (argMoves fc.alloc args))
    (s.pc + (argMoves fc.alloc args).length + 1) :: s.frames at hcf
  have harglen := hlen7
  have hpro : checkHelperPrologue hc = true := by
    simpa only [helper_not_entry p ec hs hv name hf hh, Bool.false_eq_true, ↓reduceIte] using ready.prologue
  have hnd := (checkParameters_sound hc (checkHelperPrologue_parameters hc hpro)).2.1
  have hcarg : ∀ i (hi : i < hc.func.params.toList.length),
      ci.vregs hc.func.params.toList[i] = c.regs (argRegList[i]'(by
        have hl := (checkParameters_sound hc (checkHelperPrologue_parameters hc hpro)).1
        simp only [argRegList, List.length_cons, List.length_nil] at *
        omega)) := by
    intro i hi
    have hlen : hf.params.toList.length = (args.toList.map ir.vregs).length := by
      simp only [List.length_map, Array.length_toList, harity]
    have hi' : i < hf.params.toList.length := by simpa only [ready.params] using hi
    have hval := initFunc_params hf _ ir.mem (ir.stackPtr + 4096) ir.rodataBase ir.rodataBytes
      hlen (ready.params ▸ hnd) i hi'
    have hiargs : i < args.size := by simpa only [Array.length_toList, ← harity] using hi'
    have habi := hcargs i hiargs (argRegList[i]'(by
      simp only [argRegList, List.length_cons, List.length_nil]
      omega)) (List.getElem?_eq_getElem (by
        simp only [argRegList, List.length_cons, List.length_nil]
        omega))
    simp only [List.getElem_map, Array.getElem_toList] at hval
    simpa only [ready.params, ci, c, Array.getElem_toList] using hval.trans habi.symm
  have hcimem : ci.mem = ir.mem := by simp only [ci, initFuncIRState, bindParallelVals_mem]
  have hcisp : ci.stackPtr = ir.stackPtr + 4096 := by
    simp only [ci, initFuncIRState, bindParallelVals_stackPtr]
  have hciro : ci.rodataBase = ir.rodataBase := by
    simp only [ci, initFuncIRState, bindParallelVals_rodata]
  obtain ⟨body, hbodyrun, hbodypc, hbodyrel, hbodyframes, hbodyhost, _⟩ :=
    helper_prologue_whole p W p.rodata hf hc o (depth + 1) x saved D ci c ready hpro hcpc hcst
      (by simpa only [hcimem, hcm] using hr.2.2.2.2.1)
      (hcisp.trans hcsp.symm) (hciro.trans (hr.2.2.2.2.2.1.symm.trans hcro.symm)) hca hcarg
  obtain ⟨b0, hb0⟩ : ∃ b, findBlock? hf.blocks.toList 0 = some b := by
    cases fuel with
    | zero => exact False.elim (hpos rfl)
    | succ fuel =>
      cases hb : findBlock? hf.blocks.toList 0 with
      | none => simp [runIRBlocks, hb] at he
      | some b => exact ⟨b, rfl⟩
  have hb0id : b0.id = 0 := eq_of_beq (List.find?_some (p := fun b : Block => b.id == 0) hb0)
  have hbodydepth : body.frames.length = depth + 1 := by
    rw [hbodyframes, hcf, List.length_cons, hd]
  have hActCal : ∀ a, ActiveAndSaved hc ci.stackPtr saved a →
      (fun addr => D addr ∨ inFrameSpill ci.stackPtr (fcBase hc) (fcTotal hc) addr) a := by
    intro a hIn
    rcases hIn with hCur | ⟨fr, hFr, hSp⟩
    · exact Or.inr hCur
    · rcases List.mem_cons.mp hFr with rfl | hTail
      · exact Or.inl (hAct a (Or.inl hSp))
      · exact Or.inl (hAct a (Or.inr ⟨fr, hTail, hSp⟩))
  have hPrivCal : ∀ a, (fun addr => D addr ∨ inFrameSpill ci.stackPtr (fcBase hc) (fcTotal hc) addr) a →
      x.privateRegion a := by
    intro a hIn
    rcases hIn with hD | hF
    · exact hPriv a hD
    · exact hca.2.2.2.2.1 a hF
  have htrap := ih hf hc o (depth + 1) saved D'
    (fun a => D a ∨ inFrameSpill ci.stackPtr (fcBase hc) (fcTotal hc) a)
    0 b0 ci body ready hb0
    (by simpa only [bodyPc, hb0id, beq_self_eq_true, ↓reduceIte] using hbodypc) hbodydepth
    hActCal hPrivCal
    (by simpa only [need, hb0id, beq_self_eq_true, ↓reduceIte] using hbodyrel)
    (by simpa only [hbodyhost, hch, hcisp] using hcSafe) _ (by simpa only [hbodyhost, hch] using he)
  rw [hcode, Placed_append, Placed_append] at hp
  have hrun1 := runsTo_runInsns W p.rodata _ s hp.1.1 hr.2.2.2.2.2.2 (argMoves_safe _ _)
  have hpc1 := hphase.2.2.2.2.2.2.2
  have hrun2 : RunsTo W p.rodata (runInsns W s (argMoves fc.alloc args)) c :=
    ⟨1, machineRun_stepTo W p.rodata 0 _ _ _ rfl hphase.2.2.2.2.2.2.1 (hpc1 ▸ hp.1.2.1)⟩
  exact Traps.prepend (hrun1.trans (hrun2.trans hbodyrun)) htrap

/-- A statement that is not a call runs through `evalIRStmt`. -/
theorem runIRStmts_plain {σ : Type} (p : Program) (sys : IRSyscallSem σ) (fuel : Nat) (s : Stmt)
    (rest : List Stmt) (ir : IRState) (env : σ) (hc : callLike s = false) :
    runIRBlocks.runIRStmts p sys fuel (s :: rest) ir env =
      match evalIRStmt s ir with
      | none => .stuck
      | some ir1 => runIRBlocks.runIRStmts p sys fuel rest ir1 env := by
  cases h : evalIRStmt s ir
  all_goals cases s
  all_goals first
    | (simp [callLike] at hc; done)
    | simp [runIRBlocks.runIRStmts, h]

/-- A statement list that refuses traps the machine: the statements before the refusing
    one are the successful simulation, one at a time. -/
theorem mixed_trap (p : Program) (ec : FuncCert) (hs : List FuncCert) (fc : FuncCert) (x : Input)
    (fuel depth : Nat) (S : Saved) (sp : UInt64)
    (cont : (UInt64 → Prop) → IRState → Host → Prop)
    (hv : validateMachineProgram p ec hs = true) (ihSim : BlocksSim p ec hs x fuel)
    (ih : BlocksTrap p ec hs x fuel)
    (ss : List Stmt) (out before : List VReg) (checked : CheckedStatements p fc ss out before)
    (cnt : Nat) (D : UInt64 → Prop) (ir : IRState) (s : MachineState)
    (hp : Placed (certifiedInsns p ec hs) s.pc (stmtsCode fc ss cnt))
    (hr : BlockStateRel fc before sp D ir s) (hd : s.frames.length = depth)
    (hAct : ∀ a, ActiveAndSaved fc sp S a → D a)
    (hPriv : ∀ a, D a → x.privateRegion a)
    (ha : FrameAdmissible x fc depth S sp)
    (had : StatementsAdmissible p hs x fuel fc depth S
      (fun hf hc retCal Dcal st env => BlocksAdmissible p hs x fuel hf hc (depth + 1)
        ((sp, fcBase fc, fcTotal fc) :: S) retCal Dcal 0 st env) cont D ss ir s.host)
    {call : RefusedCall SvmMeta}
    (he : runIRBlocks.runIRStmts p solanaSyscallSem fuel ss ir s.host = .refused call) :
    Traps (certifiedInsns p ec hs) p.rodata s := by
  induction checked generalizing cnt D ir s with
  | nil live =>
    rw [runIRStmts_nil] at he
    cases he
  | cons stmt rest out mid tail head tailIH =>
    simp only [stmtsCode] at hp
    rw [Placed_append] at hp
    -- A first statement that succeeds is simulated, then the rest refuses.
    have step (ir1 : IRState) (env1 : Host)
        (hOne : evalIRProgBlocks.evalIRProgStmts p solanaSyscallSem fuel [stmt] ir s.host =
          some (ir1, env1))
        (heRest : runIRBlocks.runIRStmts p solanaSyscallSem fuel rest ir1 env1 = .refused call)
        (had1 : StatementsAdmissible p hs x fuel fc depth S
          (fun hf hc retCal Dcal st env => BlocksAdmissible p hs x fuel hf hc (depth + 1)
            ((sp, fcBase fc, fcTotal fc) :: S) retCal Dcal 0 st env)
          (fun D' ir' env' => StatementsAdmissible p hs x fuel fc depth S
            (fun hf hc retCal Dcal st env => BlocksAdmissible p hs x fuel hf hc (depth + 1)
              ((sp, fcBase fc, fcTotal fc) :: S) retCal Dcal 0 st env) cont D' rest ir' env')
          D [stmt] ir s.host) :
        Traps (certifiedInsns p ec hs) p.rodata s := by
      obtain ⟨z, D1, hRun, hpc, hrel, hframes, hhost, _, _, hAct1, hPriv1, _, hCont⟩ :=
        mixed_sim p ec hs fc x fuel depth S sp _ hv ihSim [stmt] mid _
          (.cons stmt [] mid mid (.nil mid) head) cnt D ir ir1 env1 s
          (by simpa only [stmtsCode, List.append_nil] using hp.1) hr hd hAct hPriv ha had1 hOne
      refine Traps.prepend hRun (tailIH (emitStmt fc.func fc.alloc stmt cnt #[]).2 D1 ir1 z
        ?_ hrel (hframes ▸ hd) hAct1 hPriv1 (by simpa only [hhost] using hCont)
        (by simpa only [hhost] using heRest))
      have : z.pc = s.pc + (stmtCode fc stmt cnt).length := by
        simpa only [stmtsCode, List.append_nil] using hpc
      simpa only [this] using hp.2
    by_cases hc : callLike stmt = false
    · have hplain : LowerIRBridge.isPlainStmt stmt = true := by
        cases stmt
        all_goals first | rfl | simp [callLike] at hc
      rw [runIRStmts_plain p _ fuel stmt rest ir s.host hc] at he
      cases hstmt : evalIRStmt stmt ir with
      | none => simp only [hstmt] at he
                cases he
      | some ir1 =>
        simp only [hstmt] at he
        obtain ⟨hsafe, htail⟩ :=
          (statements_plain p hs x fuel fc depth S _ cont D stmt rest ir s.host hc).mp had
        refine step ir1 s.host ?_ he ?_
        · rw [LowerIRBridge.stmts_plain_eq p fuel stmt [] ir s.host hplain, hstmt]
          exact evalIRProgStmts_nil ..
        · exact (statements_plain p hs x fuel fc depth S _ _ D stmt [] ir s.host hc).mpr
            ⟨hsafe, fun ir' h' => htail ir' h'⟩
    · cases stmt
      all_goals first | exact False.elim (hc rfl) | skip
      case syscall d sym args =>
        obtain ⟨D', hSyscAdm, hTail⟩ := had
        cases hcall : solanaSyscallSem.call sym (evalCallArgs ir args) ir.mem s.host with
        | none =>
          exact syscall_trap p fc S D D' d sym args mid cnt _ p.rodata ir s head hp.1 (cell := cellOf p)
            (hr.1.symm ▸ hr) hcall (hr.1.symm ▸ hSyscAdm)
        | some result =>
          obtain ⟨rv, mem, env⟩ := result
          simp only [runIRBlocks.runIRStmts, hcall] at he
          refine step (retState ir d rv mem) env ?_ he ⟨D', hSyscAdm, hTail⟩
          rw [evalIRProgStmts_cons_eq]
          simp only [hcall, evalIRProgStmts_nil]
          cases d
          all_goals rfl
      case callTagWord t w name args =>
        have hsim : LocalTagWordCallSim p fc mid t w name args := (checked_call p fc _ mid rfl head).2
        have hat : checkCallRefinementAt p fc mid (.callTagWord t w name args) = true :=
          (Bool.and_eq_true_iff.mp head).2
        simp only [checkCallRefinementAt, checkTagWordCallAt, Bool.and_eq_true,
          List.all_eq_true] at hat
        obtain ⟨hf, hh, harity⟩ := hsim.1
        obtain ⟨D', hAct', hPriv', hSub', hCallAdm⟩ := had
        have hsafe := hCallAdm hf hh harity
        simp only [runIRBlocks.runIRStmts, hh, harity, beq_self_eq_true, ↓reduceIte] at he
        cases hcall : runIRBlocks p solanaSyscallSem hf fuel 0
            (initFuncIRState hf (args.toList.map ir.vregs) ir.mem (ir.stackPtr + 4096)
              ir.rodataBase ir.rodataBytes) s.host with
        | stuck => simp only [hcall] at he
                   cases he
        | refused call' =>
          exact local_trap p ec hs fc x fuel depth S D D' name args mid _ _ cnt ir s hf hv ih
            hsim.2.1 hat.1.1.1.2
            (fun a hm => ProgramCallRefinement.used_mem_liveBefore (.callTagWord t w name args) mid a hm)
            (emitStmt_callTagWord_toList _ _ _ _ _ _ _) hp.1 (hr.1.symm ▸ hr) (hr.1.symm ▸ hAct)
            hPriv hd hh harity (by simpa only [hr.1] using hsafe.1) hcall
        | halted rv mem env => simp only [hcall] at he
                               cases he
        | haltedTagWord rv word mem env =>
          simp only [hcall] at he
          have hhalt := (runIRBlocks_haltedTagWord_iff p solanaSyscallSem hf fuel 0 _ s.host rv word mem
            env).mpr hcall
          refine step (tagWordState ir t w rv word mem) env ?_ he ⟨D', hAct', hPriv', hSub', hCallAdm⟩
          rw [evalIRProgStmts_cons_eq]
          simp only [hh, harity, beq_self_eq_true, ↓reduceIte, hhalt, evalIRProgStmts_nil]
          rfl
      case call d name args =>
        have hsim : LocalCallSim p fc mid d name args := (checked_call p fc _ mid rfl head).2
        obtain ⟨hf, hh, harity⟩ := hsim.1
        obtain ⟨D', hAct', hPriv', hSub', hCallAdm⟩ := had
        have hsafe := hCallAdm hf hh harity
        simp only [runIRBlocks.runIRStmts, hh, harity, beq_self_eq_true, ↓reduceIte] at he
        cases hcall : runIRBlocks p solanaSyscallSem hf fuel 0
            (initFuncIRState hf (args.toList.map ir.vregs) ir.mem (ir.stackPtr + 4096)
              ir.rodataBase ir.rodataBytes) s.host with
        | stuck => simp only [hcall] at he
                   cases he
        | refused call' =>
          have hat : checkCallRefinementAt p fc mid (.call d name args) = true :=
            (Bool.and_eq_true_iff.mp head).2
          simp only [checkCallRefinementAt, Bool.and_eq_true, List.all_eq_true] at hat
          exact local_trap p ec hs fc x fuel depth S D D' name args mid _ _ cnt ir s hf hv ih
            hsim.2.1 hat.1.1.2
            (fun a hm => ProgramCallRefinement.used_mem_liveBefore (.call d name args) mid a hm)
            (emitStmt_call_toList _ _ _ _ _ _) hp.1 (hr.1.symm ▸ hr) (hr.1.symm ▸ hAct) hPriv hd
            hh harity (by simpa only [hr.1] using hsafe.1) hcall
        | haltedTagWord a b mem env => simp only [hcall] at he
                                       cases he
        | halted rv mem env =>
          simp only [hcall] at he
          have hhalt := (runIRBlocks_halted_iff p solanaSyscallSem hf fuel 0 _ s.host rv mem env).mpr hcall
          refine step (retState ir d rv mem) env ?_ he ⟨D', hAct', hPriv', hSub', hCallAdm⟩
          rw [evalIRProgStmts_cons_eq]
          simp only [hh, harity, beq_self_eq_true, ↓reduceIte, hhalt, evalIRProgStmts_nil]
          cases d
          all_goals rfl

/-- Fuel induction for a refused run. -/
theorem blocks_trap (p : Program) (ec : FuncCert) (hs : List FuncCert) (x : Input)
    (hv : validateMachineProgram p ec hs = true) (k : Nat) : BlocksTrap p ec hs x k := by
  induction k with
  | zero =>
    intro f fc o depth S retD D bid b ir s ready hb hp hd hAct hPriv hr ha call he
    simp [runIRBlocks] at he
  | succ k ih =>
    intro f fc o depth S retD D bid b ir s ready hb hp hd hAct hPriv hr ha call he
    have hbcert : findBlock? fc.func.blocks.toList bid = some b := (ready.source bid).symm.trans hb
    have hbmem := List.mem_of_find?_eq_some hbcert
    obtain ⟨c, L, hplaced, hlen, hchecked, hsub, hterm, hedge, hnozero⟩ := ready.blocks b hbmem
    have hbody := ha.2.2.2 b hb
    rw [runIRBlocks.eq_2, hb] at he
    dsimp only at he
    cases hstmts : runIRBlocks.runIRStmts p solanaSyscallSem k b.stmts.toList ir s.host with
    | stuck => simp only [hstmts] at he
               cases he
    | refused call' =>
      exact mixed_trap p ec hs fc x k depth S ir.stackPtr _ hv (blocks_sim p ec hs x hv k) ih
        b.stmts.toList (blockLiveOut fc b) L hchecked c D ir s
        (by simpa only [hp, blockCode] using hplaced)
        (blockRel_mono fc _ L _ _ ir s hr hsub) hd hAct hPriv ha.1 hbody hstmts
    | ok ir' env' =>
      simp only [hstmts] at he
      have hok : evalIRProgBlocks.evalIRProgStmts p solanaSyscallSem k b.stmts.toList ir s.host =
          some (ir', env') := by
        rw [← runIRStmts_outcome, hstmts]
        rfl
      obtain ⟨body, D', hrun, hpc, hrel, hframes, hhost, _, _, hAct', hPriv', _, hCont⟩ :=
        mixed_sim p ec hs fc x k depth S ir.stackPtr _ hv (blocks_sim p ec hs x hv k)
          b.stmts.toList (blockLiveOut fc b) L hchecked c D ir ir' env' s
          (by simpa only [hp, blockCode] using hplaced)
          (blockRel_mono fc _ L _ _ ir s hr hsub) hd hAct hPriv ha.1 hbody hok
      have htermpc : body.pc = o + termPc fc b := hpc.trans (by simpa only [hp, blockCode] using hlen)
      have hrelterm : BlockStateRel fc (liveAtTerm fc b) ir'.stackPtr D' ir' body :=
        hrel.1.symm ▸ blockRel_mono fc _ _ _ _ ir' body hrel hterm
      cases ht : evalIRTerm b.term ir' with
      | trap => simp only [ht] at he
                cases he
      | ret rv => simp only [ht] at he
                  cases he
      | retTagWord a b => simp only [ht] at he
                          cases he
      | jump tgt args =>
        simp only [ht] at he
        cases htarget : findBlock? f.blocks.toList tgt with
        | none => simp only [htarget] at he
                  cases he
        | some tb =>
          rw [htarget] at he
          by_cases harity : args.size = tb.params.size
          · simp only [harity, beq_self_eq_true, ↓reduceIte] at he
            have hne := hnozero tgt args (term_jump_edge b.term ir' tgt args ht)
            have hFSub : ∀ a, inFrameSpill ir'.stackPtr (fcBase fc) (fcTotal fc) a → D' a :=
              fun a hfa => hAct' a (Or.inl (hrel.1.symm ▸ hfa))
            obtain ⟨tb', next, htb', hrunedge, hpcnext, hrelnext, hfnext, hhnext, _, _⟩ :=
              edge_jump p _ p.rodata f fc o depth x S D' b ir' body ready hedge htermpc hrelterm hFSub
                (hrel.1.symm ▸ ha.1) tgt args ht hne
            have hsame : tb' = tb := Option.some.inj (htb'.symm.trans htarget)
            subst tb'
            have hspB : (bindBlockParams tb.params args ir').stackPtr = ir.stackPtr :=
              (show (bindBlockParams tb.params args ir').stackPtr = ir'.stackPtr by
                simp only [LowerProofs.bindBlockParams, bindParallelVals_stackPtr]).trans hrel.1
            exact Traps.prepend (hrun.trans hrunedge)
              (ih f fc o depth S retD D' tgt tb (bindBlockParams tb.params args ir') next ready
                htarget hpcnext (by rw [hfnext, hframes, hd]) (hspB.symm ▸ hAct') hPriv' hrelnext
                (by simpa only [hhnext, hhost] using hCont.2 tgt args ht tb htarget harity)
                call (by simpa only [hhnext, hhost] using he))
          · simp [harity] at he

/-- A run that reaches a trap has no halting run: the run is deterministic and a trapped
    state does not step. -/
theorem Traps.not_halts {W : Array Insn} {ro : ByteArray} {s : MachineState}
    (h : Traps W ro s) (n : Nat) : (machineRun W ro n s).status ≠ .halted := by
  obtain ⟨z, ⟨m, hm⟩, hz⟩ := h
  have stay : ∀ (t : MachineState), t.status ≠ .running → ∀ k, machineRun W ro k t = t := by
    intro t ht k
    induction k with
    | zero => rfl
    | succ k ih => simp only [machineRun, ih, machineStep?_not_running W ro t ht]
  intro hn
  have h1 : machineRun W ro (m + n) s = z := by
    rw [machineRun_add, hm, stay z (by rw [hz]; decide)]
  have h2 : machineRun W ro (n + m) s = machineRun W ro n s := by
    rw [machineRun_add, stay _ (by rw [hn]; decide)]
  rw [Nat.add_comm, h1] at h2
  rw [← h2, hz] at hn
  cases hn

/-- Accepted certified emission has no halting run on an input whose IR run is refused. -/
theorem validateMachineProgram_refused
    (p : Program) (ec : FuncCert) (hs : List FuncCert) (x : Input)
    (hv : validateMachineProgram p ec hs = true) (ha : MachineAdmissible p ec hs x)
    (hi : ∃ fuel call, runIRProg p solanaSyscallSem fuel x.ptr x.initMem x.initStackSp x.rodataBase
      x.hostState = .refused call) :
    ∀ z, ¬ MachineHalts (certifiedInsns p ec hs) p.rodata x z := by
  obtain ⟨fuel, call, hi⟩ := hi
  let ir := initFuncIRState p.entry [x.ptr] x.initMem x.initStackSp x.rodataBase p.rodata
  change runIRBlocks p solanaSyscallSem p.entry fuel 0 ir x.hostState = .refused call at hi
  have ready := ready_entry p ec hs hv
  have hpos : fuel ≠ 0 := by
    intro h0
    subst h0
    simp [runIRBlocks] at hi
  obtain ⟨b, hb⟩ : ∃ b, findBlock? p.entry.blocks.toList 0 = some b := by
    cases fuel with
    | zero => exact False.elim (hpos rfl)
    | succ fuel =>
      cases hb : findBlock? p.entry.blocks.toList 0 with
      | none => simp [runIRBlocks, hb] at hi
      | some b => exact ⟨b, rfl⟩
  have hbid : b.id = 0 := eq_of_beq (List.find?_some (p := fun b : Block => b.id == 0) hb)
  have had := ha.2 fuel
  have hframe : FrameAdmissible x ec 0 [] ir.stackPtr := by
    cases fuel with
    | zero => exact False.elim (hpos rfl)
    | succ fuel => exact had.1
  have hparams : checkParameters ec = true := by
    have hc := hv
    simp only [validateMachineProgram, Bool.and_eq_true] at hc
    exact (Bool.and_eq_true_iff.mp hc.1.1.1.2).1
  have hps := checkParameters_sound ec hparams
  have hargs : ∀ i (hi : i < ec.func.params.toList.length),
      ir.vregs ec.func.params.toList[i] = (initState x).regs (argRegList[i]'(by
        have hl := hps.1
        simp only [argRegList, List.length_cons, List.length_nil] at *
        omega)) := by
    intro i hi
    simpa only [ready.params] using entry_args p.entry x p.rodata
      (ready.params ▸ hps.1) (ready.params ▸ hps.2.1) i (by simpa only [ready.params] using hi)
  have hmem : ir.mem = x.initMem := by simp only [ir, initFuncIRState, bindParallelVals_mem]
  have hsp : ir.stackPtr = x.initStackSp := by simp only [ir, initFuncIRState, bindParallelVals_stackPtr]
  have hro : ir.rodataBase = x.rodataBase := by simp only [ir, initFuncIRState, bindParallelVals_rodata]
  let D0 := ActiveAndSaved ec x.initStackSp []
  obtain ⟨n, body, hn, hpc, hst, hframes, hhost, href⟩ :=
    entryPrologue_refines_whole p ec hs hv D0 ec.func.params.toList ir (initState x)
      rfl rfl (fun _ h => h) (fun a _ => congrFun hmem a) hsp hro hargs
  have hF0 : ∀ a, inFrameSpill ir.stackPtr (fcBase ec) (fcTotal ec) a → D0 a :=
    fun _ ha0 => Or.inl (hsp ▸ ha0)
  have hrel : BlockStateRel ec (need ec b) ir.stackPtr D0 ir body := by
    simp only [need, hbid, beq_self_eq_true, ↓reduceIte]
    exact BlockStateRel.ofRef href rfl hF0 hst
  have hAct0 : ∀ a, ActiveAndSaved ec ir.stackPtr [] a → D0 a := fun a hA => by
    rcases hA with hF | ⟨fr, hMem, _⟩
    · exact Or.inl (hsp ▸ hF)
    · cases hMem
  have hPriv0 : ∀ a, D0 a → x.privateRegion a := fun a hD => by
    rcases hD with hF | ⟨fr, hMem, _⟩
    · exact hframe.2.2.2.2.1 a (hsp ▸ hF)
    · cases hMem
  have htrap := blocks_trap p ec hs x hv fuel p.entry ec 0 0 [] x.privateRegion D0 0 b ir body
    ready hb (by simpa only [bodyPc, hbid, beq_self_eq_true, ↓reduceIte, Nat.zero_add] using hpc)
    (by rw [hframes]
        rfl) hAct0 hPriv0 hrel
    (by simpa only [hhost, initState, hsp] using had) _ (by simpa only [hhost, initState] using hi)
  have hall : Traps (certifiedInsns p ec hs) p.rodata (initState x) :=
    Traps.prepend ⟨n, hn⟩ htrap
  rintro z ⟨s0, sN, hin, ⟨m, hm⟩, hout⟩
  have h0 : s0 = initState x := hin.1
  subst h0
  exact hall.not_halts m (hm ▸ hout.1)

end LeanSVM.Compiler.ProgramEndToEnd

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.ProgramEndToEnd."
