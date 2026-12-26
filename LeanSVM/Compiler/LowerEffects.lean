import LeanSVM.Compiler.LowerValue
import LeanSVM.Verify.Hygiene

namespace LeanSVM.Compiler.LowerEffects

open LeanSVM LeanSVM.SBPF LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.LowerIRBridge LeanSVM.Compiler.LowerCertificate
open LeanSVM.Compiler.LowerValue LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.ProgramRefinement

/-- Exact positional scalar correspondence, including the end of both lists. -/
def arguments (m : VarMap) : List MonoAtom → List VReg → Bool
  | [], [] => true
  | a :: xs, r :: rs => decide (ValueRel m a (.reg r)) && arguments m xs rs
  | _, _ => false

/-- Resolve the actual next instruction, retaining its destination, symbol and argument order. -/
def syscall? (ctx : LowerCtx) (n : LowerNode) : Option (Option VReg × String × List VReg) := do
  let f ← n.irLoc.func? ctx.target
  let b ← findBlock? f.blocks.toList n.irLoc.blockId
  match b.stmts.toList.drop n.irLoc.stmtIdx with
  | .syscall d sym rs :: _ => some (d, sym, rs.toList)
  | _ => none

/-- Finite syntax and liveness checks. Unused results are omitted from the successor map. -/
def checkSyscall (ctx : LowerCtx) (n : LowerNode) : Bool :=
  n.rule == .syscall && match n.srcCode, n.succs, syscall? ctx n with
  | .letBind dst (.externCall sym args) body, [j], some (d, irSym, rs) =>
    match ctx.cert.nodes[j]? with
    | none => false
    | some s =>
      decide (s.srcCode = body) && decide (s.irLoc = { n.irLoc with stmtIdx := n.irLoc.stmtIdx + 1 }) &&
      decide (Flow n s) &&
      decide (∀ q ∈ s.jpMap, q ∈ n.jpMap) && (irSym == sym) && decide (args.length ≤ 5) &&
      arguments n.varMap args rs &&
      (match d with
      | none => true
      | some r => decide (jpProtected ctx r s.jpMap)) &&
      VarMap.allMem n.varMap s.varMap (fun p kept => if p.1 = dst then
        match d with
        | none => false
        | some r => decide (p.2 = .reg r)
        else kept && match d with
          | none => true
          | some r => avoids r p.2)
  | _, _, _ => false

/-- A syscall respects the observation relation, including its return value and host metadata. -/
def Respects (region : UInt64 → Prop) (sym : String) : Prop :=
  ∀ t m₁ m₂ h rv m₁' h', MemAgreeOutside region m₁ m₂ →
    solanaSyscallSem.call sym t m₁ h = some (rv, m₁', h') →
    ∃ m₂', solanaSyscallSem.call sym t m₂ h = some (rv, m₂', h') ∧
      MemAgreeOutside region m₁' m₂'

theorem respects_empty {region : UInt64 → Prop} (he : ∀ a, ¬ region a) (sym : String) :
    Respects region sym := by
  intro t m₁ m₂ h rv m₁' h' hm hc
  have eq : m₁ = m₂ := funext (fun a => hm a (he a))
  subst m₂
  exact ⟨m₁', hc, fun _ _ => rfl⟩
private theorem arguments_eval {m env st}
    (hv : ∀ p ∈ m, ∃ v, env.vars p.1 = some v ∧ p.2.Matches st v)
    {args rs} (ha : arguments m args rs = true) :
    evalAtoms env args = some (rs.map (fun r => MonoVal.scalar (st.vregs r))) ∧
      args.length = rs.length := by
  induction args generalizing rs with
  | nil =>
    cases rs
    all_goals simp_all [arguments, evalAtoms]
  | cons a args ih =>
    cases rs with
    | nil => simp [arguments] at ha
    | cons r rs =>
      simp only [arguments, Bool.and_eq_true, decide_eq_true_eq] at ha
      obtain ⟨v, he, hm⟩ := value_sound hv ha.1
      cases v
      all_goals simp only [VarRep.Matches] at hm
      all_goals try contradiction
      obtain ⟨hx, hl⟩ := ih ha.2
      simp [evalAtoms, he, ← hm, hx, hl]
private theorem packed (st : IRState) (rs : List VReg) (hl : rs.length ≤ 5) :
    sysArgs (rs.map (fun r => MonoVal.scalar (st.vregs r))) = some (evalCallArgs st rs.toArray) := by
  rcases rs with _ | ⟨a, rs⟩
  · rfl
  rcases rs with _ | ⟨b, rs⟩
  · simp [sysArgs, evalCallArgs]
  rcases rs with _ | ⟨c, rs⟩
  · simp [sysArgs, evalCallArgs]
  rcases rs with _ | ⟨d, rs⟩
  · simp [sysArgs, evalCallArgs]
  rcases rs with _ | ⟨e, rs⟩
  · simp [sysArgs, evalCallArgs]
  rcases rs with _ | ⟨f, rs⟩
  · simp [sysArgs, evalCallArgs]
  · simp at hl
private theorem matches_regs {a b : IRState} (h : a.vregs = b.vregs) (rep : VarRep) :
    ∀ v, rep.Matches a v → rep.Matches b v := by
  induction rep using VarRep.rec
    (motive_2 := fun rs => ∀ vs, VarRep.MatchesList a rs vs → VarRep.MatchesList b rs vs)
  case unitAny =>
    intro v hv
    exact hv
  case joinedStruct tag okRep errReg ih =>
    intro v hv
    by_cases hz : a.vregs tag = 0
    · simp only [VarRep.Matches, ← h, hz, ite_true] at hv ⊢
      obtain ⟨payload, rfl, hok⟩ := hv
      exact ⟨payload, rfl, ih payload hok⟩
    · simp only [VarRep.Matches, ← h, hz, ite_false] at hv ⊢
      exact hv
  all_goals intros
  all_goals rename_i v hv
  all_goals cases v
  all_goals simp_all [VarRep.Matches, VarRep.MatchesList]
private theorem jp_regs {ctx jm js a b} (h : a.vregs = b.vregs) (hj : JpEnvRel ctx jm js a) :
    JpEnvRel ctx jm js b := by
  induction hj with
  | mk hv hj ih =>
    refine .mk ?_ (fun q hq jp n hf hn => ih q hq jp n hf hn h)
    intro q hq
    obtain ⟨jp, n, hf, hn, hb, hp, hlive, hm⟩ := hv q hq
    refine ⟨jp, n, hf, hn, hb, hp, hlive, ?_⟩
    intro p hpm hnot
    obtain ⟨v, he, hv⟩ := hm p hpm hnot
    exact ⟨v, he, matches_regs h p.2 v hv⟩
private theorem syscall_run {ctx n d sym rs}
    (ha : syscall? ctx n = some (d, sym, rs)) (ic : IRCursor) (blk : Block)
    (hf : n.irLoc.func? ctx.target = some ic.func) (hb : ic.bid = n.irLoc.blockId)
    (hblk : findBlock? ic.func.blocks.toList ic.bid = some blk)
    (hs : ic.stmts = blk.stmts.toList.drop n.irLoc.stmtIdx)
    {rv mem host} (hc : solanaSyscallSem.call sym (evalCallArgs ic.st rs.toArray)
      ic.st.mem ic.env = some (rv, mem, host)) :
    IRSegs ctx.target ic { ic with
      stmts := blk.stmts.toList.drop (n.irLoc.stmtIdx + 1)
      st := hostResult ic.st d rv mem
      env := host } := by
  unfold syscall? at ha
  simp only [hf] at ha
  dsimp only [Bind.bind, Option.bind] at ha
  rw [← hb, hblk] at ha
  dsimp only [Bind.bind, Option.bind] at ha
  cases hd : blk.stmts.toList.drop n.irLoc.stmtIdx with
  | nil => simp [hd] at ha
  | cons stmt rest =>
    cases stmt
    all_goals simp only [hd] at ha
    all_goals try contradiction
    next d' sym' rs' =>
      cases ha
      simp only [Array.toArray_toList] at hc
      rw [List.drop_add_one_eq_tail_drop, hd]
      exact IRSegs.single (.syscall (hs.trans hd) hc)

/-- Local simulation at every input whose private region is respected by the source syscall. -/
theorem checkSyscall_sound_observable {ctx n} (hc : checkSyscall ctx n = true)
    (x : Input) (ho : ∀ dst sym args body,
      n.srcCode = .letBind dst (.externCall sym args) body → Respects x.privateRegion sym) :
    ∀ ks ms ic cs, StateRel ctx n ks x ms ic cs →
      (∀ y, MonoStep ctx.source ctx.rodata ms (.halted y) →
        ∃ ic' z, IRSegs ctx.target ic ic' ∧ ic'.Ret z.retCode z.finalMem z.finalHost ∧ ObsEq x y z) ∧
      (∀ code env k mc, MonoStep ctx.source ctx.rodata ms (.running code env k mc) →
        ∃ j ∈ ctx.succsOf n, ∃ n' ks' ic' cs', ctx.cert.nodes[j]? = some n' ∧
          StackSegs ctx.target (ic :: cs) (ic' :: cs') ∧
          StateRel ctx n' ks' x (.running code env k mc) ic' cs') := by
  simp only [checkSyscall, Bool.and_eq_true] at hc
  obtain ⟨_, hc⟩ := hc
  split at hc
  next dst sym args body j d irSym rs hcode hsucc ha =>
    split at hc
    next => contradiction
    next s hn =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, VarMap.allMem_eq, List.all_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨hbody, hloc⟩, hdepth⟩, hjps⟩, hsym⟩, hlen⟩, hargs⟩, hwrite⟩, hvars⟩ := hc
      subst irSym
      intro ks ms ic cs hrel
      obtain ⟨code, env, k, mc, hms, hc, hk, hd, hf, hb, ⟨blk, hblk, hstmts⟩,
        hm, hh, hsp, hro, hv, hj⟩ := hrel
      subst ms
      rw [hc, hcode]
      obtain ⟨heval, hlength⟩ := arguments_eval hv hargs
      have hpack := packed ic.st rs (hlength ▸ hlen)
      refine ⟨?_, ?_⟩
      · intro y hstep
        cases hstep
      · intro code' env' k' mc' hstep
        cases hstep with
        | letVal he =>
          simp only [evalRhs, heval, hpack] at he
          cases hcall : solanaSyscallSem.call sym (evalCallArgs ic.st rs.toArray) mc.mem mc.host with
          | none => simp [hcall] at he
          | some result =>
            rcases result with ⟨rv, mem, host⟩
            simp only [hcall, RhsOut.val.injEq] at he
            obtain ⟨rfl, rfl⟩ := he
            obtain ⟨mem', hcall', hm'⟩ := ho dst sym args body hcode _ _ _ _ _ _ _ hm hcall
            rw [← hh] at hcall'
            have hseg := syscall_run ha ic blk hf hb hblk hstmts hcall'
            refine ⟨j, by simp [LowerCtx.succsOf, hsucc], s, ks, _, cs, hn, StackSegs.of_segs hseg cs, ?_⟩
            refine ⟨body, env.bind dst (.scalar rv), k, _, rfl, hbody.symm, hdepth.move hk, hdepth.depth hd, ?_, ?_,
              ⟨blk, hblk, ?_⟩, ?_, rfl, ?_, ?_, ?_, ?_⟩
            · simpa [hloc, IRLoc.func?] using hf
            · simpa [hloc] using hb
            · simp [hloc]
            · cases d
              all_goals exact hm'
            · cases d
              all_goals exact hsp
            · cases d
              all_goals exact hro
            · intro p hp
              have hpv := hvars p hp
              by_cases he : p.1 = dst
              · simp only [he, ↓reduceIte] at hpv
                cases d with
                | none => contradiction
                | some r =>
                  have hr := of_decide_eq_true hpv
                  refine ⟨.scalar rv, by simp [MonoEnv.bind, he], ?_⟩
                  simp [hr, VarRep.Matches, hostResult, IRState.setVReg]
              · simp only [he, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hpv
                obtain ⟨v, hev, hmatch⟩ := hv p hpv.1
                refine ⟨v, by simpa [MonoEnv.bind, he] using hev, ?_⟩
                have hmatch' := matches_regs (a := ic.st) (b := ic.st.setMem mem') rfl p.2 v hmatch
                cases d with
                | none => exact hmatch'
                | some r => exact action_preserves (.imm r rv) _ p.2 v hpv.2 hmatch'
            · have hj' := jp_regs (a := ic.st) (b := ic.st.setMem mem') rfl (jp_subset hjps hj)
              cases d with
              | none => exact hj'
              | some r =>
                  exact jp_write (of_decide_eq_true hwrite) hj' rv
        | letCall he =>
          simp only [evalRhs, heval, hpack] at he
          split at he
          all_goals contradiction
  next => contradiction
private theorem memset_loop (region : UInt64 → Prop) (dst val len : UInt64)
    (i : Nat) (a b : SvmState) (hm : MemAgreeOutside region a.mem b.mem)
    (hh : a.toMeta = b.toMeta) :
    MemAgreeOutside region (sysMemset.loop dst val len i a).mem
      (sysMemset.loop dst val len i b).mem ∧
      (sysMemset.loop dst val len i a).toMeta = (sysMemset.loop dst val len i b).toMeta := by
  induction i generalizing a b with
  | zero => exact ⟨hm, hh⟩
  | succ i ih =>
    apply ih
    · intro addr ha
      simp only [SvmState.writeU8]
      split
      · rfl
      · exact hm addr ha
    · exact hh

/-- Memset writes identical bytes on both sides and never reads private memory. -/
theorem respects_memset (region : UInt64 → Prop) : Respects region "sol_memset_" := by
  intro t m₁ m₂ h rv m₁' h' hm hc
  simp only [solanaSyscallSem, sysMemset_eq_loop] at hc ⊢
  by_cases hg : (t.1 == 0 && t.2.2.1 != 0) = true
  · simp [hg] at hc
  · simp only [hg, Bool.false_eq_true, ite_false] at hc ⊢
    cases hc
    have hr := memset_loop region t.1 t.2.1 t.2.2.1 t.2.2.1.toNat
      (SvmState.ofMemMeta m₁ h) (SvmState.ofMemMeta m₂ h) hm rfl
    exact ⟨_, by rw [hr.2], hr.1⟩

/-- Log64 reads only its scalar arguments and retains the original byte memory. -/
theorem respects_log64 (region : UInt64 → Prop) : Respects region "sol_log_64_" := by
  intro t m₁ m₂ h rv m₁' h' hm hc
  simp only [solanaSyscallSem, sysLog64] at hc ⊢
  cases hc
  exact ⟨m₂, rfl, hm⟩

/-- The unconditional checker for the two syscalls that respect every private region. -/
def checkMemsetLog64 (ctx : LowerCtx) (n : LowerNode) : Bool :=
  checkSyscall ctx n && match n.srcCode with
  | .letBind _ (.externCall sym _) _ => sym == "sol_memset_" || sym == "sol_log_64_"
  | _ => false

theorem checkSyscall_memset_log64_sound : RuleSound checkMemsetLog64 := by
  intro ctx n hc ks x ms ic cs hr
  obtain ⟨hc, hs⟩ := Bool.and_eq_true_iff.mp hc
  apply checkSyscall_sound_observable hc x ?_ ks ms ic cs hr
  intro dst sym args body he
  simp only [he, Bool.or_eq_true, beq_iff_eq] at hs
  rcases hs with rfl | rfl
  · exact respects_memset x.privateRegion
  · exact respects_log64 x.privateRegion

/-- Three distinct registers and a live result exercise order, arity and destination checks. -/
def memsetNode : LowerNode :=
  { witnessNode0 with
    srcCode := .letBind 4 (.externCall "sol_memset_" [.var 1, .var 2, .var 3]) (.ret 4)
    varMap := [(1, .reg 1), (2, .reg 2), (3, .reg 3)]
    rule := .syscall }

def memsetSucc : LowerNode :=
  { witnessNode1 with srcCode := .ret 4, varMap := [(4, .reg 4), (1, .reg 1), (2, .reg 2), (3, .reg 3)] }

def memsetCtx (sym : String := "sol_memset_") (rs : Array VReg := #[1, 2, 3]) : LowerCtx :=
  valueContext memsetNode memsetSucc #[.syscall (some 4) sym rs]

theorem memset_accepted : checkSyscall memsetCtx memsetNode = true := by
  simp [checkSyscall, memsetCtx, valueContext, memsetNode, memsetSucc, witnessNode0, witnessNode1,
    syscall?, IRLoc.func?, findBlock?, arguments, ValueRel, avoids, jpProtected, jpClosure]
  decide
theorem memset_simulation : NodeSimulation memsetCtx memsetNode := by
  apply checkSyscall_memset_log64_sound
  rw [checkMemsetLog64, memset_accepted]
  rfl

theorem changed_symbol_rejected :
    checkSyscall (memsetCtx "sol_memcpy_") memsetNode = false := by decide
theorem dropped_argument_rejected :
    checkSyscall (memsetCtx "sol_memset_" #[1, 2]) memsetNode = false := by decide
theorem swapped_arguments_rejected :
    checkSyscall (memsetCtx "sol_memset_" #[2, 1, 3]) memsetNode = false := by decide

/-- The concrete run fills one byte with 7 at address 16. Address 99 is compiler-private. -/
def concreteState : IRState :=
  { vregs := fun r => if r = 1 then 16 else if r = 2 then 7 else if r = 3 then 1 else 0
    mem := fun _ => 0, stackPtr := 0, rodataBase := 0, rodataBytes := ByteArray.empty }

def concreteEnv : MonoEnv := ⟨fun r => some (.scalar (concreteState.vregs r)), []⟩
def concreteMach : MonoMach := ⟨concreteState.mem, {}⟩
def concreteInput : Input :=
  { ptr := 16, initMem := concreteState.mem, initStackSp := 0, hostState := {}
    privateRegion := fun a => a = 99 }
def concreteCursor : IRCursor :=
  ⟨memsetCtx.target.entry, 0, [.syscall (some 4) "sol_memset_" #[1, 2, 3]], concreteState, {}⟩
def concreteSource : MonoState := .running memsetNode.srcCode concreteEnv [] concreteMach

theorem concrete_related : StateRel memsetCtx memsetNode [] concreteInput concreteSource concreteCursor [] := by
  refine ⟨_, _, _, _, rfl, rfl, .nil, ?_, rfl, rfl, ⟨_, rfl, rfl⟩,
    (fun _ _ => rfl), rfl, rfl, rfl, ?_, JpEnvRel.nil _ _ _⟩
  · intro d hd
    cases hd
    rfl
  · intro p hp
    simp only [memsetNode, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    all_goals exact ⟨_, rfl, rfl⟩

/-- The one-byte `sysMemset` overlay of the concrete run, as the byte written at address 16. -/
private theorem concrete_fill : memFillBytes (fun _ => 0) 16 7 1 = fun a => if a == 16 then 7 else 0 :=
  congrArg (fun r => match r with | .ok _ s | .err _ s => s.mem) (sysMemset_eq_loop 16 7 1 { mem := fun _ => 0 })

theorem concrete_runs :
    MonoStep memsetCtx.source memsetCtx.rodata concreteSource
      (.running (.ret 4) (concreteEnv.bind 4 (.scalar 0)) []
        ⟨fun a => if a == 16 then 7 else 0, {}⟩) :=
  .letVal (concrete_fill ▸ rfl)

/-- Applying the universal simulation to an inhabited relation and an actual successful syscall. -/
theorem concrete_simulated :
    ∃ j ∈ memsetCtx.succsOf memsetNode, ∃ n' ks' ic' cs', memsetCtx.cert.nodes[j]? = some n' ∧
      StackSegs memsetCtx.target (concreteCursor :: []) (ic' :: cs') ∧
      StateRel memsetCtx n' ks' concreteInput
        (.running (.ret 4) (concreteEnv.bind 4 (.scalar 0)) []
          ⟨fun a => if a == 16 then 7 else 0, {}⟩) ic' cs' :=
  (memset_simulation [] concreteInput concreteSource concreteCursor [] concrete_related).2
    _ _ _ _ concrete_runs

/-- The whole program binds its input and materializes both remaining syscall arguments. -/
def reachableMemset : MonoProgram :=
  { entry := `entry
    decls := [{
      name := `entry
      params := [0]
      body := .letBind 2 (.atom (.lit (.uint64 7)))
        (.letBind 3 (.atom (.lit (.uint64 1)))
          (.letBind 4 (.externCall "sol_memset_" [.var 0, .var 2, .var 3]) (.ret 4))) }] }

def reachableMemsetIR : Program :=
  { entry := { name := "memset", params := #[0], blocks := #[
      { id := 0, stmts := #[.constImm 2 7, .constImm 3 1,
          .syscall (some 4) "sol_memset_" #[0, 2, 3]], term := .ret 4 }] }
    rodata := ByteArray.empty }

def concreteOutput : Output :=
  ⟨0, fun a => if a == 16 then 7 else 0, {}⟩

theorem reachable_memset_checked : checkMonoProgram reachableMemset = true := by decide

theorem reachable_memset_source_halts :
    MonoHalts reachableMemset [] concreteInput concreteOutput := by
  rw [show concreteOutput = ⟨0, memFillBytes (fun _ => 0) 16 7 1, {}⟩ from concrete_fill ▸ rfl]
  refine .step (.letVal rfl) ?_
  refine .step (.letVal rfl) ?_
  refine .step (.letVal rfl) ?_
  exact .step (.retTop rfl) (.refl _)

theorem reachable_memset_ir_halts : IRHalts reachableMemsetIR concreteInput concreteOutput := by
  refine ⟨1, ?_⟩
  unfold IRHaltsWithFuel evalIRProg
  simp [reachableMemsetIR, concreteInput, concreteState, concreteOutput,
    evalIRProgBlocks, evalIRProgBlocks.evalIRProgStmts, evalIRStmt, evalIRTerm,
    initFuncIRState, findBlock?, bindParallelVals, IRState.setVReg, evalCallArgs,
    solanaSyscallSem, sysMemset_eq_loop, sysMemset.loop, SvmState.writeU8,
    SvmState.ofMemMeta, SvmState.toMeta]

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerEffects."
end LeanSVM.Compiler.LowerEffects
