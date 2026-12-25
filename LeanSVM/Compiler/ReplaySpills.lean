/- Concrete spill separation for one input, including helper calls and loop back edges. -/
import LeanSVM.Compiler.ReplayInput

set_option autoImplicit false
namespace LeanSVM.Compiler.ReplaySpills
open LeanSVM LeanSVM.Verify SBPF Proofs LowerObservation LowerProofs ProgramRefinement ProgramMachine
open ProgramBlockRefinement ProgramCallRefinement ProgramEndToEnd CertifiedAdmissibility
open RuntimeFrameSafety SpillReachability CompileProofs ExecutionContract
open LowerReachSafety LowerSemantics LowerCertificate CertifiedEmission CertifiedElf OptimizeProofs

/-- Bytes known to have been written identically by the IR and the machine. -/
private abbrev Written := Std.HashSet Ptr
private abbrev Clear (D : Ptr → Prop) (w : Written) := ∀ a ∈ w, ¬ D a

private def touched (ir : IRState) (s : Stmt) : List Ptr :=
  let span (p : Ptr) (w : MemSize) := (List.range (memSizeNat w)).map fun k => p + UInt64.ofNat k
  match s with
  | .load w _ r off | .store w r off _ | .storeImm w r off _ =>
    span (ir.vregs r + signExt16 off) w
  | .loadStack w _ off | .storeStack w off _ | .storeStackImm w off _ =>
    span (ir.stackPtr + signExt16 off) w
  | .rodataLoad w _ r off _ => span (rodataAddr ir.rodataBase w off (ir.vregs r)) w
  | .alloc _ _ => span stackCell .b8
  | _ => []

private def mark (w : Written) (ir : IRState) (s : Stmt) : Written :=
  if stmtIsStore s then w.insertMany ((touched ir s).filter fun a => a < STACK_MEM_HI) else w

private theorem mark_clear {D w} (c : Clear D w) (ir : IRState) (s : Stmt) :
    Clear (stmtNextDirty D ir s) (mark w ir s) := by
  intro a ha h
  unfold mark at ha
  split at ha
  · rcases Std.HashSet.mem_insertMany_list.mp ha with old | new
    · exact c a old (stmtNextDirty_sub _ _ _ h)
    have bytes := (List.mem_filter.mp (List.contains_iff_mem.mp new)).1
    cases s
    all_goals simp only [touched, List.mem_map, List.mem_range, stmtNextDirty,
      stmtIsStore, stmtCleared, ↓reduceIte] at *
    all_goals try contradiction
    all_goals obtain ⟨k, hk, he⟩ := bytes
    all_goals exact h.2 ⟨k, hk, he.symm⟩
  · exact c a ha (stmtNextDirty_sub _ _ _ h)

/-- Not a byte of `stackCell`, which only `alloc` may touch. -/
private def notCell (a : Ptr) : Bool := !decide (stackCell.toNat ≤ a.toNat ∧ a.toNat < stackCell.toNat + 8)

private def access (allowed : Ptr → Bool) (w : Written) (ir : IRState) (s : Stmt) : Bool :=
  (touched ir s).all (fun a => (s.isAlloc || notCell a) && if stmtIsStore s then allowed a else
    decide (a.toNat < STACK_MEM_LO.toNat ∨ STACK_MEM_HI.toNat ≤ a.toNat) || w.contains a) &&
  match s with
  | .rodataLoad sz _ r off n =>
    loadBytes ir.mem (rodataAddr ir.rodataBase sz off (ir.vregs r)) sz ==
      rodataLoadVal ir.rodataBytes sz off n (ir.vregs r)
  | _ => true

private abbrev Protects (allowed : Ptr → Bool) (A : Ptr → Prop) := ∀ a, allowed a = true → ¬ A a

private theorem not_cell {p : Program} {a : Ptr} (h : notCell a = true) : ¬ cellOf p a := by
  simp only [notCell, Bool.not_eq_true', decide_eq_false_iff_not] at h
  exact fun c => h c.2

private theorem safe {p : Program} {A D allowed w ir s}
    (live : Protects allowed A) (c : Clear D w) (stack : ∀ a, D a → backendPrivate a)
    (ok : access allowed w ir s = true) : stmtAccessSafe (cellOf p) A D ir s := by
  obtain ⟨bytes, mirror⟩ := Bool.and_eq_true _ _ |>.mp ok
  have all : ∀ a ∈ touched ir s, ¬ accessAvoid (cellOf p) A D s a := by
    intro a ha
    obtain ⟨away, h⟩ := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp bytes a ha)
    have plain : ¬ (if stmtIsStore s then A a else D a) := by
     by_cases hs : stmtIsStore s = true
     all_goals simp only [hs, ↓reduceIte, Bool.false_eq_true] at h ⊢
     · exact live a h
     · simp only [Bool.or_eq_true, decide_eq_true_eq, Std.HashSet.contains_iff_mem] at h
       rcases h with outside | hw
       · intro hd
         have := stack a hd
         unfold backendPrivate at this
         omega
       · exact c a hw
    unfold accessAvoid
    split
    · exact plain
    · rename_i na
      refine not_or.mpr ⟨plain, not_cell ?_⟩
      have : s.isAlloc = false := by
        cases s
        all_goals first | rfl | exact absurd rfl (na _ _)
      simpa only [this, Bool.false_or] using away
  cases s
  all_goals simp only [stmtAccessSafe, accessAvoid, stmtIsStore, ↓reduceIte, Bool.false_eq_true,
    stmtMemDisjointFromSpills, touched, List.mem_map, List.mem_range] at all ⊢
  all_goals try trivial
  all_goals try refine ⟨?_, beq_iff_eq.mp mirror⟩
  all_goals exact fun k hk => all _ ⟨k, hk, rfl⟩

private def outside (sp : Ptr) (fc : FuncCert) (a : Ptr) : Bool :=
  decide (fcTotal fc ≤ sp.toNat ∧ fcTotal fc ≤ 4096 ∧
    ((a.toNat : Int) < (sp.toNat : Int) - fcTotal fc ∨ (sp.toNat : Int) - fcBase fc ≤ (a.toNat : Int)))

private theorem outside_safe (sp : Ptr) (fc : FuncCert) :
    Protects (outside sp fc) (inFrameSpill sp (fcBase fc) (fcTotal fc)) := by
  intro a ha spill
  obtain ⟨lo, size, out⟩ := of_decide_eq_true ha
  obtain ⟨_, al, ah⟩ := inFrameSpill_bounds_gen lo sp.toNat_lt size spill
  omega

private def enter (allowed : Ptr → Bool) (hs : List FuncCert) (name : String) (sp a : Ptr) : Bool :=
  allowed a && hs.all fun hc => hc.func.name != name || outside sp hc a

private theorem enter_safe {v hs name sp hc a} (hm : hc ∈ hs) (hn : hc.func.name = name)
    (ok : enter v hs name sp a = true) : ¬ inFrameSpill sp (fcBase hc) (fcTotal hc) a := by
  have current := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp ok).2 _ hm
  exact outside_safe _ _ a (by simpa only [hn, bne_self_eq_false, Bool.false_or] using current)

/-- Enter and leave a helper with caller bytes only. Deeper spill slots may be dirty again. -/
private def carry (d : Nat) (allowed : Ptr → Bool) (w : Written) : Written :=
  w.filter fun a => allowed a && decide (d < 64 ∧ a.toNat < (sbpfInitStackSp + 4096 * UInt64.ofNat d).toNat)

private abbrev Below (x : Input) (hs : List FuncCert) :=
  ∀ d, d < 64 → ∀ a : Ptr, a.toNat < (sbpfInitStackSp + 4096 * UInt64.ofNat d).toNat → ¬ LaterSpills x hs d a

private theorem carry_mem {x hs d allowed w a} (geom : Below x hs) (ha : a ∈ carry d allowed w) :
    a ∈ w ∧ allowed a = true ∧ ¬ LaterSpills x hs d a := by
  obtain ⟨h, ok⟩ := Std.HashSet.mem_filter.mp ha
  simp only [Std.HashSet.get_eq, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ⟨h, ok.1, geom d ok.2.1 a ok.2.2⟩

/-- Follow the operational reachability rules. The production evaluator supplies the state
    at each return and block terminator. The monitor tracks only stack visibility. -/
private def audit (p : Program) (hs : List FuncCert) :
    Nat → Nat → (Ptr → Bool) → Written → Func → Location → IRState → Host → Option Written
  | 0, _, _, _, _, _, _, _ => none
  | n+1, d, allowed, w, f, .block bid, ir, env => do
    let b ← findBlock? f.blocks.toList bid
    let w' ← audit p hs n d allowed w f (.stmts b.stmts.toList) ir env
    let (ir', env') ← evalIRProgBlocks.evalIRProgStmts p solanaSyscallSem n b.stmts.toList ir env
    match evalIRTerm b.term ir' with
    | .ret _ => some w'
    | .retTagWord .. => none
    | .trap => none
    | .jump tgt args =>
      let tb ← findBlock? f.blocks.toList tgt
      audit p hs n d allowed w' f (.block tgt) (bindBlockParams tb.params args ir') env'
  | _+1, _, _, w, _, .stmts [], _, _ => some w
  | n+1, d, allowed, w, f, .stmts (s :: ss), ir, env =>
    if access allowed w ir s then
      match evalIRStmt s ir with
      | some ir' => audit p hs n d allowed (mark w ir s) f (.stmts ss) ir' env
      | none => match s with
        | .syscall dst sym args =>
          let ca := evalCallArgs ir args
          if ReplaySyscall.check (fun a => allowed a && notCell a) sym ca.1 then
            match solanaSyscallSem.call sym ca ir.mem env with
            | none => none
            | some (rv, mem, e) =>
              audit p hs n d allowed (w.insertMany (ReplaySyscall.writes sym ca.1)) f
                (.stmts ss) (retState ir dst rv mem) e
          else none
        | .call dst name args => do
          let hf ← findHelper? p.helpers.toList name
          let init := initFuncIRState hf (args.toList.map ir.vregs) ir.mem (ir.stackPtr + 4096)
            ir.rodataBase ir.rodataBytes
          let next := enter allowed hs hf.name (ir.stackPtr + 4096)
          let wc ← audit p hs n (d+1) next (carry d next w) hf (.block 0) init env
          let .halted rv mem' env' := evalIRProgBlocks p solanaSyscallSem hf n 0 init env | none
          audit p hs n d allowed (carry d allowed wc) f (.stmts ss) (retState ir dst rv mem') env'
        | _ => none
    else none

private theorem same_call {p hf ir env n m r1 r2 mem1 mem2 e1 e2}
    (a : evalIRProgBlocks p solanaSyscallSem hf n 0 ir env = .halted r1 mem1 e1)
    (b : evalIRProgBlocks p solanaSyscallSem hf m 0 ir env = .halted r2 mem2 e2) :
    r1 = r2 ∧ mem1 = mem2 ∧ e1 = e2 := by
  have x := (evalIRProgBlocks_fuel_mono p solanaSyscallSem n _ (Nat.le_max_left n m)).1 _ _ _ _ _ _ _ a
  have y := (evalIRProgBlocks_fuel_mono p solanaSyscallSem m _ (Nat.le_max_right n m)).1 _ _ _ _ _ _ _ b
  exact IRProgOutcome.halted.inj (x.symm.trans y)

private theorem same_body {p ir env n m ss ir1 ir2 e1 e2}
    (a : evalIRProgBlocks.evalIRProgStmts p solanaSyscallSem n ss ir env = some (ir1, e1))
    (b : evalIRProgBlocks.evalIRProgStmts p solanaSyscallSem m ss ir env = some (ir2, e2)) :
    ir1 = ir2 ∧ e1 = e2 := by
  have x := (evalIRProgBlocks_fuel_mono p solanaSyscallSem n _ (Nat.le_max_left n m)).2 _ _ _ _ _ a
  have y := (evalIRProgBlocks_fuel_mono p solanaSyscallSem m _ (Nat.le_max_right n m)).2 _ _ _ _ _ b
  exact Prod.mk.inj (Option.some.inj (x.symm.trans y))

private theorem call_parts {p hs n d v w f dst name args ss ir env z hf}
    (find : findHelper? p.helpers.toList name = some hf)
    (ok : audit p hs (n+1) d v w f (.stmts (.call dst name args :: ss)) ir env = some z) :
    let next := enter v hs hf.name (ir.stackPtr + 4096)
    let init := initFuncIRState hf (args.toList.map ir.vregs) ir.mem (ir.stackPtr + 4096)
      ir.rodataBase ir.rodataBytes
    ∃ wc rv mem e, audit p hs n (d+1) next (carry d next w) hf (.block 0) init env = some wc ∧
      evalIRProgBlocks p solanaSyscallSem hf n 0 init env = .halted rv mem e ∧
      audit p hs n d v (carry d v wc) f (.stmts ss) (retState ir dst rv mem) e = some z := by
  simp only [audit, access, touched, List.all_nil, Bool.and_self, ↓reduceIte, evalIRStmt, find,
    Bind.bind, Option.bind_some] at ok
  obtain ⟨wc, hc, tail⟩ := Option.bind_eq_some_iff.mp ok
  split at tail
  · exact ⟨wc, _, _, _, hc, by assumption, tail⟩
  · cases tail

private theorem syscall_parts {p hs n d v w f dst sym args ss ir env z rv mem e D}
    (c : Clear D w) (step : solanaSyscallSem.call sym (evalCallArgs ir args) ir.mem env = some (rv, mem, e))
    (ok : audit p hs (n+1) d v w f (.stmts (.syscall dst sym args :: ss)) ir env = some z) :
    ∃ w', Clear (stmtNextDirty D ir (.syscall dst sym args)) w' ∧
      audit p hs n d v w' f (.stmts ss) (retState ir dst rv mem) e = some z := by
  simp only [audit, access, touched, List.all_nil, Bool.and_self, ↓reduceIte, evalIRStmt, step] at ok
  split at ok
  · rename_i checked
    refine ⟨_, ?_, ok⟩
    intro a ha bad
    rcases Std.HashSet.mem_insertMany_list.mp ha with old | new
    · exact c a old bad.1
    · exact bad.2 (ReplaySyscall.cleared checked (List.contains_iff_mem.mp new))
  · cases ok

private theorem same_sp (ir : IRState) (dst : Option VReg) (rv : UInt64) (mem : Mem) :
    (retState ir dst rv mem).stackPtr = ir.stackPtr := by
  cases dst
  all_goals rfl

private theorem plain_parts {p hs n d v w f s ss ir env z next}
    (step : evalIRStmt s ir = some next)
    (ok : audit p hs (n+1) d v w f (.stmts (s :: ss)) ir env = some z) :
    audit p hs n d v (mark w ir s) f (.stmts ss) next env = some z := by
  simp only [audit, step] at ok
  split at ok
  · exact ok
  · cases ok

private theorem block_parts {p hs n d v w f bid ir env z b}
    (find : findBlock? f.blocks.toList bid = some b)
    (ok : audit p hs (n+1) d v w f (.block bid) ir env = some z) :
    ∃ wc ir' e, audit p hs n d v w f (.stmts b.stmts.toList) ir env = some wc ∧
      evalIRProgBlocks.evalIRProgStmts p solanaSyscallSem n b.stmts.toList ir env = some (ir', e) ∧
      (match evalIRTerm b.term ir' with
       | .ret _ => some wc
       | .retTagWord .. => none
       | .trap => none
       | .jump tgt args => (findBlock? f.blocks.toList tgt).bind fun tb =>
          audit p hs n d v wc f (.block tgt) (bindBlockParams tb.params args ir') e) = some z := by
  simp only [audit, find,
    Bind.bind, Option.bind_some] at ok
  obtain ⟨wc, hc, rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨ir', e⟩, he, tail⟩ := Option.bind_eq_some_iff.mp rest
  exact ⟨wc, ir', e, hc, he, tail⟩

/-- The checked output underapproximates the bytes clean after an actual execution.
    Its fuel need not be the fuel in a ReachD derivation. -/
private def Post (p : Program) (hs : List FuncCert) (x : Input) (d : Nat)
    (f : Func) (ir : IRState) (env : Host) (D : Ptr → Prop) (z : Written) : Location → Prop
  | .block bid => ∀ m rv mem e, evalIRProgBlocks p solanaSyscallSem f m bid ir env = .halted rv mem e →
      Clear (evalIRBlocksDirty p hs x f m d bid ir env D) z
  | .stmts ss => ∀ m D' ir' e,
      evalIRStmtsDirtyWith (fun p hs x hf d' => evalIRBlocksDirty p hs x hf m d')
        p hs x m d ss ir env D = some (D', ir', e) → Clear D' z

private theorem carry_clear {x hs D w} (geom : Below x hs) (c : Clear D w) (d : Nat) (v : Ptr → Bool) :
    Clear (fun a => D a ∨ LaterSpills x hs d a) (carry d v w) := by
  intro a ha
  obtain ⟨hw, _, later⟩ := carry_mem geom ha
  exact not_or.mpr ⟨c a hw, later⟩

private theorem post {x hs p n d v w f loc ir env z D} (geom : Below x hs)
    (c : Clear D w) (ok : audit p hs n d v w f loc ir env = some z) :
    Post p hs x d f ir env D z loc := by
  induction n generalizing d v w f loc ir env z D with
  | zero => cases ok
  | succ n ih =>
    cases loc with
    | block bid =>
      intro m rv mem e run
      cases m with
      | zero => simp [evalIRProgBlocks] at run
      | succ m =>
        unfold evalIRProgBlocks at run
        split at run
        · contradiction
        rename_i b hb
        split at run
        · contradiction
        rename_i ir' e' body
        obtain ⟨wc, _, _, checked, ev, term⟩ := block_parts hb ok
        obtain ⟨rfl, rfl⟩ := same_body ev body
        obtain ⟨D', he⟩ := evalIRStmtsDirty_of_eval (hs := hs) (x := x) (depth := d) (D := D) body
        have cleared := ih c checked m D' _ _ he
        simp only [evalIRBlocksDirty, hb, he]
        split at run
        · rename_i ht
          rw [ht] at term ⊢
          cases term
          exact cleared
        · contradiction
        · contradiction
        · rename_i tgt args ht
          split at run
          · contradiction
          rename_i tb htb
          split at run
          · rename_i sz
            simp only [ht, htb, sz, ↓reduceIte, Option.bind_some] at term ⊢
            exact ih cleared term m rv mem e run
          · contradiction
    | stmts ss =>
      intro m D' ir' e run
      cases ss with
      | nil =>
        cases run
        cases ok
        exact c
      | cons s rest =>
        cases s with
        | syscall =>
          dsimp only [evalIRStmtsDirtyWith] at run
          split at run
          · contradiction
          rename_i rv mem e' step
          obtain ⟨_, c', tail⟩ := syscall_parts c step ok
          exact ih c' tail m D' ir' e run
        | call dst name args =>
          dsimp only [evalIRStmtsDirtyWith] at run
          split at run
          · contradiction
          rename_i hf hfnd
          split at run
          case isFalse => contradiction
          split at run
          · contradiction
          · contradiction
          rename_i rv mem e' exec
          obtain ⟨wc, _, _, _, checked, ev, tail⟩ := call_parts hfnd ok
          obtain ⟨rfl, rfl, rfl⟩ := same_call ev exec
          have cleared := ih (carry_clear geom c _ _) checked m _ _ _ exec
          apply ih _ tail m D' ir' e run
          exact fun a ha => cleared a (carry_mem geom ha).1
        | callTagWord t w name args =>
          simp [audit, evalIRStmt] at ok
        | _ =>
          obtain ⟨_, step, rest⟩ := evalIRStmtsDirtyWith_plain_some
            (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
            (fun _ _ _ _ h => by cases h) run
          exact ih (mark_clear c _ _) (plain_parts step ok) m D' ir' e rest

private theorem resume {p hs x fc d saved D ir env f v w n dst name args ss hf fuel rv mem e z}
    (geom : Below x hs) (live : Protects v (ActiveAndSaved fc ir.stackPtr saved)) (c : Clear D w)
    (find : findHelper? p.helpers.toList name = some hf)
    (exec : evalIRProgBlocks p solanaSyscallSem hf fuel 0
      (initFuncIRState hf (args.toList.map ir.vregs) ir.mem (ir.stackPtr + 4096)
        ir.rodataBase ir.rodataBytes) env = .halted rv mem e)
    (ok : audit p hs (n+1) d v w f (.stmts (.call dst name args :: ss)) ir env = some z) :
    ∃ wc, Protects v (ActiveAndSaved fc (retState ir dst rv mem).stackPtr saved) ∧
      Clear (callNextDirty p hs x fc d saved D ir env hf args fuel) wc ∧
      audit p hs n d v wc f (.stmts ss) (retState ir dst rv mem) e = some z := by
  obtain ⟨wc, _, _, _, checked, ev, tail⟩ := call_parts find ok
  obtain ⟨rfl, rfl, rfl⟩ := same_call ev exec
  have clear := post geom (carry_clear geom c _ _) checked fuel _ _ _ exec
  refine ⟨_, ?_, ?_, tail⟩
  · cases dst
    all_goals exact live
  intro a ha bad
  obtain ⟨hw, allowed, later⟩ := carry_mem geom ha
  rcases bad with h | ⟨_, h⟩ | h
  · exact clear a hw h
  · exact live a allowed h
  · exact later h

private theorem body_clear {x hs p fc d saved D ss ir env D' ir' e f n v w z}
    (geom : Below x hs) (live : Protects v (ActiveAndSaved fc ir.stackPtr saved)) (c : Clear D w)
    (ok : audit p hs n d v w f (.stmts ss) ir env = some z)
    (steps : StmtStepsD p hs x fc d saved D ss ir env D' ir' e) : Clear D' z := by
  induction steps generalizing n w with
  | nil =>
    cases n
    · cases ok
    cases ok
    exact c
  | plain he _ ih =>
    cases n
    · cases ok
    exact ih (by rw [evalIRStmt_sp _ _ _ he]
                 exact live) (mark_clear c _ _) (plain_parts he ok)
  | syscall step _ ih =>
    cases n
    · cases ok
    obtain ⟨_, c', tail⟩ := syscall_parts c step ok
    exact ih (by rw [same_sp]
                 exact live) c' tail
  | resume find _ exec _ ih =>
    cases n
    · cases ok
    obtain ⟨_, live', c', tail⟩ := resume geom live c find exec ok
    exact ih live' c' tail
  | resumeTagWord =>
    cases n
    · cases ok
    simp [audit, evalIRStmt] at ok

private def root (p : Program) (x : Input) (ec : FuncCert) (hs : List FuncCert) (fuel : Nat) :=
  audit p hs fuel 0 (outside x.initStackSp ec) ∅ p.entry (.block 0)
    (initFuncIRState p.entry [x.ptr] x.initMem x.initStackSp x.rodataBase p.rodata) x.hostState

private theorem reachable {p x ec hs fuel out f fc d saved D loc ir env} (geom : Below x hs)
    (ok : root p x ec hs fuel = some out) (hr : ReachD p ec hs x f fc d saved D loc ir env) :
    ∃ n v w z, Protects v (ActiveAndSaved fc ir.stackPtr saved) ∧ Clear D w ∧
      audit p hs n d v w f loc ir env = some z := by
  induction hr with
  | entry =>
    refine ⟨_, _, _, _, ?_, ?_, ok⟩
    · simp only [initFuncIRState, LowerProofs.bindParallelVals_stackPtr]
      intro a allowed bad
      rcases bad with spill | ⟨_, absurdMem, _⟩
      · exact outside_safe _ _ a allowed spill
      · cases absurdMem
    · simp [Clear]
  | body _ hb ih =>
    obtain ⟨_ | n, v, w, _, live, c, h⟩ := ih
    · cases h
    obtain ⟨_, _, _, body, _⟩ := block_parts hb h
    exact ⟨_, _, _, _, live, c, body⟩
  | plain _ he ih =>
    obtain ⟨_ | n, v, w, _, live, c, h⟩ := ih
    · cases h
    refine ⟨_, _, _, _, ?_, mark_clear c _ _, plain_parts he h⟩
    rw [evalIRStmt_sp _ _ _ he]
    exact live
  | syscall _ step ih =>
    obtain ⟨_ | n, _, _, _, live, c, h⟩ := ih
    · cases h
    obtain ⟨_, c', tail⟩ := syscall_parts c step h
    refine ⟨_, _, _, _, ?_, c', tail⟩
    rw [same_sp]
    exact live
  | callee _ hf _ hm hn ih =>
    obtain ⟨_ | n, v, w, _, live, c, h⟩ := ih
    · cases h
    obtain ⟨_, _, _, _, checked, _⟩ := call_parts hf h
    refine ⟨_, _, _, _, ?_, ?_, checked⟩
    · simp only [initFuncIRState, LowerProofs.bindParallelVals_stackPtr]
      intro a ha bad
      have old := ((Bool.and_eq_true _ _).mp ha).1
      rcases bad with spill | ⟨fr, hfr, spill⟩
      · exact enter_safe hm hn ha spill
      rcases List.mem_cons.mp hfr with rfl | mem
      · exact live a old (.inl spill)
      · exact live a old (.inr ⟨fr, mem, spill⟩)
    · intro a ha bad
      obtain ⟨hw, allowed, _⟩ := carry_mem geom ha
      exact bad.elim (c a hw) (enter_safe hm hn allowed)
  | resume _ find _ exec ih =>
    obtain ⟨_ | n, _, _, _, live, c, h⟩ := ih
    · cases h
    obtain ⟨_, live', c', tail⟩ := resume geom live c find exec h
    exact ⟨_, _, _, _, live', c', tail⟩
  | calleeTagWord _ _ _ _ _ ih =>
    obtain ⟨_ | n, _, _, _, _, _, h⟩ := ih
    · cases h
    simp [audit, evalIRStmt] at h
  | resumeTagWord _ _ _ _ ih =>
    obtain ⟨_ | n, _, _, _, _, _, h⟩ := ih
    · cases h
    simp [audit, evalIRStmt] at h
  | jump _ hb steps ht htb _ ih =>
    obtain ⟨_ | n, _, _, _, live, c, h⟩ := ih
    · cases h
    obtain ⟨_, _, _, body, ev, term⟩ := block_parts hb h
    obtain ⟨_, ev'⟩ := steps.toEval
    obtain ⟨rfl, rfl⟩ := same_body ev ev'
    simp only [ht, htb, Option.bind_some] at term
    refine ⟨_, _, _, _, ?_, body_clear geom live c body steps, term⟩
    simpa only [LowerProofs.bindBlockParams, LowerProofs.bindParallelVals_stackPtr, steps.stackPtr_eq] using live

/-- Only bytes of reached spill slots can be private. Reachability uses no assumptions
    about the input's private-region annotation. -/
private def hidden (p : Program) (x : Input) (ec : FuncCert) (hs : List FuncCert) (a : Ptr) : Prop :=
  backendPrivate a ∧ ∃ region f fc d saved loc ir env,
    Reach p ec hs {x with privateRegion := region} f fc d saved loc ir env ∧
    fcTotal fc ≤ ir.stackPtr.toNat ∧ inFrameSpill ir.stackPtr (fcBase fc) (fcTotal fc) a

def check (p : Program) (layout : FrameLayoutCert) (ec : FuncCert) (hs : List FuncCert)
    (fuel : Nat) (x : Input) : Bool :=
  x.initStackSp == sbpfInitStackSp && x.ptr == ACC_MEM_LO &&
    checkFrameLayout layout p && checkCertFrames layout ec hs &&
    ((List.range p.rodata.size).all fun k => x.initMem (x.rodataBase + UInt64.ofNat k) == rodataByte p.rodata k) &&
    (root p x ec hs fuel).isSome

private theorem check_sound {p layout ec hs fuel x} (h : check p layout ec hs fuel x = true)
    (priv : x.privateRegion = hidden p x ec hs) :
    RuntimeAdmissibility p ec hs x := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    Option.isSome_iff_exists] at h
  obtain ⟨⟨⟨⟨⟨sp, ptr⟩, frame⟩, certs⟩, mirror⟩, out, checked⟩ := h
  obtain ⟨depth, size, _⟩ := checkFrameLayout_parts frame
  have b := sbpfInitStackSp_frame_bounds size depth
  rw [← sp] at b
  have ecSize : fcTotal ec ≤ layout.maxFrameBytes := by
    simp only [checkCertFrames, Bool.and_eq_true, decide_eq_true_eq] at certs
    exact certs.1
  have hmin : 4096 ≤ x.initStackSp.toNat := sp ▸ (by decide : 4096 ≤ sbpfInitStackSp.toNat)
  have geom : Below x hs := by
    intro d hd
    have nw : x.initStackSp.toNat + 4096 * LeanSVM.Compiler.maxCallDepth < 2^64 := by
      rw [sp]
      decide
    exact laterSpills_ge_caller size certs nw (by rw [sp]) hd
  have frames : FrameSafe p ec hs x := by
    intro f fc d saved loc ir env hr
    obtain ⟨nw, lo, hi, back, sep⟩ := reach_frame_disjoint frame certs b.1 b.2 hr
    refine ⟨reach_stackPtr hr, Nat.lt_of_le_of_lt (reach_depth_bound frame hr) (Nat.lt_of_lt_of_le depth (Nat.sub_le _ _)), nw, lo, hi, ?_, sep⟩
    intro a ha
    rw [priv]
    exact ⟨back a ha, _, _, _, _, _, _, _, _, hr, by omega, ha⟩
  refine ⟨sp ▸ sbpfInitStackSp_geometry.2.2, by omega, by omega, hmin, ptr ▸ Nat.le_refl _,
    fun a ha hp => backendPrivate_account_visible a ha (show hidden p x ec hs a from priv ▸ hp).1,
    mirror, frames, ?_, ?_⟩
  · intro f fc d saved D s ss ir env hr
    obtain ⟨_ | n, _, _, _, live, c, ok⟩ := reachable geom checked hr
    · cases ok
    have sub := ReachD.dirty_subset_private
      (fun _ _ _ _ _ _ _ hr' => (frames _ _ _ _ _ _ _ hr').2.2.2.2.2.1) hr
    rw [priv] at sub
    apply safe (p := p) live c (fun a ha => (sub a ha).1)
    unfold audit at ok
    split at ok
    · assumption
    · cases ok
  · intro f fc d saved dst sym args ss D ir env hr
    obtain ⟨_ | n, _, _, _, live, _, ok⟩ := reachable geom checked hr
    · cases ok
    simp only [audit, access, touched, List.all_nil, Bool.and_self, ↓reduceIte, evalIRStmt] at ok
    split at ok
    · rename_i guard
      intro act sub
      have base := RuntimeHostSafety.syscall_spillFrame (priv := x.privateRegion) (dst := dst) (env := env) act sub fun _ _ =>
        ReplaySyscall.argsSafe (fun a h => live a ((Bool.and_eq_true _ _).mp h).1) guard
      refine ⟨base.1, fun mem rv mem' env' hm => ?_, base.2.2⟩
      exact RuntimeHostSafety.syscall_spillFrame_at (priv := fun a => x.privateRegion a ∨ cellOf p a)
        (fun a h => Or.inl (sub a h)) (fun a h => h.imp (fun h => sub a (act a h)) id) mem rv mem' env' hm
        (ReplaySyscall.argsSafe (fun a h bad => let h' := (Bool.and_eq_true _ _).mp h
          bad.elim (live a h'.1) (not_cell h'.2)) guard)
    · cases ok

/-- A successful result is a checked run of the extracted source plus a check of every
    optimized IR memory access on the same input. -/
def replay (elf : ByteArray) (ctx : LowerCtx) (p : Program) (oc : OptProgramCert)
    (layout : FrameLayoutCert) (ec : FuncCert) (hs : List FuncCert) (size fuel : Nat)
    (x : Input) : Option Output :=
  (ReplayInput.replay ctx layout size fuel x).filter fun _ =>
    let insns := certifiedInsns p ec hs
    checkElfImage elf insns p.rodata && decide (labelsOf insns).Nodup && x.rodataBase == elfRodataBase p.rodata &&
      validateOptProgram ctx.target p oc && validateMachineProgram p ec hs && check p layout ec hs fuel x

/-- Per-input refinement to the exact certified instruction array, without a load, host,
    source termination or spill safety premise. -/
theorem replay_sound {elf ctx p oc layout ec hs size fuel x y}
    (h : replay elf ctx p oc layout ec hs size fuel x = some y) :
    CertifiedImage elf (certifiedInsns p ec hs) p.rodata ∧
    MonoHalts ctx.source ctx.rodata x y ∧ ∃ z, MachineHalts (certifiedInsns p ec hs) p.rodata x z ∧
      y.retCode = z.retCode ∧ observeHost y.finalHost = observeHost z.finalHost ∧
      ∀ a : Ptr, ACC_MEM_LO.toNat ≤ a.toNat → y.finalMem a = z.finalMem a := by
  simp only [replay, Option.filter_eq_some_iff, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨src, ⟨⟨⟨⟨⟨hi, _⟩, _⟩, ho⟩, hm⟩, checked⟩⟩ := h
  have image := checkElfImage_sound _ _ _ hi
  let x' := {x with privateRegion := hidden p x ec hs}
  have adm := check_sound (p := p) (layout := layout) (ec := ec) (hs := hs) (x := x') (fuel := fuel) checked rfl
  obtain ⟨mono, z, hir, rc, host, mem⟩ := ReplayInput.replay_sound src ho
  obtain ⟨w, halt, eq⟩ := validateMachineProgram_sound p ec hs x' z hm (machineAdmissible_of_runtime adm) hir
  exact ⟨image, mono, w, halt,
    rc.trans eq.1, host.trans (congrArg observeHost eq.2.1),
    fun a ha => (mem a ha).trans (eq.2.2 a (adm.account_visible a ha))⟩

-- A sibling dirties an eight-byte slot. The next helper delegates initialization
-- of that slot to a callee. A partial write cannot justify reading all eight bytes.
#guard
  let accepts := fun p => check p calleeInitFrameCert calleeInitEntryCert calleeInitHelperCerts 16
    (ReplayInput.ofBytes .empty)
  let narrow := calleeInitProg.helpers.modify 1 fun f =>
    {f with blocks := f.blocks.modify 0 fun b => {b with stmts := b.stmts.set! 1 (.store .b4 20 0 21)}}
  accepts calleeInitProg && !accepts {calleeInitProg with helpers := narrow}

end LeanSVM.Compiler.ReplaySpills
open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.ReplaySpills.")
