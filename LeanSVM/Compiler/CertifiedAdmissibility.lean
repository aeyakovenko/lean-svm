import LeanSVM.Compiler.CertifiedEndToEnd
import LeanSVM.Compiler.LowerStackAlloc
import LeanSVM.Compiler.LowerSyscallFraming
import LeanSVM.Compiler.CertificateSHA256

/-!
Steps 85–88. Source extraction is connected by an operational simulation obligation,
never by trusting an extractor flag. Runtime obligations concern only IR reachability,
frame geometry, memory accesses and host contracts. They contain no machine runs.

The ELF bridge binds complete bytes, their pure SHA-256 digest, and assembled text.
The remaining execution TCB is the Agave sBPF loader and hardware/interpreter execution
matching `ProgramMachine` instruction semantics, including syscall semantics and initial
memory placement. This module does not prove Agave's implementation. A digest is an
identifier, not an injectivity assumption: loaded bytes must equal the certified bytes.
Lean's kernel and the standard axioms are the proof TCB. Source simulation and runtime
contracts remain explicit proof obligations for each program. Internal stack cursors are
compared exactly here, so static allocation clients must justify that stronger policy.
-/

namespace LeanSVM.Compiler.CertifiedAdmissibility

open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LowerObservation LowerSource LowerSemantics EntrypointSemantics
open ProgramRefinement ProgramMachine ProgramEndToEnd ProgramBlockRefinement
open ProgramCallRefinement LowerProofs CompileProofs Proofs CertifiedEmission
open LowerScratchObs CertifiedElf

/-- Runtime output observations with only the internal allocation cursor normalized. -/
def CursorOutputRep (x : Input) (machine : Output) (code : UInt64) (post : SvmState) : Prop :=
  CursorObsEq x ⟨code, post.mem, post.toMeta⟩ machine

/-- Checked cursor-aware lowering reaches the machine with the actual runtime return code,
all non-cursor host effects, and every byte outside the declared private region preserved. -/
theorem validated_stackAlloc_runtime_observations
    {t : LowerEvidence} {f : Entrypoint} {raw opt : Program} {oc : OptimizeProofs.OptProgramCert}
    {ec : FuncCert} {hs : List FuncCert} {x : Input} {s post : SvmState} {code : UInt64}
    {spillPriv : Input → Ptr → Prop}
    (hsource : SourceCorrespondence f t.monoProg t.rodata)
    (hlower : CertifiedEndToEnd.LowerEvidence.CursorRefinementConditions t raw x)
    (hopt : OptimizeProofs.validateOptProgram raw opt oc = true)
    (hmac : validateMachineProgram opt ec hs = true)
    (hadm : MachineAdmissible opt ec hs { x with privateRegion := spillPriv x })
    (hspill : ∀ a, spillPriv x a → x.privateRegion a)
    (hi : InputRep x s) (hr : SolanaM.runEntry (f x.ptr) s = (code, post)) :
    ∃ machine, MachineHalts (certifiedInsns opt ec hs) opt.rodata x machine ∧
      CursorOutputRep x machine code post := by
  obtain ⟨source, hs, hrep⟩ := hsource x s hi code post hr
  obtain ⟨machine, hm, ho⟩ := CertifiedEndToEnd.validated_stackAlloc_refines_machine
    hlower hopt hmac hadm hs
  have hsourceObs : ObsEq x ⟨code, post.mem, post.toMeta⟩ source :=
    ⟨hrep.1.symm, hrep.2.1.symm, MemAgreeOutside.symm hrep.2.2⟩
  refine ⟨machine, hm, hsourceObs.cursor.trans ?_⟩
  refine ⟨ho.1, ho.2.1, ?_⟩
  intro a ha
  exact ho.2.2 a (fun h => h.elim (fun hf => hf) (fun hp => ha (hspill a hp)))

/-- A deterministic pair-return model can be reused across source wrappers and dispatchers.
The Mono premise is about actual execution, with exact memory and host observations.
In particular its return code is already normalized by `runEntry`.
-/
theorem sourceCorrespondence_of_runEntry
    {f : Entrypoint} {m : MonoProgram} {ro : MonoRodata}
    (model : Ptr → SvmState → UInt64 × SvmState)
    (hlean : ∀ ptr s, SolanaM.runEntry (f ptr) s = model ptr s)
    (hmono : ∀ x, let result := model x.ptr (SvmState.ofMemMeta x.initMem x.hostState)
      MonoHalts m ro x ⟨result.1, result.2.mem, result.2.toMeta⟩) :
    SourceCorrespondence f m ro := by
  intro x s hi rc post hr
  have he : SvmState.ofMemMeta x.initMem x.hostState = s := by
    rw [hi.1, hi.2.2, SvmState.ofMemMeta_toMeta]
  have hm := hmono x
  rw [he, ← hlean, hr] at hm
  exact ⟨_, hm, OutputRep.of_exact rfl rfl rfl⟩

/-- Observational version: a source simulation may hide its declared private bytes.
It suffices to simulate the canonical runtime snapshot, rather than every representation
and every equation naming a returned pair. The simulator itself remains a proof premise.
-/
theorem sourceCorrespondence_of_runEntry_refines
    {f : Entrypoint} {m : MonoProgram} {ro : MonoRodata}
    (model : Ptr → SvmState → UInt64 × SvmState)
    (hlean : ∀ ptr s, SolanaM.runEntry (f ptr) s = model ptr s)
    (hmono : ∀ x, let result := model x.ptr (SvmState.ofMemMeta x.initMem x.hostState)
      ∃ y, MonoHalts m ro x y ∧ ObsEq x ⟨result.1, result.2.mem, result.2.toMeta⟩ y) :
    SourceCorrespondence f m ro := by
  intro x s hi rc post hr
  have he : SvmState.ofMemMeta x.initMem x.hostState = s := by
    rw [hi.1, hi.2.2, SvmState.ofMemMeta_toMeta]
  obtain ⟨y, hy, ho⟩ := hmono x
  rw [he, ← hlean, hr] at ho
  exact ⟨y, hy, (OutputRep.of_exact rfl rfl rfl).transport ho⟩

/-- Compose independently modeled handler results through an opcode guard.
Applying this theorem repeatedly handles nested opcode dispatchers.
-/
theorem runEntry_dispatch (test : Ptr → Bool) (f g : Entrypoint)
    (left right : Ptr → SvmState → UInt64 × SvmState)
    (hl : ∀ p s, SolanaM.runEntry (f p) s = left p s)
    (hr : ∀ p s, SolanaM.runEntry (g p) s = right p s) (p : Ptr) (s : SvmState) :
    SolanaM.runEntry (if test p then f p else g p) s = if test p then left p s else right p s := by
  cases h : test p
  · simpa only [h, Bool.false_eq_true, ↓reduceIte] using hr p s
  · simpa only [h, ↓reduceIte] using hl p s

/-- Replace a wrapper by an extensionally equal `runEntry`, including nested opcode tests. -/
theorem sourceCorrespondence_congr {f g : Entrypoint} {m : MonoProgram} {ro : MonoRodata}
    (h : ∀ ptr s, SolanaM.runEntry (f ptr) s = SolanaM.runEntry (g ptr) s)
    (hg : SourceCorrespondence g m ro) : SourceCorrespondence f m ro := by
  intro x s hi rc post hr
  exact hg x s hi rc post ((h x.ptr s).symm.trans hr)

/-- A location in the IR evaluator. Statement suffixes retain their originating frame. -/
inductive Location where
  | block (bid : BlockId)
  | stmts (ss : List Stmt)

/-- Operational reachability, independent of fuel and all machine safety conclusions.
Call returns and block jumps use precisely the production IR evaluators.
-/
inductive Reach (p : Program) (ec : FuncCert) (hs : List FuncCert) (x : Input) :
    Func → FuncCert → Nat → List (UInt64 × Nat × Nat) → Location → IRState → Host → Prop where
  | entry : Reach p ec hs x p.entry ec 0 [] (.block 0)
      (initFuncIRState p.entry [x.ptr] x.initMem x.initStackSp x.rodataBase p.rodata) x.hostState
  | body {f fc d saved bid ir env b} :
      Reach p ec hs x f fc d saved (.block bid) ir env →
      findBlock? f.blocks.toList bid = some b →
      Reach p ec hs x f fc d saved (.stmts b.stmts.toList) ir env
  | plain {f fc d saved s ss ir env ir'} :
      Reach p ec hs x f fc d saved (.stmts (s :: ss)) ir env →
      evalIRStmt s ir = some ir' → Reach p ec hs x f fc d saved (.stmts ss) ir' env
  | syscall {f fc d saved dst sym args ss ir env rv mem' env'} :
      Reach p ec hs x f fc d saved (.stmts (.syscall dst sym args :: ss)) ir env →
      solanaSyscallSem.call sym (evalCallArgs ir args) ir.mem env = some (rv, mem', env') →
      Reach p ec hs x f fc d saved (.stmts ss) (retState ir dst rv mem') env'
  | callee {f fc d saved dst name args ss ir env hf hc} :
      Reach p ec hs x f fc d saved (.stmts (.call dst name args :: ss)) ir env →
      findHelper? p.helpers.toList name = some hf → args.size = hf.params.size →
      hc ∈ hs → hc.func.name = hf.name →
      Reach p ec hs x hf hc (d + 1) ((ir.stackPtr, fcBase fc, fcTotal fc) :: saved) (.block 0)
        (initFuncIRState hf (args.toList.map ir.vregs) ir.mem (ir.stackPtr + 4096)
          ir.rodataBase ir.rodataBytes) env
  | resume {f fc d saved dst name args ss ir env hf fuel rv mem' env'} :
      Reach p ec hs x f fc d saved (.stmts (.call dst name args :: ss)) ir env →
      findHelper? p.helpers.toList name = some hf → args.size = hf.params.size →
      evalIRProgBlocks p solanaSyscallSem hf fuel 0
        (initFuncIRState hf (args.toList.map ir.vregs) ir.mem (ir.stackPtr + 4096)
          ir.rodataBase ir.rodataBytes) env = .halted rv mem' env' →
      Reach p ec hs x f fc d saved (.stmts ss) (retState ir dst rv mem') env'
  | jump {f fc d saved bid ir env b fuel ir' env' tgt args tb} :
      Reach p ec hs x f fc d saved (.block bid) ir env →
      findBlock? f.blocks.toList bid = some b →
      evalIRProgBlocks.evalIRProgStmts p solanaSyscallSem fuel b.stmts.toList ir env = some (ir', env') →
      evalIRTerm b.term ir' = .jump tgt args →
      findBlock? f.blocks.toList tgt = some tb → args.size = tb.params.size →
      Reach p ec hs x f fc d saved (.block tgt) (bindBlockParams tb.params args ir') env'

/-- Post-call dirty region after a halted helper call: preserves active/saved slots (when already dirty)
    and deeper callee spills, while clearing any non-active caller-frame bytes written by the callee. -/
def callNextDirty (p : Program) (hs : List FuncCert) (x : Input) (fc : FuncCert) (d : Nat)
    (saved : List (UInt64 × Nat × Nat)) (D : Ptr → Prop) (ir : IRState) (env : Host)
    (hf : Func) (args : Array VReg) (fuel : Nat) (a : Ptr) : Prop :=
  evalIRBlocksDirty p hs x hf fuel (d + 1) 0
    (initFuncIRState hf (args.toList.map ir.vregs) ir.mem (ir.stackPtr + 4096)
      ir.rodataBase ir.rodataBytes) env (fun b => D b ∨ LaterSpills x hs d b) a ∨
  (D a ∧ ActiveAndSaved fc ir.stackPtr saved a) ∨
  LaterSpills x hs d a

private theorem callNextDirty_sub {p hs x fc d saved D ir env hf args fuel a}
    (h : callNextDirty p hs x fc d saved D ir env hf args fuel a) :
    D a ∨ LaterSpills x hs d a := by
  rcases h with hB | ⟨hD, _⟩ | hL
  · rcases evalIRBlocksDirty_sub hB with h0 | hL'
    · exact h0
    · exact Or.inr (LaterSpills_mono (Nat.le_succ d) hL')
  · exact Or.inl hD
  · exact Or.inr hL

private theorem callNextDirty_active {p hs x fc d saved D ir env hf args fuel dst rv mem'}
    (hAct : ∀ a, ActiveAndSaved fc ir.stackPtr saved a → D a) :
    ∀ a, ActiveAndSaved fc (retState ir dst rv mem').stackPtr saved a →
      callNextDirty p hs x fc d saved D ir env hf args fuel a := by
  have hSp : (retState ir dst rv mem').stackPtr = ir.stackPtr := by
    cases dst
    all_goals rfl
  intro a ha
  rw [hSp] at ha
  exact Or.inr (Or.inl ⟨hAct a ha, ha⟩)

/-- Operational block-body statement execution tracking dirty private bytes `D`. -/
inductive StmtStepsD (p : Program) (hs : List FuncCert) (x : Input)
    (fc : FuncCert) (d : Nat) (saved : List (UInt64 × Nat × Nat)) :
    (Ptr → Prop) → List Stmt → IRState → Host → (Ptr → Prop) → IRState → Host → Prop where
  | nil {D ir env} :
      StmtStepsD p hs x fc d saved D [] ir env D ir env
  | plain {D s ss ir ir' env D'' ir'' env''} :
      evalIRStmt s ir = some ir' →
      StmtStepsD p hs x fc d saved (stmtNextDirty D ir s) ss ir' env D'' ir'' env'' →
      StmtStepsD p hs x fc d saved D (s :: ss) ir env D'' ir'' env''
  | syscall {D dst sym args ss ir env rv mem' env' D'' ir'' env''} :
      solanaSyscallSem.call sym (evalCallArgs ir args) ir.mem env = some (rv, mem', env') →
      StmtStepsD p hs x fc d saved (stmtNextDirty D ir (.syscall dst sym args)) ss
        (retState ir dst rv mem') env' D'' ir'' env'' →
      StmtStepsD p hs x fc d saved D (.syscall dst sym args :: ss) ir env D'' ir'' env''
  | resume {D dst name args ss ir env hf fuel rv mem' env' D'' ir'' env''} :
      findHelper? p.helpers.toList name = some hf → args.size = hf.params.size →
      evalIRProgBlocks p solanaSyscallSem hf fuel 0
        (initFuncIRState hf (args.toList.map ir.vregs) ir.mem (ir.stackPtr + 4096)
          ir.rodataBase ir.rodataBytes) env = .halted rv mem' env' →
      StmtStepsD p hs x fc d saved (callNextDirty p hs x fc d saved D ir env hf args fuel) ss
        (retState ir dst rv mem') env' D'' ir'' env'' →
      StmtStepsD p hs x fc d saved D (.call dst name args :: ss) ir env D'' ir'' env''

private theorem retState_stackPtr (ir : IRState) (d : Option VReg) (rv : UInt64) (m : Mem) :
    (retState ir d rv m).stackPtr = ir.stackPtr := by
  cases d
  all_goals rfl

theorem StmtStepsD.toEval {p hs x fc d saved D ss ir env D' ir' env'}
    (h : StmtStepsD p hs x fc d saved D ss ir env D' ir' env') :
    ∃ fuel, evalIRProgBlocks.evalIRProgStmts p solanaSyscallSem fuel ss ir env = some (ir', env') := by
  induction h with
  | nil => exact ⟨0, evalIRProgStmts_nil p solanaSyscallSem 0 _ _⟩
  | @plain D s ss ir ir' env _ _ _ he _ ih =>
    obtain ⟨f, hf⟩ := ih
    have hp : LowerIRBridge.isPlainStmt s = true := by
      cases s with
      | syscall _ _ _ | call _ _ _ => simp [evalIRStmt] at he
      | _ => rfl
    exact ⟨f, by rw [LowerIRBridge.stmts_plain_eq p f s ss ir env hp, he]
                 exact hf⟩
  | syscall hc _ ih =>
    obtain ⟨f, hf⟩ := ih
    exact ⟨f, by rw [evalIRProgStmts_cons_eq]
                 simp only [hc]
                 exact hf⟩
  | @resume D dst name args ss ir env hf fuel rv mem' env' _ _ _ hFind hSz hCall _ ih =>
    obtain ⟨fRest, hRest⟩ := ih
    let F := max fuel fRest
    have hCM := (CompileProofs.evalIRProgBlocks_fuel_mono p solanaSyscallSem fuel F
      (Nat.le_max_left ..)).1 _ _ _ _ _ _ _ hCall
    have hRM := (CompileProofs.evalIRProgBlocks_fuel_mono p solanaSyscallSem fRest F
      (Nat.le_max_right ..)).2 _ _ _ _ _ hRest
    refine ⟨F, ?_⟩
    rw [evalIRProgStmts_cons_eq]
    simp only [hFind, hSz, beq_self_eq_true, ↓reduceIte, hCM]
    exact hRM

theorem StmtStepsD.stackPtr_eq {p hs x fc d saved D ss ir env D' ir' env'}
    (h : StmtStepsD p hs x fc d saved D ss ir env D' ir' env') : ir'.stackPtr = ir.stackPtr := by
  induction h with
  | nil => rfl
  | plain he _ ih => exact ih.trans (evalIRStmt_sp _ _ _ he)
  | syscall _ _ ih | resume _ _ _ _ ih => exact ih.trans (retState_stackPtr _ _ _ _)

/-- Dirty-byte-indexed operational reachability along IR execution. -/
inductive ReachD (p : Program) (ec : FuncCert) (hs : List FuncCert) (x : Input) :
    Func → FuncCert → Nat → List (UInt64 × Nat × Nat) → (Ptr → Prop) →
      Location → IRState → Host → Prop where
  | entry :
      ReachD p ec hs x p.entry ec 0 [] (ActiveAndSaved ec x.initStackSp []) (.block 0)
        (initFuncIRState p.entry [x.ptr] x.initMem x.initStackSp x.rodataBase p.rodata) x.hostState
  | body {f fc d saved D bid ir env b} :
      ReachD p ec hs x f fc d saved D (.block bid) ir env →
      findBlock? f.blocks.toList bid = some b →
      ReachD p ec hs x f fc d saved D (.stmts b.stmts.toList) ir env
  | plain {f fc d saved D s ss ir env ir'} :
      ReachD p ec hs x f fc d saved D (.stmts (s :: ss)) ir env →
      evalIRStmt s ir = some ir' →
      ReachD p ec hs x f fc d saved (stmtNextDirty D ir s) (.stmts ss) ir' env
  | syscall {f fc d saved D dst sym args ss ir env rv mem' env'} :
      ReachD p ec hs x f fc d saved D (.stmts (.syscall dst sym args :: ss)) ir env →
      solanaSyscallSem.call sym (evalCallArgs ir args) ir.mem env = some (rv, mem', env') →
      ReachD p ec hs x f fc d saved (stmtNextDirty D ir (.syscall dst sym args)) (.stmts ss)
        (retState ir dst rv mem') env'
  | callee {f fc d saved D dst name args ss ir env hf hc} :
      ReachD p ec hs x f fc d saved D (.stmts (.call dst name args :: ss)) ir env →
      findHelper? p.helpers.toList name = some hf → args.size = hf.params.size →
      hc ∈ hs → hc.func.name = hf.name →
      ReachD p ec hs x hf hc (d + 1) ((ir.stackPtr, fcBase fc, fcTotal fc) :: saved)
        (fun a => D a ∨ inFrameSpill (ir.stackPtr + 4096) (fcBase hc) (fcTotal hc) a)
        (.block 0)
        (initFuncIRState hf (args.toList.map ir.vregs) ir.mem (ir.stackPtr + 4096)
          ir.rodataBase ir.rodataBytes) env
  | resume {f fc d saved D dst name args ss ir env hf fuel rv mem' env'} :
      ReachD p ec hs x f fc d saved D (.stmts (.call dst name args :: ss)) ir env →
      findHelper? p.helpers.toList name = some hf → args.size = hf.params.size →
      evalIRProgBlocks p solanaSyscallSem hf fuel 0
        (initFuncIRState hf (args.toList.map ir.vregs) ir.mem (ir.stackPtr + 4096)
          ir.rodataBase ir.rodataBytes) env = .halted rv mem' env' →
      ReachD p ec hs x f fc d saved (callNextDirty p hs x fc d saved D ir env hf args fuel)
        (.stmts ss) (retState ir dst rv mem') env'
  | jump {f fc d saved D0 bid ir env b D' ir' env' tgt args tb} :
      ReachD p ec hs x f fc d saved D0 (.block bid) ir env →
      findBlock? f.blocks.toList bid = some b →
      StmtStepsD p hs x fc d saved D0 b.stmts.toList ir env D' ir' env' →
      evalIRTerm b.term ir' = .jump tgt args →
      findBlock? f.blocks.toList tgt = some tb → args.size = tb.params.size →
      ReachD p ec hs x f fc d saved D' (.block tgt) (LowerProofs.bindBlockParams tb.params args ir') env'

theorem ReachD.toReach {p ec hs x f fc d saved D loc ir env}
    (hr : ReachD p ec hs x f fc d saved D loc ir env) :
    Reach p ec hs x f fc d saved loc ir env := by
  induction hr with
  | entry => exact .entry
  | body _ hb ih => exact .body ih hb
  | plain _ he ih => exact .plain ih he
  | syscall _ hc ih => exact .syscall ih hc
  | callee _ hFind hSz hMem hName ih => exact .callee ih hFind hSz hMem hName
  | resume _ hFind hSz hCall ih => exact .resume ih hFind hSz hCall
  | jump _ hb hSteps ht htb hSz ih =>
    obtain ⟨fuel, hEv⟩ := hSteps.toEval
    exact .jump ih hb hEv ht htb hSz

private theorem stmtStepsD_dirty_subset {p hs x fc d saved D ss ir env D' ir' env'}
    (h : StmtStepsD p hs x fc d saved D ss ir env D' ir' env')
    (hD : ∀ a, D a → x.privateRegion a) : ∀ a, D' a → x.privateRegion a := by
  induction h with
  | nil => exact hD
  | @plain D s _ ir _ _ _ _ _ _ _ ih => exact ih (fun a ha => hD a (stmtNextDirty_sub D ir s ha))
  | @syscall D dst sym args _ ir _ _ _ _ _ _ _ _ _ ih =>
    exact ih (fun a ha => hD a (stmtNextDirty_sub D ir (.syscall dst sym args) ha))
  | resume _ _ _ _ ih => exact ih (fun a ha => (callNextDirty_sub ha).elim (hD a) (·.1))

theorem ReachD.dirty_subset_private {p ec hs x}
    (hFSub : ∀ f fc d saved loc ir env, Reach p ec hs x f fc d saved loc ir env →
      ∀ a, inFrameSpill ir.stackPtr (fcBase fc) (fcTotal fc) a → x.privateRegion a) :
    ∀ {f fc d saved D loc ir env},
      ReachD p ec hs x f fc d saved D loc ir env → ∀ a, D a → x.privateRegion a := by
  intro f fc d saved D loc ir env hr
  induction hr with
  | entry =>
    intro a ha
    have hSp : (initFuncIRState p.entry [x.ptr] x.initMem x.initStackSp x.rodataBase p.rodata).stackPtr =
        x.initStackSp := by
      simp only [initFuncIRState, bindParallelVals_stackPtr]
    rcases ha with hAct | ⟨_, hm, _⟩
    · rw [← hSp] at hAct
      exact hFSub _ _ _ _ _ _ _ .entry a hAct
    · cases hm
  | body _ _ ih => exact ih
  | @plain _ _ _ _ D s _ ir _ _ _ _ ih => exact fun a ha => ih a (stmtNextDirty_sub D ir s ha)
  | @syscall _ _ _ _ D dst sym args _ ir _ _ _ _ _ _ ih =>
    exact fun a ha => ih a (stmtNextDirty_sub D ir (.syscall dst sym args) ha)
  | callee hrPre hFind hSz hMem hName ih =>
    intro a ha
    have hrCal : Reach p ec hs x _ _ _ _ (.block 0) _ _ :=
      Reach.callee hrPre.toReach hFind hSz hMem hName
    rcases ha with hD | hCur
    · exact ih a hD
    · exact hFSub _ _ _ _ _ _ _ hrCal a (by simpa only [initFuncIRState, bindParallelVals_stackPtr] using hCur)
  | resume _ _ _ _ ih => exact fun a ha => (callNextDirty_sub ha).elim (ih a) (·.1)
  | jump _ _ hSteps _ _ _ ih => exact stmtStepsD_dirty_subset hSteps ih

/-- Auditable runtime conditions. Stack room includes the entry's complete backend frame.
Each reached invocation separately checks depth, nonwrapping addresses and saved spills.
Host contracts are `SpillFrame`, including exact host agreement, as required by the
clock, CPI, PDA and hashing framing lemmas. No universal host-read assumption is inferred
from buffer geometry alone. Account addresses are never private.
-/
structure RuntimeAdmissibility (p : Program) (ec : FuncCert) (hs : List FuncCert) (x : Input) : Prop where
  aligned : x.initStackSp.toNat % 8 = 0
  stack_lo : STACK_MEM_LO.toNat + fcTotal ec ≤ x.initStackSp.toNat
  stack_hi : x.initStackSp.toNat ≤ STACK_MEM_HI.toNat
  stack_min : 4096 ≤ x.initStackSp.toNat
  account_lo : ACC_MEM_LO.toNat ≤ x.ptr.toNat
  account_visible : ∀ a, ACC_MEM_LO.toNat ≤ a.toNat → ¬ x.privateRegion a
  rodata : RodataMirror x.initMem x.rodataBase p.rodata
  frame : ∀ f fc d saved loc ir env, Reach p ec hs x f fc d saved loc ir env →
    ir.stackPtr = x.initStackSp + 4096 * UInt64.ofNat d ∧
    d < maxCallDepth ∧ x.initStackSp.toNat + 4096 * d < 2 ^ 64 ∧
    STACK_MEM_LO.toNat + fcTotal fc ≤ ir.stackPtr.toNat ∧
    ir.stackPtr.toNat ≤ STACK_MEM_HI.toNat ∧
    (∀ a, inFrameSpill ir.stackPtr (fcBase fc) (fcTotal fc) a → x.privateRegion a) ∧
    (∀ fr ∈ saved, ∀ a, inFrameSpill ir.stackPtr (fcBase fc) (fcTotal fc) a →
      ¬ inFrameSpill fr.1 fr.2.1 fr.2.2 a)
  access : ∀ f fc d saved D s ss ir env,
    ReachD p ec hs x f fc d saved D (.stmts (s :: ss)) ir env →
    stmtAccessSafe (ActiveAndSaved fc ir.stackPtr saved) D ir s
  host : ∀ f fc d saved dst sym args ss D ir env,
    ReachD p ec hs x f fc d saved D (.stmts (.syscall dst sym args :: ss)) ir env →
    (∀ a, ActiveAndSaved fc ir.stackPtr saved a → D a) →
    (∀ a, D a → x.privateRegion a) →
    (∀ a, ActiveAndSaved fc ir.stackPtr saved a → stmtNextDirty D ir (.syscall dst sym args) a) ∧
    ∀ mem rv mem' env', MemAgreeOutside D ir.mem mem →
      SpillFrame (stmtNextDirty D ir (.syscall dst sym args)) (ActiveAndSaved fc ir.stackPtr saved)
        (fun m => solanaSyscallSem.call sym (evalCallArgs ir args) m env) ir.mem mem rv mem' env'

private theorem reach_saved_subset_private {p ec hs x}
    (hFSub : ∀ f fc d saved loc ir env, Reach p ec hs x f fc d saved loc ir env →
      ∀ a, inFrameSpill ir.stackPtr (fcBase fc) (fcTotal fc) a → x.privateRegion a) :
    ∀ {f fc d saved loc ir env}, Reach p ec hs x f fc d saved loc ir env →
      ∀ fr ∈ saved, ∀ a, inFrameSpill fr.1 fr.2.1 fr.2.2 a → x.privateRegion a
  | _, _, _, _, _, _, _, .entry => fun _ hm => nomatch hm
  | _, _, _, _, _, _, _, .body hr _ => reach_saved_subset_private hFSub hr
  | _, _, _, _, _, _, _, .plain hr _ => reach_saved_subset_private hFSub hr
  | _, _, _, _, _, _, _, .syscall hr _ => reach_saved_subset_private hFSub hr
  | _, _, _, _, _, _, _, .callee hr _ _ _ _ => fun fr hm => by
      rcases List.mem_cons.mp hm with rfl | ht
      · exact hFSub _ _ _ _ _ _ _ hr
      · exact reach_saved_subset_private hFSub hr fr ht
  | _, _, _, _, _, _, _, .resume hr _ _ _ => reach_saved_subset_private hFSub hr
  | _, _, _, _, _, _, _, .jump hr _ _ _ _ _ => reach_saved_subset_private hFSub hr

/-- Lift global `Reach`-based frame, access, and syscall-absence facts to `RuntimeAdmissibility`. -/
theorem RuntimeAdmissibility.ofGlobal {p : Program} {ec : FuncCert} {hs : List FuncCert} {x : Input}
    (hAligned : x.initStackSp.toNat % 8 = 0)
    (hStackLo : STACK_MEM_LO.toNat + fcTotal ec ≤ x.initStackSp.toNat)
    (hStackHi : x.initStackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hStackMin : 4096 ≤ x.initStackSp.toNat)
    (hAccLo : ACC_MEM_LO.toNat ≤ x.ptr.toNat)
    (hAccVis : ∀ a, ACC_MEM_LO.toNat ≤ a.toNat → ¬ x.privateRegion a)
    (hRo : RodataMirror x.initMem x.rodataBase p.rodata)
    (hFrame : ∀ f fc d saved loc ir env, Reach p ec hs x f fc d saved loc ir env →
      ir.stackPtr = x.initStackSp + 4096 * UInt64.ofNat d ∧
      d < maxCallDepth ∧ x.initStackSp.toNat + 4096 * d < 2 ^ 64 ∧
      STACK_MEM_LO.toNat + fcTotal fc ≤ ir.stackPtr.toNat ∧
      ir.stackPtr.toNat ≤ STACK_MEM_HI.toNat ∧
      (∀ a, inFrameSpill ir.stackPtr (fcBase fc) (fcTotal fc) a → x.privateRegion a) ∧
      (∀ fr ∈ saved, ∀ a, inFrameSpill ir.stackPtr (fcBase fc) (fcTotal fc) a →
        ¬ inFrameSpill fr.1 fr.2.1 fr.2.2 a))
    (hAccess : ∀ f fc d saved s ss ir env,
      Reach p ec hs x f fc d saved (.stmts (s :: ss)) ir env →
      stmtMemDisjointFromSpills x.privateRegion ir s)
    (hNoSys : ∀ f fc d saved dst sym args ss ir env,
      Reach p ec hs x f fc d saved (.stmts (.syscall dst sym args :: ss)) ir env → False) :
    RuntimeAdmissibility p ec hs x :=
  have hFSub : ∀ f fc d saved loc ir env, Reach p ec hs x f fc d saved loc ir env →
      ∀ a, inFrameSpill ir.stackPtr (fcBase fc) (fcTotal fc) a → x.privateRegion a :=
    fun f fc d saved loc ir env hr => (hFrame f fc d saved loc ir env hr).2.2.2.2.2.1
  { aligned := hAligned, stack_lo := hStackLo, stack_hi := hStackHi, stack_min := hStackMin,
    account_lo := hAccLo, account_visible := hAccVis, rodata := hRo, frame := hFrame,
    access := fun f fc d saved D s ss ir env hrD => by
      have hr := hrD.toReach
      have hAcc := hAccess f fc d saved s ss ir env hr
      by_cases hSt : stmtIsStore s = true
      · simp only [stmtAccessSafe, hSt, ↓reduceIte]
        exact stmt_disjoint_mono _ _ ir s
          (fun a ha => ha.elim (hFSub _ _ _ _ _ _ _ hr a)
            (fun ⟨fr, hm, hs⟩ => reach_saved_subset_private hFSub hr fr hm a hs)) hAcc
      · simp only [stmtAccessSafe, Bool.eq_false_iff.mpr hSt, Bool.false_eq_true, ↓reduceIte]
        exact stmt_disjoint_mono _ _ ir s (ReachD.dirty_subset_private hFSub hrD) hAcc,
    host := fun f fc d saved dst sym args ss D ir env hrD _ _ =>
      ⟨fun _ _ => False.elim (hNoSys f fc d saved dst sym args ss ir env hrD.toReach),
       fun _ _ _ _ _ => False.elim (hNoSys f fc d saved dst sym args ss ir env hrD.toReach)⟩ }

/-- Derive the recursive machine premises by induction on fuel and statement suffixes. -/
theorem machineAdmissible_of_runtime {p ec hs x} (h : RuntimeAdmissibility p ec hs x) :
    MachineAdmissible p ec hs x := by
  refine ⟨h.rodata, ?_⟩
  have hPrivAll : ∀ {f fc d saved D loc ir env},
      ReachD p ec hs x f fc d saved D loc ir env → ∀ a, D a → x.privateRegion a :=
    fun hr => ReachD.dirty_subset_private (fun _ _ _ _ _ _ _ hr0 =>
      (h.frame _ _ _ _ _ _ _ hr0).2.2.2.2.2.1) hr
  have blocks : ∀ fuel f fc d saved retD D bid ir env,
      ReachD p ec hs x f fc d saved D (.block bid) ir env →
      (∀ a, ActiveAndSaved fc ir.stackPtr saved a → D a) →
      (∀ a, (ActiveAndSaved fc ir.stackPtr saved a ∨ LaterSpills x hs d a) → retD a) →
      (∀ a, evalIRBlocksDirty p hs x f fuel d bid ir env D a → retD a) →
      BlocksAdmissible p hs x fuel f fc d saved retD D bid ir env := by
    intro fuel
    induction fuel with
    | zero => intros
              trivial
    | succ fuel ih =>
      intro f fc d saved retD D0 bid ir env hr hAct0 hExtra0 hRet0
      have hf := h.frame f fc d saved (.block bid) ir env hr.toReach
      refine ⟨⟨hf.1, hf.2.1, h.stack_min, hf.2.2.1, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2⟩,
        hAct0, hPrivAll hr, ?_⟩
      intro b hb
      have hTermRet0 : ∀ D1 st1 md1,
          evalIRStmtsDirtyWith (fun p hs x hf d' => evalIRBlocksDirty p hs x hf fuel d')
            p hs x fuel d b.stmts.toList ir env D0 = some (D1, st1, md1) →
          ∀ a, (match evalIRTerm b.term st1 with
            | .ret _ | .trap => D1 a
            | .jump tgt args =>
              match findBlock? f.blocks.toList tgt with
              | none => D1 a
              | some tb =>
                if args.size == tb.params.size then
                  evalIRBlocksDirty p hs x f fuel d tgt
                    (LowerProofs.bindBlockParams tb.params args st1) md1 D1 a
                else D1 a) → retD a := by
        intro D1 st1 md1 hStmts a ha
        apply hRet0 a
        dsimp only [evalIRBlocksDirty]
        simp only [hb, hStmts]
        cases hT : evalIRTerm b.term st1 with
        | ret _ | trap =>
          simp only [hT] at ha ⊢
          exact ha
        | jump tgt args =>
          simp only [hT] at ha ⊢
          cases hB : findBlock? f.blocks.toList tgt with
          | none =>
            simp only [hB] at ha ⊢
            exact ha
          | some tb =>
            by_cases hSz : args.size = tb.params.size
            · simp only [hB, hSz, beq_self_eq_true, ↓reduceIte] at ha ⊢
              exact ha
            · simp only [hB, hSz, beq_iff_eq, ↓reduceIte] at ha ⊢
              exact ha
      have statements : ∀ ss D st md,
          ReachD p ec hs x f fc d saved D (.stmts ss) st md →
          (∀ a, ActiveAndSaved fc st.stackPtr saved a → D a) →
          (∀ D' ir' env', StmtStepsD p hs x fc d saved D ss st md D' ir' env' →
            StmtStepsD p hs x fc d saved D0 b.stmts.toList ir env D' ir' env') →
          (∀ D1 st1 md1,
            evalIRStmtsDirtyWith (fun p hs x hf d' => evalIRBlocksDirty p hs x hf fuel d')
              p hs x fuel d ss st md D = some (D1, st1, md1) →
            ∀ a, (match evalIRTerm b.term st1 with
              | .ret _ | .trap => D1 a
              | .jump tgt args =>
                match findBlock? f.blocks.toList tgt with
                | none => D1 a
                | some tb =>
                  if args.size == tb.params.size then
                    evalIRBlocksDirty p hs x f fuel d tgt
                      (LowerProofs.bindBlockParams tb.params args st1) md1 D1 a
                  else D1 a) → retD a) →
          StatementsAdmissible p hs x fuel fc d saved
            (fun g gc retCal Dcal st' md' => BlocksAdmissible p hs x fuel g gc (d + 1)
              ((ir.stackPtr, fcBase fc, fcTotal fc) :: saved) retCal Dcal 0 st' md')
            (fun D' ir' env' =>
              (∀ rv, evalIRTerm b.term ir' = .ret rv → ∀ a, D' a → retD a) ∧
              ∀ tgt args, evalIRTerm b.term ir' = .jump tgt args →
                ∀ tb, findBlock? f.blocks.toList tgt = some tb → args.size = tb.params.size →
                  BlocksAdmissible p hs x fuel f fc d saved retD D' tgt
                    (LowerProofs.bindBlockParams tb.params args ir') env')
            D ss st md := by
        intro ss
        induction ss with
        | nil =>
          intro D st md hsuf hAct hPref hRet
          have hSelf := hRet D st md rfl
          have hSpEq : st.stackPtr = ir.stackPtr :=
            (h.frame f fc d saved (.stmts []) st md hsuf.toReach).1.trans hf.1.symm
          refine ⟨fun rv hT a ha => ?_, fun tgt args ht tb htb har => ?_⟩
          · exact hSelf a (by
              simp only [hT]
              exact ha)
          · have hSpTgt : (LowerProofs.bindBlockParams tb.params args st).stackPtr = st.stackPtr := by
              simp only [LowerProofs.bindBlockParams, bindParallelVals_stackPtr]
            exact ih f fc d saved retD D tgt (LowerProofs.bindBlockParams tb.params args st) md
              (.jump hr hb (hPref D st md .nil) ht htb har) (hSpTgt ▸ hAct)
              (by simpa only [hSpTgt, hSpEq] using hExtra0)
              (fun a ha => hSelf a (by
                simp only [ht, htb, har, beq_self_eq_true, ↓reduceIte]
                exact ha))
        | cons s ss rest =>
          intro D st md hsuf hAct hPref hRet
          cases s with
          | syscall dst sym args =>
            have hHost := h.host f fc d saved dst sym args ss D st md hsuf hAct (hPrivAll hsuf)
            refine ⟨stmtNextDirty D st (.syscall dst sym args),
              ⟨fun a ha => stmtNextDirty_sub D st (.syscall dst sym args) ha, hHost.1, hHost.2⟩,
              fun rv mem' md' he => ?_⟩
            have hSpRet : (retState st dst rv mem').stackPtr = st.stackPtr := retState_stackPtr st dst rv mem'
            exact rest (stmtNextDirty D st (.syscall dst sym args)) _ _ (.syscall hsuf he)
              (hSpRet ▸ hHost.1) (fun _ _ _ hS => hPref _ _ _ (.syscall he hS))
              (fun D1 st1 md1 hSt1 => hRet D1 st1 md1 (by
                dsimp only [evalIRStmtsDirtyWith]
                rw [he]
                exact hSt1))
          | call dst name args =>
            let DcalRet (hf' : Func) : Ptr → Prop :=
              callNextDirty p hs x fc d saved D st md hf' args fuel
            let D' : Ptr → Prop := match findHelper? p.helpers.toList name with
              | some hf' => DcalRet hf'
              | none => fun a => D a ∨ LaterSpills x hs d a
            have heqSt : st.stackPtr = ir.stackPtr :=
              (h.frame f fc d saved (.stmts (.call dst name args :: ss)) st md hsuf.toReach).1.trans
                hf.1.symm
            have hActD' : ∀ a, ActiveAndSaved fc st.stackPtr saved a → D' a := by
              intro a ha
              dsimp only [D']
              cases findHelper? p.helpers.toList name with
              | none => exact Or.inl (hAct a ha)
              | some hf' => exact Or.inr (Or.inl ⟨hAct a ha, ha⟩)
            have hPrivD' : ∀ a, D' a → x.privateRegion a := by
              intro a ha
              dsimp only [D'] at ha
              cases hOpt : findHelper? p.helpers.toList name with
              | none =>
                rw [hOpt] at ha
                exact ha.elim (hPrivAll hsuf a) (·.1)
              | some hf' =>
                rw [hOpt] at ha
                exact (callNextDirty_sub ha).elim (hPrivAll hsuf a) (·.1)
            refine ⟨D', hActD', hPrivD', fun a ha => ?_, fun g hg hargs => ?_⟩
            · dsimp only [D'] at ha
              cases hOpt : findHelper? p.helpers.toList name with
              | none =>
                rw [hOpt] at ha
                exact ha
              | some hf' =>
                rw [hOpt] at ha
                exact callNextDirty_sub ha
            have hD'Eq : D' = DcalRet g := by simp only [D', hg]
            constructor
            · intro gc hgc hname
              have hc := ReachD.callee hsuf hg hargs hgc hname
              have hCalFrame := h.frame g gc (d + 1) _ (.block 0) _ md hc.toReach
              have hActCal : ∀ a, ActiveAndSaved gc (st.stackPtr + 4096)
                  ((st.stackPtr, fcBase fc, fcTotal fc) :: saved) a →
                  D a ∨ inFrameSpill (st.stackPtr + 4096) (fcBase gc) (fcTotal gc) a := by
                intro a hIn
                rcases hIn with hCur | ⟨fr, hFr, hSp⟩
                · exact Or.inr hCur
                · rcases List.mem_cons.mp hFr with rfl | hTail
                  · exact Or.inl (hAct a (Or.inl hSp))
                  · exact Or.inl (hAct a (Or.inr ⟨fr, hTail, hSp⟩))
              have hExtraCal : ∀ a, (ActiveAndSaved gc (st.stackPtr + 4096)
                    ((st.stackPtr, fcBase fc, fcTotal fc) :: saved) a ∨ LaterSpills x hs (d + 1) a) →
                  D' a := by
                intro a hIn
                rw [hD'Eq]
                rcases hIn with (hCur | ⟨fr, hFr, hSp⟩) | hLat
                · refine Or.inr (Or.inr ⟨hCalFrame.2.2.2.2.2.1 a (by
                    simpa only [initFuncIRState, bindParallelVals_stackPtr] using hCur),
                    d + 1, gc, Nat.lt_succ_self d, hCalFrame.2.1, hgc, ?_⟩)
                  simpa only [initFuncIRState, bindParallelVals_stackPtr, ← hCalFrame.1] using hCur
                · rcases List.mem_cons.mp hFr with rfl | hTail
                  · exact Or.inr (Or.inl ⟨hAct a (Or.inl hSp), Or.inl hSp⟩)
                  · exact Or.inr (Or.inl ⟨hAct a (Or.inr ⟨fr, hTail, hSp⟩), Or.inr ⟨fr, hTail, hSp⟩⟩)
                · exact Or.inr (Or.inr (LaterSpills_mono (Nat.le_succ d) hLat))
              have hRetCal : ∀ a, evalIRBlocksDirty p hs x g fuel (d + 1) 0
                    (initFuncIRState g (args.toList.map st.vregs) st.mem (st.stackPtr + 4096)
                      st.rodataBase st.rodataBytes) md
                    (fun b => D b ∨ inFrameSpill (st.stackPtr + 4096) (fcBase gc) (fcTotal gc) b) a →
                  D' a := by
                intro a ha
                rw [hD'Eq]
                refine Or.inl (evalIRBlocksDirty_mono (fun b hb => ?_) ha)
                rcases hb with hD | hCur
                · exact Or.inl hD
                · refine Or.inr ⟨hCalFrame.2.2.2.2.2.1 b (by
                    simpa only [initFuncIRState, bindParallelVals_stackPtr] using hCur),
                    d + 1, gc, Nat.lt_succ_self d, hCalFrame.2.1, hgc, ?_⟩
                  simpa only [initFuncIRState, bindParallelVals_stackPtr, ← hCalFrame.1] using hCur
              have hCalBlock := ih g gc (d + 1) _ D' _ 0 _ md hc
                (by simpa only [initFuncIRState, bindParallelVals_stackPtr] using hActCal)
                (by simpa only [initFuncIRState, bindParallelVals_stackPtr] using hExtraCal)
                (by simpa only [initFuncIRState, bindParallelVals_stackPtr] using hRetCal)
              rw [← heqSt]
              exact hCalBlock
            · intro rv mem' md' he
              have hSpRet : (retState st dst rv mem').stackPtr = st.stackPtr := retState_stackPtr st dst rv mem'
              rw [hD'Eq]
              let E : Ptr → Prop := fun a => (D a ∧ ActiveAndSaved fc st.stackPtr saved a) ∨ LaterSpills x hs d a
              have hExtraBound : ∀ a, E a → retD a := fun a ha => by
                apply hExtra0 a
                rw [← heqSt]
                rcases ha with ⟨_, hActA⟩ | hLatA
                · exact Or.inl hActA
                · exact Or.inr hLatA
              refine rest (DcalRet g) _ _ (.resume hsuf hg hargs he)
                (callNextDirty_active hAct) (fun _ _ _ hS => hPref _ _ _ (.resume hg hargs he hS))
                (fun D1 st1 md1 hSt1 a hEnd => ?_)
              let Dbase := evalIRBlocksDirty p hs x g fuel (d + 1) 0
                (initFuncIRState g (args.toList.map st.vregs) st.mem (st.stackPtr + 4096)
                  st.rodataBase st.rodataBytes) md (fun b => D b ∨ LaterSpills x hs d b)
              have hProgBase : evalIRProgBlocks.evalIRProgStmts p solanaSyscallSem fuel ss
                  (retState st dst rv mem') md' = some (st1, md1) := by
                rw [← evalIRStmtsDirtyWith_eq_prog (p := p) (hs := hs) (x := x)
                  (eb := fun p hs x hf d' => evalIRBlocksDirty p hs x hf fuel d') (D := DcalRet g), hSt1]
                rfl
              obtain ⟨D2, hSt2⟩ := evalIRStmtsDirty_of_eval (p := p) (hs := hs) (x := x)
                (depth := d) (D := Dbase) hProgBase
              obtain ⟨_, _, hSubOr⟩ := evalIRStmtsDirtyWith_or (E := E)
                (p := p) (hs := hs) (x := x) (fuel := fuel) (depth := d)
                (fun _ _ _ _ _ _ _ hS _ hb => evalIRBlocksDirty_or (evalIRBlocksDirty_mono hS hb))
                (fun _ hb => hb) hSt1 hSt2
              have hStFull : evalIRStmtsDirtyWith
                  (fun p hs x hf d' => evalIRBlocksDirty p hs x hf fuel d')
                  p hs x fuel d (.call dst name args :: ss) st md D = some (D2, st1, md1) := by
                dsimp only [evalIRStmtsDirtyWith]
                simp only [hg, hargs, beq_self_eq_true, ↓reduceIte, he]
                exact hSt2
              cases hTerm : evalIRTerm b.term st1 with
              | ret _ =>
                simp only [hTerm] at hEnd
                rcases hSubOr a hEnd with hIn | hE
                · exact hRet D2 st1 md1 hStFull a (by
                    simp only [hTerm]
                    exact hIn)
                · exact hExtraBound a hE
              | trap =>
                simp only [hTerm] at hEnd
                rcases hSubOr a hEnd with hIn | hE
                · exact hRet D2 st1 md1 hStFull a (by
                    simp only [hTerm]
                    exact hIn)
                · exact hExtraBound a hE
              | jump tgt args =>
                simp only [hTerm] at hEnd
                cases hTgt : findBlock? f.blocks.toList tgt with
                | none =>
                  simp only [hTgt] at hEnd
                  rcases hSubOr a hEnd with hIn | hE
                  · exact hRet D2 st1 md1 hStFull a (by
                      simp only [hTerm, hTgt]
                      exact hIn)
                  · exact hExtraBound a hE
                | some tb =>
                  simp only [hTgt] at hEnd
                  by_cases hSz : args.size = tb.params.size
                  · simp only [hSz, beq_self_eq_true, ↓reduceIte] at hEnd
                    rcases evalIRBlocksDirty_or (evalIRBlocksDirty_mono hSubOr hEnd) with hIn | hE
                    · exact hRet D2 st1 md1 hStFull a (by
                        simp only [hTerm, hTgt, hSz, beq_self_eq_true, ↓reduceIte]
                        exact hIn)
                    · exact hExtraBound a hE
                  · simp only [hSz, beq_iff_eq, ↓reduceIte] at hEnd
                    rcases hSubOr a hEnd with hIn | hE
                    · exact hRet D2 st1 md1 hStFull a (by
                        simp only [hTerm, hTgt, hSz, beq_iff_eq, ↓reduceIte]
                        exact hIn)
                    · exact hExtraBound a hE
          | _ =>
            have hSafe := h.access _ _ _ _ _ _ _ _ _ hsuf
            refine ⟨hSafe, fun st' he => ?_⟩
            have hSp' := evalIRStmt_sp _ st st' he
            exact rest _ _ _ (.plain hsuf he) (hSp' ▸ active_stmtNextDirty _ D st _ rfl hSafe hAct)
              (fun _ _ _ hS => hPref _ _ _ (.plain he hS))
              (fun D1 st1 md1 hSt1 => hRet D1 st1 md1 (by
                dsimp only [evalIRStmtsDirtyWith]
                rw [he]
                exact hSt1))
      exact statements _ _ _ _ (.body hr hb) hAct0 (fun _ _ _ hS => hS) hTermRet0
  intro fuel
  exact blocks fuel _ _ _ _ x.privateRegion _ _ _ _ .entry (by
    simp only [initFuncIRState, bindParallelVals_stackPtr]
    exact fun _ h => h) (fun a ha => by
    rcases ha with (hCur | ⟨_, hMem, _⟩) | hLat
    · exact (h.frame _ _ _ _ _ _ _ .entry).2.2.2.2.2.1 a (by
        simpa only [initFuncIRState, bindParallelVals_stackPtr] using hCur)
    · cases hMem
    · exact hLat.1) (fun a ha => by
    rcases evalIRBlocksDirty_sub ha with h0 | hL
    · rcases h0 with hCur | ⟨_, hMem, _⟩
      · exact (h.frame _ _ _ _ _ _ _ .entry).2.2.2.2.2.1 a (by
          simpa only [initFuncIRState, bindParallelVals_stackPtr] using hCur)
      · cases hMem
    · exact hL.1)

/-- Validated lowering, optimization and the derived runtime premises give exact
user observations. Source privacy is instantiated with the empty set, independently
of the backend spill policy, so source account bytes cannot be hidden by correspondence.
-/
theorem validated_fault_free_outcome
    {f : Entrypoint} {m : MonoProgram} {ro : MonoRodata} {raw opt : Program}
    {lc : LowerCertificate.LowerCert} {oc : OptimizeProofs.OptProgramCert} {ec : FuncCert} {hs : List FuncCert}
    {x : Input} {s post : SvmState} {rc : UInt64}
    (hsource : SourceCorrespondence f m ro)
    (hlower : LowerEndToEnd.validateLowerProgram m ro raw lc = true)
    (hopt : OptimizeProofs.validateOptProgram raw opt oc = true)
    (hmac : validateMachineProgram opt ec hs = true)
    (hruntime : RuntimeAdmissibility opt ec hs x)
    (hi : InputRep x s) (hr : SolanaM.runEntry (f x.ptr) s = (rc, post)) :
    ∃ z, MachineHalts (certifiedInsns opt ec hs) opt.rodata x z ∧
      z.retCode = rc ∧ z.finalHost = post.toMeta ∧
      (∀ a, ACC_MEM_LO.toNat ≤ a.toNat → z.finalMem a = post.mem a) ∧
      (∀ other, MachineHalts (certifiedInsns opt ec hs) opt.rodata x other → other = z) := by
  let clean : Input := { x with privateRegion := fun _ => False }
  obtain ⟨y, hy, hrep⟩ := hsource clean s hi rc post hr
  have hsep : Separated EmptyPrivate (fun q => q.privateRegion) accountInput x := by
    refine ⟨?_, ?_, hruntime.account_visible⟩
    · intro a ha
      exact False.elim ha
    · intro a _ ha
      exact False.elim ha
  obtain ⟨z, hz, hobs, _, hvis⟩ := compose_validated_lower_and_machine_obs (fun _ hv => hsep.visible_outside hv)
    (lowerRefines_weaken (LowerEndToEnd.validateLowerProgram_sound m ro raw lc hlower) EmptyPrivate x)
    hopt hmac (machineAdmissible_of_runtime hruntime) hy
  refine ⟨z, hz, hobs.1.symm.trans hrep.1, hobs.2.1.symm.trans hrep.2.1, ?_, ?_⟩
  · intro a ha
    exact (hvis a ha).symm.trans (hrep.2.2 a (fun h => h))
  · intro other ho
    exact machineHalts_deterministic _ _ _ _ _ ho hz

/-- Halting excludes a trap at every prefix, including prefixes beyond the halt fuel. -/
theorem machineHalts_fault_free {insns ro x y} (h : MachineHalts insns ro x y) (n : Nat) :
    (machineRun insns ro n (initState x)).status ≠ .trapped := by
  obtain ⟨start, final, ⟨rfl, _⟩, ⟨fuel, he⟩, hf⟩ := h
  intro ht
  have hhalt : (machineRun insns ro fuel (initState x)).status = .halted := he ▸ hf.1
  by_cases hn : n ≤ fuel
  · have hs := machineRun_status_stable insns ro (initState x) n (fuel - n)
      (by rw [ht]
          decide)
    rw [Nat.add_sub_of_le hn] at hs
    have hc := congrArg MachineState.status hs
    rw [hhalt, ht] at hc
    cases hc
  · have hs := machineRun_status_stable insns ro (initState x) fuel (n - fuel)
      (by rw [hhalt]
          decide)
    rw [Nat.add_sub_of_le (Nat.le_of_lt (Nat.lt_of_not_ge hn))] at hs
    have hc := congrArg MachineState.status hs
    rw [hhalt, ht] at hc
    cases hc

/-- Digest of the complete exact ELF, using the pure certificate SHA-256 implementation. -/
def sha256Hex (elfBytes : ByteArray) : String :=
  CertificateSHA256.toHex (CertificateSHA256.sha256 elfBytes)

/-- Loaded artifact identity. Equality of bytes, rather than equality of hashes alone,
binds the runtime image to its certificate. Text bytes are supplied by the real assembler.
-/
structure LoadedArtifact where
  elfBytes : ByteArray
  sha256Hex : String
  textBytes : ByteArray

def ArtifactBinding (a : LoadedArtifact) (insns : Array SBPF.Insn) (ro : ByteArray) : Prop :=
  a.sha256Hex = sha256Hex a.elfBytes ∧
  CertifiedImage a.elfBytes insns ro ∧
  ∃ asm, SBPF.assemble insns (if ro.size > 0 then 8 else 0) ro.size = .ok asm ∧
    a.textBytes = asm.bytes ∧ verifyCertifiedElfBytes a.elfBytes a.textBytes ro = .ok ()

/-- Both the ELF segment and named `.text` readback are checked against assembled bytes. -/
theorem artifact_of_certifiedImage {elf insns ro} (h : CertifiedImage elf insns ro) :
    ∃ a : LoadedArtifact, a.elfBytes = elf ∧ ArtifactBinding a insns ro := by
  obtain ⟨asm, ha, hv⟩ := h.text
  exact ⟨⟨elf, sha256Hex elf, asm.bytes⟩, rfl, rfl, h, asm, ha, rfl, hv⟩

/-- Rodata address encoded by the ELF assembler, including the empty-pool case. -/
def elfRodataBase (ro : ByteArray) : UInt64 := if ro.size > 0 then 8 else 0

/-- Binding the loader address repairs the reported rodata/immediate collision:
both actual instruction runs halt and return eight for every nonempty pool.
-/
theorem rodata_immediate_agree (ro : ByteArray) (x : Input)
    (hro : ro.size > 0) (hbase : x.rodataBase = elfRodataBase ro) :
    let a := machineRun #[.lddwRodata .r0 0, .exit] ro 2 (initState x)
    let b := machineRun #[.lddw .r0 8, .exit] ro 2 (initState x)
    a.status = .halted ∧ b.status = .halted ∧ a.regs .r0 = 8 ∧ b.regs .r0 = 8 := by
  have hb : x.rodataBase = 8 := by
    simpa only [elfRodataBase, hro, ↓reduceIte] using hbase
  change Status.halted = .halted ∧ Status.halted = .halted ∧ x.rodataBase + 0 = 8 ∧ (8 : UInt64) = 8
  rw [hb]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Label definitions in instruction order. -/
def labelsOf (insns : Array SBPF.Insn) : List String :=
  insns.toList.filterMap fun
    | .label s => some s
    | _ => none

/-- Unique definitions make first-label and last-label resolution agree. -/
def labelsUnique (insns : Array SBPF.Insn) : Prop := (labelsOf insns).Nodup

/-- The explicit external execution trust boundary. This is a parameter, not an axiom
or a claim that the Agave implementation has been verified in Lean.
-/
def LoaderAgreement (exec : ByteArray → Input → Output → Prop) : Prop :=
  ∀ elf insns ro x z, CertifiedImage elf insns ro → labelsUnique insns →
    x.rodataBase = elfRodataBase ro → MachineHalts insns ro x z → exec elf x z

/-- Transport a checked instruction execution to an exact-byte loaded artifact, under
the documented external loader/execution agreement. Hash equality is never used to
deduce byte equality, so this theorem needs no collision-resistance assumption.
-/
theorem loadedElf_execution {exec : ByteArray → Input → Output → Prop}
    (htcb : LoaderAgreement exec) {a : LoadedArtifact} {elf insns ro x z}
    (hbytes : a.elfBytes = elf) (hb : ArtifactBinding a insns ro)
    (hlabels : labelsUnique insns)
    (hbase : x.rodataBase = elfRodataBase ro) (hm : MachineHalts insns ro x z) :
    exec elf x z ∧ a.sha256Hex = sha256Hex elf ∧
      ∀ n, (machineRun insns ro n (initState x)).status ≠ .trapped := by
  refine ⟨?_, ?_, machineHalts_fault_free hm⟩
  · rw [← hbytes]
    exact htcb _ _ _ _ _ hb.2.1 hlabels hbase hm
  · exact hb.1.trans (congrArg sha256Hex hbytes)

/-- Two explicit byte opcodes: zero succeeds and one fails with seven.
The default branch fails with nine, distinguishing unknown opcodes.
-/
def dispatcher (p : Ptr) : SolanaM Unit := do
  let op ← rawLoadU8 p
  if op == 0 then pure ()
  else if op == 1 then SolanaM.fail 7
  else SolanaM.fail 9

def dispatcherModel (p : Ptr) (s : SvmState) : UInt64 × SvmState :=
  (if s.readU8 p == 0 then 0 else if s.readU8 p == 1 then 7 else 9, s)

def dispatcherMono : MonoProgram :=
  mkProg (.letBind 10 (.app `LeanSVM.rawLoadU8 [.var 0, .erased])
    (.cases 10 [(0, [11, 12],
      .cases 11 [(0, [], LowerEndToEnd.pairBody 0), (1, [], LowerEndToEnd.pairBody 7)]
        (some (LowerEndToEnd.pairBody 9)))] none))

theorem dispatcher_run (p : Ptr) (s : SvmState) :
    SolanaM.runEntry (dispatcher p) s = dispatcherModel p s := by
  by_cases h : s.readU8 p = 0
  · simp [dispatcher, dispatcherModel, SolanaM.runEntry,
      SolanaM.pure, pure, bind, SolanaM.bind, rawLoadU8, h]
  · by_cases h1 : s.readU8 p = 1
    all_goals simp [dispatcher, dispatcherModel, SolanaM.runEntry, SolanaM.fail,
      bind, SolanaM.bind, rawLoadU8, h, h1]

theorem dispatcher_mono_halts (x : Input) :
    MonoHalts dispatcherMono [] x
      ⟨if x.initMem x.ptr == 0 then 0 else if x.initMem x.ptr == 1 then 7 else 9,
        x.initMem, x.hostState⟩ := by
  refine .step (.letVal rfl) ?_
  refine .step (.casesTake rfl) ?_
  let e := (((MonoEnv.empty.bind 0 (.scalar x.ptr)).bind 10
    (okVal (.scalar (x.initMem x.ptr).toUInt64))).bind 11
      (.scalar (x.initMem x.ptr).toUInt64)).bind 12 .erased
  by_cases h : x.initMem x.ptr = 0
  · simp only [h, beq_self_eq_true, ↓reduceIte]
    refine .step (.casesTake (e' := e) (b := LowerEndToEnd.pairBody 0) ?_) ?_
    · simp [casesTarget, selectAlt, MonoEnv.bind, loadBytes, h, bindAll, e]
    · refine .step (.letVal rfl) ?_
      refine .step (.letVal rfl) ?_
      exact .step (.retTop rfl) (.refl _)
  · have hn : (x.initMem x.ptr).toNat ≠ 0 := by
      intro he
      exact h (UInt8.toNat_inj.mp he)
    simp only [beq_eq_false_iff_ne.mpr h, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : x.initMem x.ptr = 1
    · simp only [h1, beq_self_eq_true, ↓reduceIte]
      refine .step (.casesTake (e' := e) (b := LowerEndToEnd.pairBody 7) ?_) ?_
      · simp [casesTarget, selectAlt, MonoEnv.bind, loadBytes, h1, bindAll, e]
      · refine .step (.letVal rfl) ?_
        refine .step (.letVal rfl) ?_
        exact .step (.retTop rfl) (.refl _)
    · have hn1 : (x.initMem x.ptr).toNat ≠ 1 := by
        intro he
        exact h1 (UInt8.toNat_inj.mp he)
      simp only [beq_eq_false_iff_ne.mpr h1, Bool.false_eq_true, ↓reduceIte]
      refine .step (.casesTake (e' := e) (b := LowerEndToEnd.pairBody 9) ?_) ?_
      · simp [casesTarget, selectAlt, MonoEnv.bind, loadBytes, UInt8.toNat_toUInt64,
          Ne.symm hn, Ne.symm hn1, e]
      · refine .step (.letVal rfl) ?_
        refine .step (.letVal rfl) ?_
        exact .step (.retTop rfl) (.refl _)

/-- Reusable pair-return bridge instantiated on all three dispatcher branches. -/
theorem dispatcher_correspondence : SourceCorrespondence dispatcher dispatcherMono [] := by
  apply sourceCorrespondence_of_runEntry dispatcherModel dispatcher_run
  intro x
  exact dispatcher_mono_halts x

theorem dispatcher_success (p : Ptr) (s : SvmState) (h : s.readU8 p = 0) :
    SolanaM.runEntry (dispatcher p) s = (0, s) := by
  simp [dispatcher_run, dispatcherModel, h]

theorem dispatcher_error (p : Ptr) (s : SvmState) (h : s.readU8 p = 1) :
    SolanaM.runEntry (dispatcher p) s = (7, s) := by
  simp [dispatcher_run, dispatcherModel, h]

theorem dispatcher_default (p : Ptr) (s : SvmState)
    (h0 : s.readU8 p ≠ 0) (h1 : s.readU8 p ≠ 1) :
    SolanaM.runEntry (dispatcher p) s = (9, s) := by
  simp [dispatcher_run, dispatcherModel, h0, h1]

theorem dispatcher_opcodes (s : SvmState) :
    SolanaM.runEntry (dispatcher ACC_MEM_LO) { s with mem := fun _ => 0 } =
      (0, { s with mem := fun _ => 0 }) ∧
    SolanaM.runEntry (dispatcher ACC_MEM_LO) { s with mem := fun _ => 1 } =
      (7, { s with mem := fun _ => 1 }) ∧
    SolanaM.runEntry (dispatcher ACC_MEM_LO) { s with mem := fun _ => 2 } =
      (9, { s with mem := fun _ => 2 }) :=
  ⟨dispatcher_success _ _ rfl, dispatcher_error _ _ rfl,
    dispatcher_default _ _ (by change (2 : UInt8) ≠ 0
                               decide) (by change (2 : UInt8) ≠ 1
                                           decide)⟩

theorem dispatcher_well_formed : MonoWF dispatcherMono :=
  checkMonoProgram_sound dispatcherMono (by decide)

open Lean Elab Term in
elab "admissibility_dispatcher_source" : term => do
  let env ← getEnv
  match LowerExtract.extractForLower env ``dispatcher with
  | .error msg => throwError "dispatcher extraction: {msg}"
  | .ok (m, _) => return toExpr m

/-- The production extractor's actual dispatcher AST, reified as ordinary Lean data.
No extractor correctness claim is trusted: the following theorem proves its execution.
-/
def extractedDispatcher : MonoProgram := admissibility_dispatcher_source

theorem byte_mask (b : UInt8) : b.toUInt64 &&& 255 = b.toUInt64 := by
  grind

/-- Symbolic execution of production extraction, including both `SvmStep` constructors.
The separate pair-return witness above covers the `runEntry` wrapper's `Prod.mk` ABI.
-/
theorem extracted_dispatcher_halts (x : Input) :
    MonoHalts extractedDispatcher [] x
      ⟨if x.initMem x.ptr == 0 then 0 else if x.initMem x.ptr == 1 then 7 else 9,
        x.initMem, x.hostState⟩ := by
  refine .step (.letVal rfl) ?_
  refine .step (.letVal rfl) ?_
  refine .step (.casesTake rfl) ?_
  refine .step (.letVal rfl) ?_
  refine .step (.letVal rfl) ?_
  change MonoStepStar extractedDispatcher []
    (.running (.cases 6 _ _) _ _ _) _
  simp only [loadBytes, byte_mask]
  by_cases h : x.initMem x.ptr = 0
  · simp only [h, beq_self_eq_true, boolW, ↓reduceIte]
    refine .step (.casesTake rfl) ?_
    refine .step (.letVal rfl) ?_
    refine .step (.letVal rfl) ?_
    exact .step (.retTop rfl) (.refl _)
  · have hn : (x.initMem x.ptr).toUInt64 ≠ 0 := by
      intro he
      have hh := congrArg UInt64.toNat he
      rw [UInt8.toNat_toUInt64] at hh
      exact h (UInt8.toNat_inj.mp hh)
    have hc : ((x.initMem x.ptr).toUInt64 == (0 : UInt8).toUInt64) = false :=
      beq_eq_false_iff_ne.mpr hn
    simp only [beq_eq_false_iff_ne.mpr h, hc, boolW, Bool.false_eq_true, ↓reduceIte]
    refine .step (.casesTake rfl) ?_
    refine .step (.letVal rfl) ?_
    refine .step (.letVal rfl) ?_
    simp only [byte_mask]
    by_cases h1 : x.initMem x.ptr = 1
    · simp only [h1, beq_self_eq_true, boolW, ↓reduceIte]
      refine .step (.casesTake rfl) ?_
      refine .step (.letVal rfl) ?_
      refine .step (.letVal rfl) ?_
      exact .step (.retTop rfl) (.refl _)
    · have hn1 : (x.initMem x.ptr).toUInt64 ≠ (1 : UInt8).toUInt64 := by
        intro he
        have hh := congrArg UInt64.toNat he
        rw [UInt8.toNat_toUInt64, UInt8.toNat_toUInt64] at hh
        exact h1 (UInt8.toNat_inj.mp hh)
      simp only [beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr hn1,
        boolW, Bool.false_eq_true, ↓reduceIte]
      refine .step (.casesTake rfl) ?_
      refine .step (.letVal rfl) ?_
      refine .step (.letVal rfl) ?_
      exact .step (.retTop rfl) (.refl _)

theorem extracted_dispatcher_correspondence : SourceCorrespondence dispatcher extractedDispatcher [] := by
  apply sourceCorrespondence_of_runEntry dispatcherModel dispatcher_run
  exact extracted_dispatcher_halts

/-- A nonzero error fixture, using the validated pair ABI rather than success-only code. -/
def errorProgram : Program := LowerEndToEnd.pairTarget 7

def errorCert : FuncCert :=
  { CertifiedEndToEnd.constantResult.entryCert with
    func := errorProgram.entry
    alloc := { CertifiedEndToEnd.constantResult.entryCert.alloc with
      orderedBlocks := errorProgram.entry.blocks
      locs := CertifiedEndToEnd.constantResult.entryCert.alloc.locs.insert 1 (.imm 7) } }

theorem error_machine_checked : validateMachineProgram errorProgram errorCert [] = true := by
  cbv

def errorBlock : Block := errorProgram.entry.blocks[0]!

def FlatLocation : Location → Prop
  | .block bid => bid = 0
  | .stmts ss => ss = [.constImm 1 7] ∨ ss = []

theorem error_reach {x f fc d saved loc ir env}
    (h : Reach errorProgram errorCert [] x f fc d saved loc ir env) :
    f = errorProgram.entry ∧ fc = errorCert ∧ d = 0 ∧ saved = [] ∧
      ir.stackPtr = x.initStackSp ∧ FlatLocation loc := by
  induction h with
  | entry => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | body hr hb ih =>
    obtain ⟨rfl, rfl, rfl, rfl, hsp, hloc⟩ := ih
    change _ = 0 at hloc
    subst hloc
    change some errorBlock = _ at hb
    cases hb
    exact ⟨rfl, rfl, rfl, rfl, hsp, Or.inl rfl⟩
  | plain hr he ih =>
    obtain ⟨rfl, rfl, rfl, rfl, hsp, hloc⟩ := ih
    rcases hloc with hloc | hloc
    · cases hloc
      cases he
      exact ⟨rfl, rfl, rfl, rfl, hsp, Or.inr rfl⟩
    · cases hloc
  | syscall hr he ih =>
    rcases ih.2.2.2.2.2 with hloc | hloc
    all_goals cases hloc
  | callee hr hf ha hc hn ih => cases hc
  | resume hr hf ha he ih =>
    rcases ih.2.2.2.2.2 with hloc | hloc
    all_goals cases hloc
  | jump hr hb he hj ht ha ih =>
    obtain ⟨rfl, rfl, rfl, rfl, hsp, hloc⟩ := ih
    change _ = 0 at hloc
    subst hloc
    change some errorBlock = _ at hb
    cases hb
    cases hj

/-- Runtime frame geometry discharges the static allocation theorem's frame condition.
The caller supplies the checked relationship between source allocation and backend size.
-/
theorem RuntimeAdmissibility.allocation_frame {p ec hs x}
    (h : RuntimeAdmissibility p ec hs x) {f fc d saved loc ir env}
    (hr : Reach p ec hs x f fc d saved loc ir env) (hsize : f.stackAllocBytes ≤ fcTotal fc) :
    LowerStackAlloc.Frame f ir.stackPtr := by
  have hf := h.frame f fc d saved loc ir env hr
  constructor
  · have hi := hf.2.2.2.2.1
    change ir.stackPtr.toNat ≤ 0x300000000 at hi
    change ir.stackPtr.toNat ≤ 0x400000000
    omega
  · have hl := hf.2.2.2.1
    omega

/-- The log contract is discharged by the exact host semantics in `LowerSyscallFraming`.
Other host handlers require their read agreement and protected-write contracts as well.
-/
theorem log64_runtime_contract (x : Input) (ir : IRState) (env : Host)
    (a b c d e : UInt64) (mem : UInt64 → UInt8) (rv : UInt64)
    (mem' : UInt64 → UInt8) (env' : Host) (hm : MemAgreeOutside x.privateRegion ir.mem mem) :
    SpillFrame x.privateRegion x.privateRegion
      (fun m => solanaSyscallSem.call "sol_log_64_" (a, b, c, d, e) m env) ir.mem mem rv mem' env' := by
  simp only [SpillFrame, HostNonInterfering, SpillMemFrame, LowerSyscallFraming.log64_exact]
  constructor
  · intro he
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
    exact ⟨mem, rfl⟩
  · intro he mem2 ht
    obtain ⟨_, rfl, _⟩ := Prod.mk.inj (Option.some.inj he)
    obtain ⟨_, rfl, _⟩ := Prod.mk.inj (Option.some.inj ht)
    exact ⟨hm, fun _ _ => rfl⟩

def errorInput : Input where
  ptr := ACC_MEM_LO + 1
  initMem := fun _ => 42
  initStackSp := 0x200001000
  hostState := {}

theorem error_rodata_base :
    errorInput.rodataBase = 0 ∧ errorInput.rodataBase = elfRodataBase ByteArray.empty :=
  ⟨rfl, rfl⟩

def errorState : SvmState := SvmState.ofMemMeta errorInput.initMem errorInput.hostState

/-- Inhabited runtime obligations, proved over the actual reachability relation. -/
theorem error_runtime : RuntimeAdmissibility errorProgram errorCert [] errorInput := by
  apply RuntimeAdmissibility.ofGlobal
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro a _ hp
    exact hp
  · intro i hi
    change i < 0 at hi
    omega
  · intro f fc d saved loc ir env hr
    obtain ⟨rfl, rfl, rfl, rfl, hsp, _⟩ := error_reach hr
    refine ⟨?_, by decide, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using hsp
    · decide
    · rw [hsp]
      decide
    · rw [hsp]
      decide
    · intro a ha
      exact False.elim (empty_spill ir.stackPtr a ha)
    · intro fr hf
      cases hf
  · intro f fc d saved stmt ss ir env hr
    obtain ⟨_, _, _, _, _, hloc⟩ := error_reach hr
    rcases hloc with hloc | hloc
    · cases hloc
      trivial
    · cases hloc
  · intro f fc d saved dst sym args ss ir env hr
    rcases (error_reach hr).2.2.2.2.2 with hloc | hloc
    all_goals cases hloc

def errorEntry : Entrypoint := fun _ => SolanaM.fail 7

theorem error_correspondence : SourceCorrespondence errorEntry (LowerEndToEnd.pairSource 7) [] := by
  apply sourceCorrespondence_of_runEntry (fun _ s => (7, s))
  · intro ptr s
    rfl
  · intro x
    exact LowerEndToEnd.pair_halts 7 x

theorem error_optimizer_checked :
    OptimizeProofs.validateOptProgram errorProgram errorProgram
      { entryTrace := [], optHelpers := #[], helperTraces := [] } = true := by
  cbv

/-- The admissible input really halts with nonzero code seven, preserves every account byte
and host effect, and cannot trap at any prefix. All initial account bytes are nonzero.
-/
theorem error_outcome :
    ∃ z, MachineHalts (certifiedInsns errorProgram errorCert []) errorProgram.rodata errorInput z ∧
      z.retCode = 7 ∧ z.finalHost = errorState.toMeta ∧
      (∀ a, ACC_MEM_LO.toNat ≤ a.toNat → z.finalMem a = errorState.mem a) ∧
      (∀ n, (machineRun (certifiedInsns errorProgram errorCert []) errorProgram.rodata n
        (initState errorInput)).status ≠ .trapped) := by
  obtain ⟨z, hz, hc, hh, hm, _⟩ := validated_fault_free_outcome error_correspondence
    LowerEndToEnd.pair_error_checked error_optimizer_checked error_machine_checked error_runtime
    (show InputRep errorInput errorState from ⟨rfl, rfl, rfl⟩) (show
      SolanaM.runEntry (errorEntry errorInput.ptr) errorState = (7, errorState) from rfl)
  exact ⟨z, hz, hc, hh, hm, machineHalts_fault_free hz⟩

theorem misaligned_rejected :
    ¬ RuntimeAdmissibility errorProgram errorCert [] { errorInput with initStackSp := 0x200001001 } := by
  intro h
  have ha := h.aligned
  change 1 = 0 at ha
  cases ha

theorem underflow_rejected :
    ¬ RuntimeAdmissibility errorProgram errorCert [] { errorInput with initStackSp := 0 } := by
  intro h
  have ha := h.stack_lo
  change 8589934592 ≤ 0 at ha
  omega

def errorInsns : Array SBPF.Insn :=
  #[.label "entrypoint", .alu64Imm .mov .r0 7, .exit]

theorem error_emission : certifiedInsns errorProgram errorCert [] = errorInsns := by
  cbv

def errorElf : ByteArray :=
  match SBPF.emitElf errorInsns errorProgram.rodata with
  | .ok (elf, _) => elf
  | .error _ => ByteArray.empty

theorem error_image_checked :
    checkElfImage errorElf (certifiedInsns errorProgram errorCert []) errorProgram.rodata = true := by
  rw [error_emission]
  decide +kernel

theorem error_loaded_artifact :
    ∃ a : LoadedArtifact, a.elfBytes = errorElf ∧
      ArtifactBinding a (certifiedInsns errorProgram errorCert []) errorProgram.rodata :=
  artifact_of_certifiedImage (checkElfImage_sound _ _ _ error_image_checked)

/-- Concrete composition all the way to the loaded image, with the external TCB
named in the hypothesis. Code seven and all nonzero account bytes are preserved.
-/
theorem error_loaded_outcome {exec : ByteArray → Input → Output → Prop}
    (htcb : LoaderAgreement exec) :
    ∃ a z, a.elfBytes = errorElf ∧
      ArtifactBinding a (certifiedInsns errorProgram errorCert []) errorProgram.rodata ∧
      exec errorElf errorInput z ∧ a.sha256Hex = sha256Hex errorElf ∧ z.retCode = 7 ∧
      z.finalHost = errorState.toMeta ∧
      (∀ addr, ACC_MEM_LO.toNat ≤ addr.toNat → z.finalMem addr = 42) := by
  obtain ⟨a, hab, hb⟩ := error_loaded_artifact
  obtain ⟨z, hz, hc, hh, hm, _⟩ := error_outcome
  have hlabels : labelsUnique (certifiedInsns errorProgram errorCert []) := by
    rw [error_emission]
    unfold labelsUnique
    decide
  obtain ⟨he, hd, _⟩ := loadedElf_execution htcb hab hb hlabels error_rodata_base.2 hz
  exact ⟨a, z, hab, hb, he, hd, hc, hh, hm⟩

/-- Strict acceptance certifies source-bound lowering ABI validation, optimizer validation,
machine refinement, and complete ELF bytes bound to their SHA-256 identifier.
Equality of bytes is required independently of the digest. Full runtime refinement via
`strict_runtime_outcome` additionally requires source correspondence, the explicit semantic
`LowerEvidence.RefinementConditions`, and `RuntimeAdmissibility`. Strict mode replaces conservative
static spill pointer analysis with semantic runtime spill admissibility. -/
theorem strict_certification_evidence
    (env : Lean.Environment) (entry : Lean.Name) (opts : CompileOptions) (r : CertifiedCompileResult)
    (hc : compileEntrypointCertifiedStrict env entry opts = .ok r) :
    ∃ t a, r.lowerEvidence? = some t ∧
      (if t.cursorScratch then
        LowerABIEndToEnd.validateLowerProgramABICursorScratch t.monoProg t.rodata r.rawProg t.lowerCert
      else
        LowerABIEndToEnd.validateLowerProgramABI t.monoProg t.rodata r.rawProg t.lowerCert) = true ∧
      validateMachineProgram r.optProg r.entryCert r.helperCerts = true ∧
      checkElfImage r.elfBytes r.insns r.optProg.rodata = true ∧
      a.elfBytes = r.elfBytes ∧ a.sha256Hex = sha256Hex r.elfBytes ∧
      ArtifactBinding a r.insns r.optProg.rodata := by
  obtain ⟨t, ht, _, _, hl, _, _⟩ := compileEntrypointCertified_certifies_lower env entry opts r hc
  obtain ⟨hm, hi⟩ := CertifiedEndToEnd.strict_checks env entry opts r hc
  obtain ⟨a, he, hb⟩ := artifact_of_certifiedImage (checkCertifiedImage_sound r hi)
  exact ⟨t, a, ht, hl, hm, hi, he, hb.1.trans (congrArg sha256Hex he), hb⟩

/-- Output privacy covers lowering stack scratch and backend spills independently.
Every byte at or above the account-memory base remains observable. -/
def abiObservationInput (x : Input) : Input :=
  { x with privateRegion := fun addr => addr.toNat < STACK_MEM_HI.toNat ∨ x.privateRegion addr }

theorem abiObservationInput_account_visible {p ec hs x}
    (ha : RuntimeAdmissibility p ec hs x) (addr : Ptr) (haddr : ACC_MEM_LO.toNat ≤ addr.toNat) :
    ¬ (abiObservationInput x).privateRegion addr := by
  intro hp
  rcases hp with hlo | hprivate
  · have hgap : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
    omega
  · exact ha.account_visible addr haddr hprivate

/-- Checked compiler data suffices for exact loaded-image execution and fault freedom.
The source and runtime obligations are independent of any compiler environment equation. -/
theorem strict_runtime_outcome_of_checked
    {r : CertifiedCompileResult} {t : LowerEvidence} {f : Entrypoint}
    (hv : (if t.cursorScratch then
      LowerABIEndToEnd.validateLowerProgramABICursorScratch t.monoProg t.rodata r.rawProg t.lowerCert
    else
      LowerABIEndToEnd.validateLowerProgramABI t.monoProg t.rodata r.rawProg t.lowerCert) = true)
    (ho : OptimizeProofs.validateOptProgram r.rawProg r.optProg r.optCert = true)
    (hm : validateMachineProgram r.optProg r.entryCert r.helperCerts = true)
    (hg : CertifiedElf.checkCertifiedImage r = true)
    (he : r.insns = certifiedInsns r.optProg r.entryCert r.helperCerts)
    (hs : SourceCorrespondence f t.monoProg t.rodata)
    {x : Input} {s post : SvmState} {rc : UInt64}
    (hlower : CertifiedEndToEnd.LowerEvidence.RefinementConditions t r.rawProg (abiObservationInput x))
    (ha : RuntimeAdmissibility r.optProg r.entryCert r.helperCerts x)
    (hi : InputRep x s) (hr : SolanaM.runEntry (f x.ptr) s = (rc, post)) :
    ∃ a z, a.elfBytes = r.elfBytes ∧ ArtifactBinding a r.insns r.optProg.rodata ∧
      MachineHalts r.insns r.optProg.rodata x z ∧ z.retCode = rc ∧ z.finalHost = post.toMeta ∧
      (∀ addr, ACC_MEM_LO.toNat ≤ addr.toNat → z.finalMem addr = post.mem addr) ∧
      (∀ n, (machineRun r.insns r.optProg.rodata n (initState x)).status ≠ .trapped) ∧
      (∀ other, MachineHalts r.insns r.optProg.rodata x other → other = z) := by
  let xa := abiObservationInput x
  obtain ⟨priv, hl, hprivate⟩ : ∃ priv : Input → Ptr → Prop,
      LowerRefinesOutsideAt priv t.monoProg t.rodata r.rawProg xa ∧
      (∀ addr, priv xa addr → xa.privateRegion addr) := by
    rcases hlower with hlegacy | ⟨hpol, priv, hscratch, haccess, hprivate⟩
    · exact ⟨EmptyPrivate,
        lowerRefines_weaken (LowerEndToEnd.validateLowerProgram_sound _ _ _ _ hlegacy) _ xa,
        fun _ h => False.elim h⟩
    · have hv' : LowerABIEndToEnd.validateLowerProgramABI
          t.monoProg t.rodata r.rawProg t.lowerCert = true := by
        simpa [hpol] using hv
      exact ⟨priv, LowerABIEndToEnd.validateLowerProgramABI_sound_at _ _ _ _ priv xa hv' hscratch haccess,
        hprivate⟩
  obtain ⟨y, hy, hrep⟩ := hs xa s hi rc post hr
  have hsep : ∀ addr, ¬ xa.privateRegion addr →
      ¬ CombinedPrivate priv (fun _ => x.privateRegion) xa addr := by
    intro addr hvisible hp
    exact hp.elim (fun h => hvisible (hprivate addr h)) (fun h => hvisible (Or.inr h))
  obtain ⟨z, hz, hobs, _, _⟩ := compose_validated_lower_and_machine_obs
    (visible := fun _ addr => ¬ xa.privateRegion addr) hsep hl ho hm
    (machineAdmissible_of_runtime ha) hy
  have hz' : MachineHalts r.insns r.optProg.rodata x z := by
    rwa [he]
  have hout := hrep.transport
    ⟨hobs.1, hobs.2.1, fun addr hv => hobs.2.2 addr (hsep addr hv)⟩
  obtain ⟨a, hab, hb⟩ := artifact_of_certifiedImage (checkCertifiedImage_sound r hg)
  exact ⟨a, z, hab, hb, hz', hout.1, hout.2.1,
    fun addr had => hout.mem_eq addr (abiObservationInput_account_visible ha addr had),
    machineHalts_fault_free hz', fun other ho => machineHalts_deterministic _ _ _ _ _ ho hz'⟩

/-- Public strict compiler bridge. The reusable operational model discharges source correspondence.
Beyond strict certification of lowering ABI validation, optimizer validation, machine refinement,
and exact ELF bytes/SHA-256, full runtime refinement requires the explicit semantic
`LowerEvidence.RefinementConditions` and `RuntimeAdmissibility` premises. Strict mode replaces
conservative static spill pointer analysis with semantic runtime spill admissibility.
This theorem returns exact loaded-image identity, deterministic observations, and fault freedom.
-/
theorem strict_runtime_outcome
    (env : Lean.Environment) (entry : Lean.Name) (opts : CompileOptions) (r : CertifiedCompileResult)
    {t : LowerEvidence} {f : Entrypoint}
    (hc : compileEntrypointCertifiedStrict env entry opts = .ok r) (ht : r.lowerEvidence? = some t)
    (model : Ptr → SvmState → UInt64 × SvmState)
    (hlean : ∀ ptr s, SolanaM.runEntry (f ptr) s = model ptr s)
    (hmono : ∀ x, let result := model x.ptr (SvmState.ofMemMeta x.initMem x.hostState)
      ∃ y, MonoHalts t.monoProg t.rodata x y ∧
        ObsEq x ⟨result.1, result.2.mem, result.2.toMeta⟩ y)
    {x : Input} {s post : SvmState} {rc : UInt64}
    (hlower : CertifiedEndToEnd.LowerEvidence.RefinementConditions t r.rawProg (abiObservationInput x))
    (ha : RuntimeAdmissibility r.optProg r.entryCert r.helperCerts x)
    (hi : InputRep x s) (hr : SolanaM.runEntry (f x.ptr) s = (rc, post)) :
    ∃ a z, a.elfBytes = r.elfBytes ∧ ArtifactBinding a r.insns r.optProg.rodata ∧
      MachineHalts r.insns r.optProg.rodata x z ∧ z.retCode = rc ∧ z.finalHost = post.toMeta ∧
      (∀ addr, ACC_MEM_LO.toNat ≤ addr.toNat → z.finalMem addr = post.mem addr) ∧
      (∀ n, (machineRun r.insns r.optProg.rodata n (initState x)).status ≠ .trapped) ∧
      (∀ other, MachineHalts r.insns r.optProg.rodata x other → other = z) := by
  obtain ⟨ev, hev, _, _, hv, _, _⟩ := compileEntrypointCertified_certifies_lower env entry opts r hc
  have hevt : ev = t := Option.some.inj (hev.symm.trans ht)
  subst ev
  have ho := (compileEntrypointCertifiedWith_certifies_all .strict env entry opts r hc).2.1
  obtain ⟨hm, hg⟩ := CertifiedEndToEnd.strict_checks env entry opts r hc
  obtain ⟨c, hcore, _, hp, _, hec, hhs, hi', _, _, _, _, _, _⟩ :=
    compileEntrypointCertifiedWith_facts .strict env entry opts r hc
  have he : r.insns = certifiedInsns r.optProg r.entryCert r.helperCerts := by
    rw [hi', hp, hec, hhs]
    exact (compileEntrypointCertifiedCore_facts env entry c hcore).2.2.2.2.2.2.2
  exact strict_runtime_outcome_of_checked hv ho hm hg he
    (sourceCorrespondence_of_runEntry_refines model hlean hmono) hlower ha hi hr

/-- Cursor-aware strict compiler bridge for programs using `rawStackAlloc` alongside full ABI.
Preserves exact return code, all non-cursor host effects, every account byte, fault freedom,
and determinism without weakening `.exactHost` guarantees. -/
theorem strict_runtime_outcome_cursor
    (env : Lean.Environment) (entry : Lean.Name) (opts : CompileOptions) (r : CertifiedCompileResult)
    {t : LowerEvidence} {f : Entrypoint}
    (hc : compileEntrypointCertifiedStrict env entry opts = .ok r) (ht : r.lowerEvidence? = some t)
    (hcurFlag : t.cursorScratch = true)
    (hs : SourceCorrespondence f t.monoProg t.rodata)
    {x : Input} {s post : SvmState} {rc : UInt64}
    {priv : Input → Ptr → Prop}
    (hscratch : LowerABIEndToEnd.ReachableScratchAt priv
      ⟨t.monoProg, t.rodata, r.rawProg, t.lowerCert⟩ (abiObservationInput x))
    (haccess : ∀ st, LowerSemantics.MonoStepStar t.monoProg t.rodata
      (LowerSemantics.MonoState.init t.monoProg (abiObservationInput x)) st →
      LowerCursorDisplaced.BoundaryLoadsOutsidePrivate
        ⟨t.monoProg, t.rodata, r.rawProg, t.lowerCert⟩
        { abiObservationInput x with privateRegion := priv (abiObservationInput x) } st)
    (hfrontier : LowerABIEndToEnd.Cursor.ReachableFrontierAt
      ⟨t.monoProg, t.rodata, r.rawProg, t.lowerCert⟩ (abiObservationInput x))
    (hclock : LowerABIEndToEnd.ReachableDisplacedClockAt priv
      ⟨t.monoProg, t.rodata, r.rawProg, t.lowerCert⟩ (abiObservationInput x))
    (hprivate : ∀ addr, priv (abiObservationInput x) addr → (abiObservationInput x).privateRegion addr)
    (ha : RuntimeAdmissibility r.optProg r.entryCert r.helperCerts x)
    (hi : InputRep x s) (hr : SolanaM.runEntry (f x.ptr) s = (rc, post)) :
    ∃ a z, a.elfBytes = r.elfBytes ∧ ArtifactBinding a r.insns r.optProg.rodata ∧
      MachineHalts r.insns r.optProg.rodata x z ∧ z.retCode = rc ∧
      observeHost z.finalHost = observeHost post.toMeta ∧
      (∀ addr, ACC_MEM_LO.toNat ≤ addr.toNat → z.finalMem addr = post.mem addr) ∧
      (∀ n, (machineRun r.insns r.optProg.rodata n (initState x)).status ≠ .trapped) ∧
      (∀ other, MachineHalts r.insns r.optProg.rodata x other → other = z) := by
  obtain ⟨ev, hev, _, _, _, _, hcur⟩ := compileEntrypointCertified_certifies_lower env entry opts r hc
  have hevt : ev = t := Option.some.inj (hev.symm.trans ht)
  subst ev
  have ho := (compileEntrypointCertifiedWith_certifies_all .strict env entry opts r hc).2.1
  obtain ⟨hm, hg⟩ := CertifiedEndToEnd.strict_checks env entry opts r hc
  obtain ⟨c, hcore, _, hp, _, hec, hhs, hi', _, _, _, _, _, _⟩ :=
    compileEntrypointCertifiedWith_facts .strict env entry opts r hc
  have he : r.insns = certifiedInsns r.optProg r.entryCert r.helperCerts := by
    rw [hi', hp, hec, hhs]
    exact (compileEntrypointCertifiedCore_facts env entry c hcore).2.2.2.2.2.2.2
  let xa := abiObservationInput x
  have hl := hcur hcurFlag priv xa hscratch haccess hfrontier hclock
  obtain ⟨y, hy, hrep⟩ := hs xa s hi rc post hr
  obtain ⟨z, hz, hobs⟩ := compose_validated_lower_and_machine_cursor_obs
    (spillPriv := fun _ => x.privateRegion) hl ho hm (machineAdmissible_of_runtime ha) hy
  have hz' : MachineHalts r.insns r.optProg.rodata x z := by
    rwa [he]
  have hsep : ∀ addr, ¬ xa.privateRegion addr →
      ¬ CombinedPrivate priv (fun _ => x.privateRegion) xa addr := by
    intro addr hvisible hp
    exact hp.elim (fun h => hvisible (hprivate addr h)) (fun h => hvisible (Or.inr h))
  have hsourceObs : ObsEq xa ⟨rc, post.mem, post.toMeta⟩ y :=
    ⟨hrep.1.symm, hrep.2.1.symm, MemAgreeOutside.symm hrep.2.2⟩
  have hout : CursorObsEq xa ⟨rc, post.mem, post.toMeta⟩ z :=
    hsourceObs.cursor.trans ⟨hobs.1, hobs.2.1, fun addr hv => hobs.2.2 addr (hsep addr hv)⟩
  obtain ⟨a, hab, hb⟩ := artifact_of_certifiedImage (checkCertifiedImage_sound r hg)
  exact ⟨a, z, hab, hb, hz', hout.1.symm, hout.2.1.symm,
    fun addr had => (hout.2.2 addr (abiObservationInput_account_visible ha addr had)).symm,
    machineHalts_fault_free hz', fun other ho => machineHalts_deterministic _ _ _ _ _ ho hz'⟩

end LeanSVM.Compiler.CertifiedAdmissibility

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.CertifiedAdmissibility."


#print axioms LeanSVM.Compiler.CertifiedAdmissibility.validated_stackAlloc_runtime_observations
#print axioms LeanSVM.Compiler.CertifiedAdmissibility.strict_runtime_outcome_cursor
