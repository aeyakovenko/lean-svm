/- Concrete spill separation for one syscall-free input, including helper calls and loop back edges. -/
import LeanSVM.Compiler.ReplayInput

set_option autoImplicit false
namespace LeanSVM.Compiler.ReplaySpills
open LeanSVM SBPF Proofs LowerObservation LowerProofs ProgramRefinement ProgramMachine
open ProgramBlockRefinement ProgramCallRefinement ProgramEndToEnd CertifiedAdmissibility
open RuntimeFrameSafety SpillReachability CompileProofs ExecutionContract

/-- Check every touched byte against the union of reachable spill intervals. -/
private def access (visible : Ptr → Bool) (ir : IRState) (s : Stmt) : Bool :=
  let span (p : Ptr) (w : MemSize) := (List.range (memSizeNat w)).all fun k => visible (p + UInt64.ofNat k)
  match s with
  | .load w _ r off | .store w r off _ | .storeImm w r off _ =>
    span (ir.vregs r + signExt16 off) w
  | .loadStack w _ off | .storeStack w off _ | .storeStackImm w off _ =>
    span (ir.stackPtr + signExt16 off) w
  | .rodataLoad w _ r off n =>
    let p := rodataAddr ir.rodataBase w off (ir.vregs r)
    span p w && loadBytes ir.mem p w == rodataLoadVal ir.rodataBytes w off n (ir.vregs r)
  | _ => true

/-- A bounded traversal of the operational reachability rules. The production evaluator
    supplies both the post-call state and the state at the block terminator. -/
private def audit (p : Program) (visible : Ptr → Bool) (enter : String → Ptr → Bool) :
    Nat → Func → Location → IRState → Host → Bool
  | 0, _, _, _, _ => false
  | n+1, f, .block bid, ir, env =>
    match findBlock? f.blocks.toList bid with
    | none => false
    | some b =>
      audit p visible enter n f (.stmts b.stmts.toList) ir env &&
      match evalIRProgBlocks.evalIRProgStmts p solanaSyscallSem n b.stmts.toList ir env with
      | none => false
      | some (ir', env') =>
        match evalIRTerm b.term ir' with
        | .ret _ => true
        | .trap => false
        | .jump tgt args =>
          match findBlock? f.blocks.toList tgt with
          | none => false
          | some tb => audit p visible enter n f (.block tgt) (bindBlockParams tb.params args ir') env'
  | _+1, _, .stmts [], _, _ => true
  | n+1, f, .stmts (s :: ss), ir, env =>
    access visible ir s &&
    (match evalIRStmt s ir with
      | none => true
      | some ir' => audit p visible enter n f (.stmts ss) ir' env) &&
    match s with
    | .call dst name args =>
      match findHelper? p.helpers.toList name with
      | none => false
      | some hf =>
        let init := initFuncIRState hf (args.toList.map ir.vregs) ir.mem (ir.stackPtr + 4096)
          ir.rodataBase ir.rodataBytes
        enter hf.name (ir.stackPtr + 4096) && audit p visible enter n hf (.block 0) init env &&
        match evalIRProgBlocks p solanaSyscallSem hf n 0 init env with
        | .stuck => false
        | .halted rv mem' env' => audit p visible enter n f (.stmts ss) (retState ir dst rv mem') env'
    | _ => true

private theorem audit_reachable {p x f loc ir env v enter n} (sys : hasNoSyscalls p = true)
    (root : audit p v enter n p.entry (.block 0)
      (initFuncIRState p.entry [x.ptr] x.initMem x.initStackSp x.rodataBase p.rodata) x.hostState = true)
    (hr : IRReach p x f loc ir env) : ∃ k, audit p v enter k f loc ir env = true := by
  induction hr with
  | entry => exact ⟨n, root⟩
  | syscall hr _ => exact (noSyscalls_unreachable sys hr).elim
  | body _ hb ih =>
    obtain ⟨_ | k, h⟩ := ih
    · cases h
    simp only [audit, hb, Bool.and_eq_true] at h
    exact ⟨k, h.1⟩
  | plain _ he ih =>
    obtain ⟨_ | k, h⟩ := ih
    · cases h
    simp only [audit, he, Bool.and_eq_true] at h
    exact ⟨k, h.1.2⟩
  | callee _ hf _ ih =>
    obtain ⟨_ | k, h⟩ := ih
    · cases h
    simp only [audit, hf, Bool.and_eq_true] at h
    exact ⟨k, h.2.1.2⟩
  | @resume _ _ _ _ _ _ _ _ fuel _ _ _ _ hf _ he ih =>
    obtain ⟨_ | k, h⟩ := ih
    · cases h
    simp only [audit, hf, Bool.and_eq_true] at h
    have step := h.2.2
    split at step
    · cases step
    rename_i ev
    have a := (evalIRProgBlocks_fuel_mono p solanaSyscallSem k _ (Nat.le_max_left k fuel)).1 _ _ _ _ _ _ _ ev
    have b := (evalIRProgBlocks_fuel_mono p solanaSyscallSem fuel _ (Nat.le_max_right k fuel)).1 _ _ _ _ _ _ _ he
    cases a.symm.trans b
    exact ⟨k, step⟩
  | @jump _ _ _ _ _ fuel _ _ _ _ _ _ hb he ht htb _ ih =>
    obtain ⟨_ | k, h⟩ := ih
    · cases h
    simp only [audit, hb, Bool.and_eq_true] at h
    have step := h.2
    split at step
    · cases step
    rename_i ev
    have a := (evalIRProgBlocks_fuel_mono p solanaSyscallSem k _ (Nat.le_max_left k fuel)).2 _ _ _ _ _ ev
    have b := (evalIRProgBlocks_fuel_mono p solanaSyscallSem fuel _ (Nat.le_max_right k fuel)).2 _ _ _ _ _ he
    cases a.symm.trans b
    exact ⟨k, by simpa only [ht, htb] using step⟩

open LowerReachSafety LowerSemantics LowerCertificate CertifiedEmission CertifiedElf OptimizeProofs

private def fromEntry (p : Program) (x : Input) (fuel : Nat) (v : Ptr → Bool)
    (enter : String → Ptr → Bool) : Bool :=
  audit p v enter fuel p.entry (.block 0)
    (initFuncIRState p.entry [x.ptr] x.initMem x.initStackSp x.rodataBase p.rodata) x.hostState

private def outside (sp : Ptr) (fc : FuncCert) (a : Ptr) : Bool :=
  decide ((a.toNat : Int) < (sp.toNat : Int) - fcTotal fc ∨
    (sp.toNat : Int) - fcBase fc ≤ (a.toNat : Int))

/-- Only spill slots of helpers actually invoked can invalidate a run. -/
private def clean (p : Program) (x : Input) (fuel : Nat) (sp : Ptr) (fc : FuncCert) : Bool :=
  decide (fcTotal fc ≤ 4096) && (decide (fcTotal fc ≤ fcBase fc) ||
    fromEntry p x fuel (outside sp fc) (fun _ _ => true))

/-- Force at most one whole-run separation check per helper and depth, even in a loop. -/
private def table (p : Program) (x : Input) (fuel : Nat) (hs : List FuncCert) (depth : Nat) :=
  (List.range (depth + 1)).map fun d =>
    let sp := x.initStackSp + 4096 * UInt64.ofNat d
    (sp, hs.map fun hc => (hc.func.name, Thunk.mk fun _ => clean p x fuel sp hc))

private def enterFrame (rows : List (Ptr × List (String × Thunk Bool))) (name : String) (sp : Ptr) : Bool :=
  rows.any fun row => row.1 == sp && row.2.all fun hc => hc.1 != name || hc.2.get

/-- Only bytes of reached spill slots can be private. Reachability uses no assumptions
    about the input's private-region annotation. -/
private def hidden (p : Program) (x : Input) (ec : FuncCert) (hs : List FuncCert) (a : Ptr) : Prop :=
  backendPrivate a ∧ ∃ region f fc d saved loc ir env,
    Reach p ec hs {x with privateRegion := region} f fc d saved loc ir env ∧
    fcTotal fc ≤ ir.stackPtr.toNat ∧ inFrameSpill ir.stackPtr (fcBase fc) (fcTotal fc) a

def check (p : Program) (layout : FrameLayoutCert) (ec : FuncCert) (hs : List FuncCert)
    (fuel : Nat) (x : Input) : Bool :=
  x.initStackSp == sbpfInitStackSp && x.ptr == ACC_MEM_LO &&
    checkFrameLayout layout p && checkCertFrames layout ec hs && hasNoSyscalls p &&
    ((List.range p.rodata.size).all fun k => x.initMem (x.rodataBase + UInt64.ofNat k) == rodataByte p.rodata k) &&
    clean p x fuel x.initStackSp ec &&
    fromEntry p x fuel (fun _ => true) (enterFrame (table p x fuel hs layout.maxDepth))

private theorem reach_clean {p x fuel ec hs depth f fc d saved loc ir env}
    (sys : hasNoSyscalls p = true) (entry : clean p x fuel x.initStackSp ec = true)
    (root : fromEntry p x fuel (fun _ => true) (enterFrame (table p x fuel hs depth)) = true)
    (hr : Reach p ec hs x f fc d saved loc ir env) :
    clean p x fuel (x.initStackSp + 4096 * UInt64.ofNat d) fc = true := by
  induction hr with
  | entry => simpa using entry
  | body _ _ ih | plain _ _ ih | syscall _ _ ih | resume _ _ _ _ ih | jump _ _ _ _ _ _ ih => exact ih
  | callee hr hf _ hmem hname _ =>
    obtain ⟨_ | n, good⟩ := audit_reachable sys root (reach_to_irReach hr)
    · cases good
    simp only [audit, hf, Bool.and_eq_true] at good
    obtain ⟨_, hrw, ok⟩ := List.any_eq_true.mp good.2.1.1
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp hrw
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_map, List.all_eq_true] at ok
    have active := ok.2 _ hmem
    simpa [Thunk.get, hname, ok.1, reach_stackPtr hr, stackPtr_step] using active

private theorem reach_disjoint {p x fuel ec hs depth f s ss ir env}
    (sys : hasNoSyscalls p = true) (entry : clean p x fuel x.initStackSp ec = true)
    (root : fromEntry p x fuel (fun _ => true) (enterFrame (table p x fuel hs depth)) = true)
    (hr : IRReach p x f (.stmts (s :: ss)) ir env) :
    stmtMemDisjointFromSpills (hidden p x ec hs) ir s := by
  have atStmt : ∀ v enter, fromEntry p x fuel v enter = true → access v ir s = true := by
    intro v enter h
    obtain ⟨_ | n, good⟩ := audit_reachable sys h hr
    · cases good
    simp only [audit, Bool.and_eq_true] at good
    exact good.1.1
  have all : ∀ a, hidden p x ec hs a → ∃ v, access v ir s = true ∧ v a = false := by
    rintro a ⟨_, reg, _, fc, _, _, _, ir', _, reached, lo, spill⟩
    have hc := reach_clean (x := {x with privateRegion := reg}) sys entry root reached
    rw [← reach_stackPtr reached] at hc
    simp only [clean, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hc
    obtain ⟨lt, al, ah⟩ := inFrameSpill_bounds_gen lo ir'.stackPtr.toNat_lt hc.1 spill
    exact ⟨_, atStmt _ _ (hc.2.resolve_left (Nat.not_le.mpr lt)),
      by simp [outside, show ¬ (_ ∨ _) from not_or.mpr ⟨Int.not_lt.mpr al, Int.not_le.mpr ah⟩]⟩
  have h := atStmt _ _ root
  cases s
  all_goals simp only [access, stmtMemDisjointFromSpills, List.all_eq_true, List.mem_range,
    Bool.and_eq_true, beq_iff_eq] at all h ⊢
  all_goals try trivial
  all_goals try refine ⟨?_, h.2⟩
  all_goals intro k hk ha
  all_goals obtain ⟨v, hv, bad⟩ := all _ ha
  all_goals first | exact Bool.noConfusion (bad.symm.trans (hv k hk))
                  | exact Bool.noConfusion (bad.symm.trans (hv.1 k hk))

private theorem check_sound {p layout ec hs fuel x} (h : check p layout ec hs fuel x = true)
    (priv : x.privateRegion = hidden p x ec hs) :
    RuntimeAdmissibility p ec hs x := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨sp, ptr⟩, frame⟩, certs⟩, sys⟩, mirror⟩, entry⟩, root⟩ := h
  obtain ⟨depth, size, _⟩ := checkFrameLayout_parts frame
  have b := sbpfInitStackSp_frame_bounds size depth
  rw [← sp] at b
  have ecSize : fcTotal ec ≤ layout.maxFrameBytes := by
    simp only [checkCertFrames, Bool.and_eq_true, decide_eq_true_eq] at certs
    exact certs.1
  have hmin : 4096 ≤ x.initStackSp.toNat := sp ▸ (by decide : 4096 ≤ sbpfInitStackSp.toNat)
  refine RuntimeAdmissibility.ofGlobal (sp ▸ sbpfInitStackSp_geometry.2.2)
    (by omega) (by omega) hmin (ptr ▸ Nat.le_refl _)
    (fun a ha hp => backendPrivate_account_visible a ha (show hidden p x ec hs a from priv ▸ hp).1) mirror ?_
    (fun _ _ _ _ _ _ _ _ hr => priv ▸ reach_disjoint sys entry root (reach_to_irReach hr))
    (fun _ _ _ _ _ _ _ _ _ _ hr => noSyscalls_unreachable sys (reach_to_irReach hr))
  intro f fc d saved loc ir env hr
  obtain ⟨nw, lo, hi, back, sep⟩ := reach_frame_disjoint frame certs b.1 b.2 hr
  refine ⟨reach_stackPtr hr, Nat.lt_of_le_of_lt (reach_depth_bound frame hr) depth, nw, lo, hi, ?_, sep⟩
  intro a ha
  rw [priv]
  exact ⟨back a ha, _, _, _, _, _, _, _, _, hr, by omega, ha⟩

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
      (∀ exec, LoaderAgreement exec → exec elf x z) ∧
      y.retCode = z.retCode ∧ observeHost y.finalHost = observeHost z.finalHost ∧
      ∀ a : Ptr, ACC_MEM_LO.toNat ≤ a.toNat → y.finalMem a = z.finalMem a := by
  simp only [replay, Option.filter_eq_some_iff, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨src, ⟨⟨⟨⟨⟨hi, labels⟩, base⟩, ho⟩, hm⟩, checked⟩⟩ := h
  have image := checkElfImage_sound _ _ _ hi
  let x' := {x with privateRegion := hidden p x ec hs}
  have adm := check_sound (p := p) (layout := layout) (ec := ec) (hs := hs) (x := x') (fuel := fuel) checked rfl
  obtain ⟨mono, z, hir, rc, host, mem⟩ := ReplayInput.replay_sound src ho
  obtain ⟨w, halt, eq⟩ := validateMachineProgram_sound p ec hs x' z hm (machineAdmissible_of_runtime adm) hir
  exact ⟨image, mono, w, halt, fun _ load => load _ _ _ _ _ image labels base halt,
    rc.trans eq.1, host.trans (congrArg observeHost eq.2.1),
    fun a ha => (mem a ha).trans (eq.2.2 a (adm.account_visible a ha))⟩

end LeanSVM.Compiler.ReplaySpills
open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.ReplaySpills.")
