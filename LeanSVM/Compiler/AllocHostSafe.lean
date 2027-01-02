/-
  LeanSVM.Compiler.AllocHostSafe (`lean-svm#173`): the host-safety check of a program with `alloc`: the log, clock,
  rent and memory calls, whose pointers the spill check passes, and the two program-address calls, whose arguments
  `PdaWitness.checkPdaArgs` follows.
-/
import LeanSVM.Compiler.HostSafeCert
import LeanSVM.Compiler.MemHostSafe
import LeanSVM.Compiler.PdaWitness

set_option autoImplicit false

namespace LeanSVM.Compiler.HostSafeCert

open LeanSVM SBPF Verify Compiler Proofs CompileProofs LowerObservation LowerProofs
open ProgramRefinement ProgramMachine ProgramEndToEnd ProgramBlockRefinement ProgramCallRefinement
open CertifiedAdmissibility ExecutionContract RuntimeFrameSafety SpillReachability
open RuntimeHostSafety RuntimeHostHandlers LowerSyscallFraming HostSafePrimitives RuntimeCpiPrivacy

def pdaSyscalls : List String := ["sol_create_program_address", "sol_try_find_program_address"]

/-- A program with `alloc` whose host calls are logs, the clock, the rent, the memory calls, the program-address calls
and calls to other programs. -/
def checkAllocSyscalls (p : Program) : Bool :=
  p.allocates && hasOnlySyscallsIn (staticHostSyscalls ++ memSyscalls ++ pdaSyscalls ++ ["sol_invoke_signed_c"]) p &&
    (p.rodata.size == 0 || !programUsesSyscall p "sol_invoke_signed_c")

/-- What the host-safety check asks about calls to other programs: at every reached one, the call reads the same from
any memory that differs on private bytes only. A program without such calls has this trivially
(`invokeSafe_of_noInvoke`). -/
def InvokeSafe (p : Program) (ec : FuncCert) (hs : List FuncCert) (x : Input) : Prop :=
  ∀ f fc d saved dst args ss D ir env,
    ReachD p ec hs x f fc d saved D (.stmts (.syscall dst "sol_invoke_signed_c" args :: ss)) ir env →
    ∀ machMem, MemAgreeOutside x.privateRegion ir.mem machMem →
      RuntimeHostSafety.HostRespectsPrivate x.privateRegion env.cpiHandler env.cpiReturnDataHandler →
      (∀ a, ¬ x.privateRegion a) ∨ (RuntimeHostSafety.Rejected (evalCallArgs ir args) ir.mem env ∧
        RuntimeHostSafety.Rejected (evalCallArgs ir args) machMem env) ∨ HostMemoryContract x.privateRegion env (evalCallArgs ir args) ir.mem machMem

theorem invokeSafe_of_noInvoke {p : Program} {ec : FuncCert} {hs : List FuncCert} {x : Input}
    (none : programUsesSyscall p "sol_invoke_signed_c" = false) : InvokeSafe p ec hs x := by
  intro f fc d saved dst args ss D ir env reach
  have used := programUsesSyscall_of_reach (reach_to_irReach reach.toReach)
  rw [none] at used
  cases used

theorem invokeSafe_of_private_empty {p : Program} {ec : FuncCert} {hs : List FuncCert} {x : Input}
    (empty : ∀ a, ¬ x.privateRegion a) : InvokeSafe p ec hs x :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => .inl empty

/-- A program with `alloc`. Where the clock and the rent are written, the spill check has checked (`sysvarPtrOk`), and
where the memory calls read and write too (`memArgsOk`); the arguments of the program-address calls are followed by
`checkPdaArgs`, which takes its input pointers from the spill certificate. -/
def checkHostSafeAlloc (fcert : FrameLayoutCert) (ec : FuncCert) (hs : List FuncCert) (initStackSp : Int)
    (scert : SpillProgCert) (p : Program) : Bool :=
  checkAllocSyscalls p && (hasOnlySyscallsIn (staticHostSyscalls ++ memSyscalls) p ||
    PdaWitness.checkPdaArgs (spillSites fcert ec hs initStackSp scert p PdaWitness.isPdaSym) p)

theorem syscallRodataOk_of_checkAllocSyscalls {fcert : FrameLayoutCert} {scert : SpillProgCert} {p : Program}
    {ec : FuncCert} {hs : List FuncCert} {initStackSp : Int} {x : Input}
    (hAlloc : checkAllocSyscalls p = true)
    (hProg : checkSpillProgFrame fcert ec hs initStackSp scert p = true) :
    SyscallRodataOk scert p x := by
  simp only [checkAllocSyscalls, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hAlloc
  obtain ⟨⟨allocates, only⟩, empty | calls⟩ := hAlloc
  · exact Or.inr (Or.inl empty)
  refine Or.inr (Or.inr (Or.inl ⟨checkSpillProgFrame_allocLo hProg allocates, fun _ _ sym _ _ _ _ hr => ?_⟩))
  have mem := syscall_sym_mem_of_hasOnlySyscallsIn only hr
  have other : sym ≠ "sol_invoke_signed_c" := by
    intro eq
    subst eq
    rw [programUsesSyscall_of_reach hr] at calls
    cases calls
  simp only [List.mem_append, List.mem_singleton, other, or_false] at mem
  rcases mem with (static | memory) | pda
  · exact Or.inr (List.mem_append_left pdaSyscalls static)
  · exact Or.inl (isMemSym_of_mem memory)
  · exact Or.inr (List.mem_append_right staticHostSyscalls pda)

/-- `HostSafePriv` of a program with `alloc`: the pointers are those the spill check passed. -/
theorem hostSafe_of_checkHostSafeAlloc {fcert : FrameLayoutCert} {scert : SpillProgCert} {p : Program}
    {ec : FuncCert} {hs : List FuncCert} {x : Input}
    (hAlloc : checkHostSafeAlloc fcert ec hs x.initStackSp.toNat scert p = true)
    (walk? : Option SpillWalkSpec) (hWalk : walk?.isSome = scert.useAccWalk)
    (hLay : checkFrameLayout fcert p = true) (hCert : checkCertFrames fcert ec hs = true)
    (hSpLo : STACK_MEM_LO.toNat + fcert.maxFrameBytes ≤ x.initStackSp.toNat)
    (hSpHi : x.initStackSp.toNat + 4096 * fcert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hProg : checkSpillProgFrame fcert ec hs x.initStackSp.toNat scert p = true)
    (hPrivEq : x.privateRegion = frameSpillPrivate p fcert ec hs x.initStackSp)
    (hInit : SpillTransfer.SpillEnvModels (x.initStackSp.toNat : Int) scert.frameLo
      scert.entry.summary.calleeEntry
      (initFuncIRState p.entry [x.ptr] x.initMem x.initStackSp x.rodataBase p.rodata) walk?)
    (hZero : scert.allocLo.isSome = true → loadBytes x.initMem stackCell .b8 = 0)
    (invoke : InvokeSafe p ec hs x) :
    HostSafePriv p ec hs x.privateRegion x := by
  simp only [checkHostSafeAlloc, checkAllocSyscalls, Bool.and_eq_true] at hAlloc
  intro f fc d saved dst sym args ss D ir env hr hActive hD machMem agree handler
  have allowed := syscall_sym_mem_of_hasOnlySyscallsIn hAlloc.1.1.2 (reach_to_irReach hr.toReach)
  have some := checkSpillProgFrame_allocLo hProg hAlloc.1.1.1
  have pda : PdaWitness.isPdaSym sym = true → SyscallArgsSafe D (ProgramEndToEnd.ActiveAndSaved fc ir.stackPtr saved)
      x.privateRegion sym (evalCallArgs ir args) env ir.mem machMem := by
    intro isPda
    refine PdaWitness.pdaArgs_safe_of_spill walk? hWalk ?_ hLay hCert hSpLo hSpHi hProg hPrivEq hInit hZero some
      hr isPda hActive hD (fun _ h => Or.inl h) agree
    refine (Bool.or_eq_true _ _ |>.mp hAlloc.2).resolve_left fun static => ?_
    have mem := syscall_sym_mem_of_hasOnlySyscallsIn static (reach_to_irReach hr.toReach)
    simp only [PdaWitness.isPdaSym, Bool.or_eq_true, beq_iff_eq] at isPda
    rcases isPda with rfl | rfl
    · simp [staticHostSyscalls, memSyscalls] at mem
    · simp [staticHostSyscalls, memSyscalls] at mem
  have apart : ∀ n, sysvarSlotBytes? sym = .some n →
      (evalCallArgs ir args).1.toNat + n ≤ 2 ^ 64 ∧
      BufferSeparated (evalCallArgs ir args).1 n (ProgramEndToEnd.ActiveAndSaved fc ir.stackPtr saved) := by
    intro n len
    obtain ⟨_, below, away⟩ := reach_syscall_writes_apart walk? hWalk hLay hCert hSpLo hSpHi hProg hPrivEq hInit
      hZero some hr len
    have cell : stackCell.toNat = 8590196728 := by decide
    refine ⟨by omega, fun a inside => ?_⟩
    have at_ : (evalCallArgs ir args).1 + UInt64.ofNat (a.toNat - (evalCallArgs ir args).1.toNat) = a := by
      have := a.toNat_lt
      have lo := inside.1
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt
        (show a.toNat - (evalCallArgs ir args).1.toNat < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    have := away (a.toNat - (evalCallArgs ir args).1.toNat) (by have := inside.1; have := inside.2; omega)
    rwa [at_] at this
  by_cases isMem : isMemSym sym = true
  · have away := reach_mem_apart walk? hWalk hLay hCert hSpLo hSpHi hProg hPrivEq hInit hZero hr isMem
      (Or.inl some)
    exact memArgs_safe isMem (away.mono fun a h => .inl (hD a h)) (away.mono fun a h => .inl (hD a (hActive a h)))
  have other : (sym ∈ memSyscalls) = False := eq_false fun h => isMem (isMemSym_of_mem h)
  simp only [List.mem_append, other, or_false] at allowed
  simp only [staticHostSyscalls, pdaSyscalls, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at allowed
  rcases allowed with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · trivial
  · trivial
  · exact fun _ _ _ => apart 40 rfl
  · exact fun _ _ _ => apart 24 rfl
  · exact pda rfl
  · exact pda rfl
  · exact invoke f fc d saved dst args ss D ir env hr machMem (fun a no => agree a fun h => no (hD a h)) handler

end LeanSVM.Compiler.HostSafeCert

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.HostSafeCert.checkHostSafeAlloc"
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.HostSafeCert.syscallRodataOk_of_checkAllocSyscalls"
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.HostSafeCert.hostSafe_of_checkHostSafeAlloc"
