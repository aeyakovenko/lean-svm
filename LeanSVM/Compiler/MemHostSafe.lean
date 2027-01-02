/-
  LeanSVM.Compiler.MemHostSafe (`lean-svm#329`): the host-safety check of a program that calls `sol_memset_`,
  `sol_memcpy_` or `sol_memcmp_`. The spill check has checked their pointers and their count (`memArgsOk`): what they
  read and write lies in the input or in a stack buffer. So it is no saved register, not the stack
  cell, and not `.rodata`.
-/
import LeanSVM.Compiler.HostSafeCert
import LeanSVM.Compiler.LowerReachBoundary
import LeanSVM.Compiler.StrictElfDischarge

set_option autoImplicit false

namespace LeanSVM.Compiler.HostSafeCert

open LeanSVM SBPF Verify Compiler Proofs CompileProofs LowerObservation LowerProofs
open ProgramRefinement ProgramMachine ProgramEndToEnd ProgramBlockRefinement ProgramCallRefinement
open CertifiedAdmissibility ExecutionContract RuntimeFrameSafety SpillReachability
open RuntimeHostSafety RuntimeHostHandlers LowerSyscallFraming HostSafePrimitives RuntimeCpiPrivacy

def memSyscalls : List String := ["sol_memset_", "sol_memcpy_", "sol_memcmp_"]

theorem isMemSym_of_mem {sym : String} (h : sym ∈ memSyscalls) : isMemSym sym = true := by
  simp only [memSyscalls, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  all_goals rfl

private theorem visible {R : Ptr → Prop} {w : UInt64} {n : Nat} (h : SpanApart R w n) :
    BytesVisible R w n :=
  LowerReachEndToEnd.bytesVisible_of_bounds h.1 h.2

private theorem separated {R : Ptr → Prop} {w : UInt64} {n : Nat} (h : SpanApart R w n) :
    BufferSeparated w n R := by
  intro a inside bad
  have := h.away bad
  have lo := inside.1
  have hi := inside.2
  unfold Away at this
  omega

/-- A memory call whose spans are apart from the private bytes has safe arguments. -/
theorem memArgs_safe {vis prot priv : Ptr → Prop} {sym : String} {a : Args} {env : Host} {irMem machMem : Memory}
    (isMem : isMemSym sym = true) (see : MemApart vis sym a) (keep : MemApart prot sym a) :
    SyscallArgsSafe vis prot priv sym a env irMem machMem := by
  simp only [isMemSym, Bool.or_eq_true, beq_iff_eq] at isMem
  rcases isMem with (rfl | rfl) | rfl
  · rintro q bad ⟨j, hj, rfl⟩
    exact (show SpanApart prot a.1 a.2.2.1.toNat from keep).2 j hj bad
  · have source : SpanApart vis a.2.1 a.2.2.1.toNat := see.2
    have target : SpanApart prot a.1 a.2.2.1.toNat := keep.1
    exact fun _ _ => ⟨visible source, target.1, separated target⟩
  · have sources : SpanApart vis a.1 a.2.2.1.toNat ∧ SpanApart vis a.2.1 a.2.2.1.toNat := see.2
    have target : SpanApart prot a.2.2.2.1 4 := keep.1
    exact fun _ => ⟨visible sources.1, visible sources.2, separated target⟩

/-- A program without `alloc`, and without locals in a frame, whose host calls are logs, the clock, the rent and the
memory calls. -/
def checkHostSafeMem (p : Program) : Bool :=
  hasOnlySyscallsIn (staticHostSyscalls ++ memSyscalls) p && checkClockRentInFrame p &&
    (p.entry :: p.helpers.toList).all fun f => f.stackAllocBytes == 0

private theorem noLocals {p : Program} {x : Input} {f : Func} {loc ir env}
    (all : ((p.entry :: p.helpers.toList).all fun f => f.stackAllocBytes == 0) = true)
    (hr : IRReach p x f (.stmts loc) ir env) : f.stackAllocBytes = 0 := by
  simpa using List.all_eq_true.mp all f hr.loc_in_prog.1

theorem syscallRodataOk_of_checkHostSafeMem {fcert : FrameLayoutCert} {scert : SpillProgCert} {p : Program}
    {x : Input} (hMem : checkHostSafeMem p = true) (hLay : checkFrameLayout fcert p = true)
    (hSpLo : STACK_MEM_LO.toNat + fcert.maxFrameBytes ≤ x.initStackSp.toNat)
    (hSpHi : x.initStackSp.toNat + 4096 * fcert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hRoBound : x.rodataBase.toNat + p.rodata.size ≤ STACK_MEM_LO.toNat) : SyscallRodataOk scert p x := by
  simp only [checkHostSafeMem, Bool.and_eq_true] at hMem
  refine Or.inr (Or.inr (Or.inr fun f dst sym args ss ir env rv mem' env' hr => ?_))
  rcases List.mem_append.1 (syscall_sym_mem_of_hasOnlySyscallsIn hMem.1.1 hr) with static | mem
  · exact .inr fun hCall hMir => staticCall_mirror hMem.1.2 hLay hSpLo hSpHi hRoBound static hr hCall hMir
  · exact .inl ⟨isMemSym_of_mem mem, noLocals hMem.2 hr⟩

/-- `HostSafePriv` of a program without `alloc` that makes memory calls, at a top-level input. -/
theorem hostSafe_of_checkHostSafeMem {p : Program} {ec : FuncCert} {hs : List FuncCert} {fcert : FrameLayoutCert}
    {scert : SpillProgCert} {entryParam : VReg} {x : Input} {s : SvmState}
    (hMem : checkHostSafeMem p = true) (lay : checkFrameLayout fcert p = true)
    (certs : checkCertFrames fcert ec hs = true) (hMatch : checkCertAllocMatch p ec hs = true)
    (spill : checkSpillProgFrame fcert ec hs (sbpfInitStackSp.toNat : Int) scert p = true)
    (params : p.entry.params = #[entryParam])
    (env : scert.entry.summary.calleeEntry = { entries := [(entryParam, .inputPtr 0 0)] })
    (contract : RuntimeInputContract x s) (spEq : x.initStackSp = sbpfInitStackSp)
    (priv : x.privateRegion = frameSpillPrivate p fcert ec hs x.initStackSp) :
    HostSafePriv p ec hs (frameSpillPrivate p fcert ec hs x.initStackSp) x := by
  rw [← priv]
  simp only [checkHostSafeMem, Bool.and_eq_true] at hMem
  have l := lay
  simp only [checkFrameLayout, Bool.and_eq_true, decide_eq_true_eq] at l
  have bounds := sbpfInitStackSp_frame_bounds l.1.1.2 l.1.1.1
  obtain ⟨walk?, hWalk, hInit⟩ := StrictElfDischarge.exists_initSpill (p := p) (scert := scert) (x := x) params env
    contract.serializedValid contract.ptrEq contract.inputRep.1
  intro f fc d saved dst sym args ss D ir env hr hActive hD machMem _ _
  rcases List.mem_append.1 (syscall_sym_mem_of_hasOnlySyscallsIn hMem.1.1 (reach_to_irReach hr.toReach)) with
    static | mem
  · exact staticCall_safe hMem.1.2 lay certs hMatch (spEq ▸ bounds.1) (spEq ▸ bounds.2) static hr.toReach
  have isMem := isMemSym_of_mem mem
  have apart := reach_mem_apart walk? hWalk lay certs (spEq ▸ bounds.1) (spEq ▸ bounds.2) (spEq ▸ spill) priv hInit
    (fun _ => contract.stackZero) hr isMem (Or.inr (noLocals hMem.2 (reach_to_irReach hr.toReach)))
  exact memArgs_safe isMem (apart.mono fun a h => .inl (hD a h)) (apart.mono fun a h => .inl (hD a (hActive a h)))

end LeanSVM.Compiler.HostSafeCert

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.HostSafeCert.memArgs_safe"
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.HostSafeCert.syscallRodataOk_of_checkHostSafeMem"
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.HostSafeCert.hostSafe_of_checkHostSafeMem"
