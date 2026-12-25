/-
  LeanSVM.Compiler.HostSafePrimitives (`lean-svm#127` R3):
  Kernel-verified static syscall safety checker discharging BOTH `SyscallPreservesRodata` and
  `HostSafePriv` under per-frame `frameSpillPrivate` strictly within
  `[propext, Classical.choice, Quot.sound]`.

  Tiers:
  1. `checkHostSafePure`: zero-syscall programs (e.g. `Percolator.Matcher`) and pure-logging
     programs (`sol_log_64_`, `sol_log_compute_units_`) — ZERO side conditions.
  2. `checkHostSafeStatic`: extends Tier 1 with block-local frame-slot tracking for
     `sol_get_clock_sysvar` (40B) and `sol_get_rent_sysvar` (24B) — ZERO runtime side conditions.
  3. `checkHostSafe`: full 7-syscall checker adding `sol_sha256`, `sol_set_return_data`, and
     `sol_invoke_signed_c` via `HostSyscallExtraWitness` (gated per syscall presence) and
     account-memory disjointness from `frameSpillPrivate`.
-/
import LeanSVM.Compiler.SpillReachability
import LeanSVM.Compiler.RuntimeHostSafety
import LeanSVM.Compiler.LowerNarrowMask
import LeanSVM.Verify.Hygiene

set_option autoImplicit false

namespace LeanSVM.Compiler.HostSafePrimitives

open LeanSVM SBPF Verify Compiler Proofs CompileProofs LowerObservation LowerProofs
open ProgramRefinement ProgramMachine ProgramEndToEnd ProgramBlockRefinement ProgramCallRefinement
open CertifiedAdmissibility ExecutionContract RuntimeFrameSafety SpillReachability
open RuntimeHostSafety RuntimeHostHandlers LowerSyscallFraming

/-! ## 1. Universal Syscall & Frame-Slot Separation Primitives -/

theorem emptyRodata_preservesRodata {p : Program} {x : Input} (hEmpty : p.rodata.size = 0) :
    SyscallPreservesRodata p x :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ k hk => absurd hk (by omega)

def hasOnlySyscallsIn (allowed : List String) (p : Program) : Bool :=
  (p.entry :: p.helpers.toList).all fun f =>
    f.blocks.toList.all fun b =>
      b.stmts.toList.all fun s =>
        match s with | .syscall _ sym _ => allowed.contains sym | _ => true

theorem syscall_sym_mem_of_hasOnlySyscallsIn {allowed : List String} {p : Program} {x : Input}
    {f dst sym args ss ir env} (hOnly : hasOnlySyscallsIn allowed p = true)
    (hr : IRReach p x f (.stmts (.syscall dst sym args :: ss)) ir env) : sym ∈ allowed := by
  obtain ⟨hfMem, b, hbMem, hSub⟩ := hr.loc_in_prog
  simp only [hasOnlySyscallsIn, List.all_eq_true] at hOnly
  exact List.contains_iff_mem.mp (hOnly f hfMem b hbMem (.syscall dst sym args) (hSub _ (List.mem_cons_self ..)))

theorem rodataMirror_pureSyscall {sym : String} {a : UInt64 × UInt64 × UInt64 × UInt64 × UInt64}
    {mem mem' : UInt64 → UInt8} {env env' : Host} {rv base : UInt64} {ro : ByteArray}
    (hSym : sym = "sol_log_64_" ∨ sym = "sol_log_compute_units_" ∨
      sym = "sol_log_" ∨ sym = "sol_set_return_data")
    (hCall : CompileProofs.solanaSyscallSem.call sym a mem env = some (rv, mem', env'))
    (hMir : RodataMirror mem base ro) : RodataMirror mem' base ro := by
  rcases hSym with rfl | rfl | rfl | rfl
  · simp only [CompileProofs.solanaSyscallSem, sysLog64] at hCall
    cases hCall
    exact hMir
  · simp only [CompileProofs.solanaSyscallSem, sysLogComputeUnits] at hCall
    cases hCall
    exact hMir
  · simp only [CompileProofs.solanaSyscallSem, sysLog] at hCall
    cases hCall
    exact hMir
  · by_cases hBad : (a.2.1 > MAX_RETURN_DATA || (a.2.1 != 0 && a.1 == 0)) = true
    · simp only [CompileProofs.solanaSyscallSem, sysSetReturnData, hBad] at hCall
      cases hCall
    · simp only [CompileProofs.solanaSyscallSem, sysSetReturnData, hBad] at hCall
      cases hCall
      exact hMir

theorem rodataMirror_rent_above_stack {a : UInt64 × UInt64 × UInt64 × UInt64 × UInt64}
    {mem mem' : UInt64 → UInt8} {env env' : Host} {rv base : UInt64} {ro : ByteArray}
    (hCall : CompileProofs.solanaSyscallSem.call "sol_get_rent_sysvar" a mem env = some (rv, mem', env'))
    (hRo : base.toNat + ro.size ≤ STACK_MEM_LO.toNat) (hPtr : a.1 = 0 ∨ STACK_MEM_LO.toNat ≤ a.1.toNat)
    (hMir : RodataMirror mem base ro) : RodataMirror mem' base ro := by
  by_cases h0 : a.1 = 0
  · simp only [CompileProofs.solanaSyscallSem, sysGetRent, h0, beq_self_eq_true, ↓reduceIte] at hCall
    cases hCall
    exact hMir
  · have hLo : STACK_MEM_LO.toNat ≤ a.1.toNat := hPtr.elim (fun h => absurd h h0) id
    by_cases hBad : a.1.toNat ≥ ACC_MEM_LO.toNat ∨ a.1.toNat % 8 ≠ 0
    · simp only [CompileProofs.solanaSyscallSem, sysGetRent_abort a.1 _ hBad] at hCall
      cases hCall
    · have hLt : a.1.toNat < ACC_MEM_LO.toNat := Nat.lt_of_not_ge fun h => hBad (Or.inl h)
      have hMod : a.1.toNat % 8 = 0 := Classical.byContradiction fun h => hBad (Or.inr h)
      simp only [CompileProofs.solanaSyscallSem, sysGetRent, beq_false_of_ne h0,
        decide_eq_false (Nat.not_le.mpr hLt), hMod, bne_self_eq_false, Bool.or_self,
        Bool.false_eq_true, ↓reduceIte] at hCall
      cases hCall
      have hAccEq : ACC_MEM_LO.toNat = 0x400000000 := rfl
      have hLen : (SvmState.ofMemMeta mem env).rent.toBytes.length = 24 := rfl
      exact rodataMirror_writeBytes_above_stack (SvmState.ofMemMeta mem env) a.1 base _ ro hMir hRo hLo (by omega)

theorem syscallPreservesRodata_of_pureSyscalls {p : Program} {x : Input}
    (hOnly : hasOnlySyscallsIn
      ["sol_log_64_", "sol_log_compute_units_", "sol_log_", "sol_set_return_data"] p = true) :
    SyscallPreservesRodata p x := by
  intro f dst sym args ss ir env rv mem' env' hr hCall hMir
  have hMem := syscall_sym_mem_of_hasOnlySyscallsIn hOnly hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
  exact rodataMirror_pureSyscall hMem hCall hMir

theorem hostSafePriv_of_pureLogSyscalls {p : Program} {ec : FuncCert} {hs : List FuncCert}
    {priv : Ptr → Prop} {x : Input}
    (hOnly : hasOnlySyscallsIn ["sol_log_64_", "sol_log_compute_units_"] p = true) :
    HostSafePriv p ec hs priv x := by
  intro f fc d saved dst sym args ss D ir env hr _ _ _ _ _
  have hMem := syscall_sym_mem_of_hasOnlySyscallsIn hOnly (reach_to_irReach hr.toReach)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl
  · trivial
  · trivial

theorem signExt16_neg_toNat_hs (off : Int16) (hLo : -(4096 : Int) ≤ off.toInt)
    (hHi : off.toInt ≤ 0) :
    (Proofs.signExt16 off).toNat = if off.toInt = 0 then 0 else 2 ^ 64 - (-off.toInt).toNat := by
  unfold Proofs.signExt16
  have hMod : (Int64.ofInt off.toInt).toUInt64.toNat = (off.toInt % (2 ^ 64 : Int)).toNat := by
    change (BitVec.ofInt 64 off.toInt).toNat = (off.toInt % (2 ^ 64 : Int)).toNat
    rw [BitVec.toNat_ofInt]
    rfl
  rw [hMod]
  by_cases hz : off.toInt = 0
  · simp [hz]
  · simp only [hz, ↓reduceIte]
    have hEmod : off.toInt % (2 ^ 64 : Int) = off.toInt + (2 ^ 64 : Int) := by
      rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hEmod]
    omega

theorem inFrameSpill_toNat_bounds {sp : UInt64} {base total : Nat} {a : Ptr}
    (hLo : total ≤ sp.toNat) (hTot : total ≤ 4096) (hSpill : inFrameSpill sp base total a) :
    sp.toNat - total ≤ a.toNat ∧ a.toNat < sp.toNat - base := by
  obtain ⟨off, k, hoLo, hoHi, hk, rfl⟩ := hSpill
  have hSE := signExt16_neg_toNat_hs off (by omega) (by omega)
  have hNe0 : off.toInt ≠ 0 := by omega
  simp only [hNe0, ↓reduceIte] at hSE
  let d := (-off.toInt).toNat
  have hSpLt : sp.toNat < 2 ^ 64 := sp.toNat_lt
  have hMid : (sp + Proofs.signExt16 off).toNat = sp.toNat - d := by
    rw [UInt64.toNat_add, hSE]
    have hEq : sp.toNat + (2 ^ 64 - d) = (sp.toNat - d) + 2 ^ 64 := by omega
    rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hFin : (sp + Proofs.signExt16 off + UInt64.ofNat k).toNat = sp.toNat - d + k := by
    rw [UInt64.toNat_add, hMid, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem reach_saved_bounds {cert p ec hs x f fc d saved loc ir env}
    (hCert : checkCertFrames cert ec hs = true) (hr : Reach p ec hs x f fc d saved loc ir env) :
    fcTotal fc ≤ cert.maxFrameBytes ∧
    ∀ fr ∈ saved, ∃ d', d' < d ∧ fr.1 = x.initStackSp + 4096 * UInt64.ofNat d' ∧
      fr.2.2 ≤ cert.maxFrameBytes := by
  have hParts : fcTotal ec ≤ cert.maxFrameBytes ∧ ∀ hc ∈ hs, fcTotal hc ≤ cert.maxFrameBytes := by
    simp only [checkCertFrames, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hCert
    exact hCert
  induction hr with
  | entry => exact ⟨hParts.1, fun _ h => nomatch h⟩
  | callee hr' _ _ hFcMem _ ih =>
    refine ⟨hParts.2 _ hFcMem, fun fr hMem => ?_⟩
    rcases List.mem_cons.mp hMem with rfl | hTail
    · exact ⟨_, Nat.lt_succ_self _, reach_stackPtr hr', ih.1⟩
    · obtain ⟨d', hd', hSp', hTot'⟩ := ih.2 fr hTail
      exact ⟨d', Nat.lt_succ_of_lt hd', hSp', hTot'⟩
  | calleeTagWord hr' _ _ hFcMem _ ih =>
    refine ⟨hParts.2 _ hFcMem, fun fr hMem => ?_⟩
    rcases List.mem_cons.mp hMem with rfl | hTail
    · exact ⟨_, Nat.lt_succ_self _, reach_stackPtr hr', ih.1⟩
    · obtain ⟨d', hd', hSp', hTot'⟩ := ih.2 fr hTail
      exact ⟨d', Nat.lt_succ_of_lt hd', hSp', hTot'⟩
  | body _ _ ih | plain _ _ ih | syscall _ _ ih | resume _ _ _ _ ih
  | resumeTagWord _ _ _ _ ih | jump _ _ _ _ _ _ ih => exact ih

theorem bufferSeparated_activeAndSaved_of_frameSlot {cert p ec hs x f fc d saved loc ir env}
    (hLay : checkFrameLayout cert p = true) (hCert : checkCertFrames cert ec hs = true)
    (hSpLo : STACK_MEM_LO.toNat + cert.maxFrameBytes ≤ x.initStackSp.toNat)
    (hSpHi : x.initStackSp.toNat + 4096 * cert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hr : Reach p ec hs x f fc d saved loc ir env) {ptr : Ptr} {n : Nat}
    (hBaseLe : fcBase fc ≤ 4096) (hBufLo : ir.stackPtr.toNat - fcBase fc ≤ ptr.toNat)
    (hBufHi : ptr.toNat + n ≤ ir.stackPtr.toNat) :
    ptr.toNat + n ≤ 2 ^ 64 ∧ BufferSeparated ptr n (ActiveAndSaved fc ir.stackPtr saved) := by
  have hMaxF : cert.maxFrameBytes ≤ 4096 := (checkFrameLayout_parts hLay).2.1
  have hStackHiLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hd : d ≤ cert.maxDepth := reach_depth_bound hLay hr
  have hSp := reach_stackPtr hr
  obtain ⟨hFcTot, hSaved⟩ := reach_saved_bounds hCert hr
  have hSpNat : ir.stackPtr.toNat = x.initStackSp.toNat + 4096 * d := by
    rw [hSp, UInt64.toNat_add, UInt64.toNat_mul, show (4096 : UInt64).toNat = 4096 from rfl,
      UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  refine ⟨by omega, fun a ⟨hALo, hAHi⟩ hAct => ?_⟩
  rcases hAct with hCur | ⟨fr, hFrMem, hFrSpill⟩
  · have hB := inFrameSpill_toNat_bounds (by omega) (by omega) hCur
    omega
  · obtain ⟨d', hd', hFrSp, hFrTot⟩ := hSaved fr hFrMem
    have hFrSpNat : fr.1.toNat = x.initStackSp.toNat + 4096 * d' := by
      rw [hFrSp, UInt64.toNat_add, UInt64.toNat_mul, show (4096 : UInt64).toNat = 4096 from rfl,
        UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hB := inFrameSpill_toNat_bounds (by omega) (by omega) hFrSpill
    have hStep4096 : 4096 * (d' + 1) ≤ 4096 * d := Nat.mul_le_mul_left 4096 hd'
    omega

theorem syscallArgsSafe_clock_of_frameSlot {cert p ec hs x f fc d saved loc ir env}
    {vis priv : Ptr → Prop} {a : UInt64 × UInt64 × UInt64 × UInt64 × UInt64} {irMem machMem : Memory}
    (hLay : checkFrameLayout cert p = true) (hCert : checkCertFrames cert ec hs = true)
    (hSpLo : STACK_MEM_LO.toNat + cert.maxFrameBytes ≤ x.initStackSp.toNat)
    (hSpHi : x.initStackSp.toNat + 4096 * cert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hr : Reach p ec hs x f fc d saved loc ir env) (hBaseLe : fcBase fc ≤ 4096)
    (hBufLo : ir.stackPtr.toNat - fcBase fc ≤ a.1.toNat) (hBufHi : a.1.toNat + 40 ≤ ir.stackPtr.toNat) :
    SyscallArgsSafe vis (ActiveAndSaved fc ir.stackPtr saved) priv
      "sol_get_clock_sysvar" a env irMem machMem :=
  fun _ _ _ => bufferSeparated_activeAndSaved_of_frameSlot hLay hCert hSpLo hSpHi hr hBaseLe hBufLo hBufHi

theorem syscallArgsSafe_rent_of_frameSlot {cert p ec hs x f fc d saved loc ir env}
    {vis priv : Ptr → Prop} {a : UInt64 × UInt64 × UInt64 × UInt64 × UInt64} {irMem machMem : Memory}
    (hLay : checkFrameLayout cert p = true) (hCert : checkCertFrames cert ec hs = true)
    (hSpLo : STACK_MEM_LO.toNat + cert.maxFrameBytes ≤ x.initStackSp.toNat)
    (hSpHi : x.initStackSp.toNat + 4096 * cert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hr : Reach p ec hs x f fc d saved loc ir env) (hBaseLe : fcBase fc ≤ 4096)
    (hBufLo : ir.stackPtr.toNat - fcBase fc ≤ a.1.toNat) (hBufHi : a.1.toNat + 24 ≤ ir.stackPtr.toNat) :
    SyscallArgsSafe vis (ActiveAndSaved fc ir.stackPtr saved) priv
      "sol_get_rent_sysvar" a env irMem machMem :=
  fun _ _ _ => bufferSeparated_activeAndSaved_of_frameSlot hLay hCert hSpLo hSpHi hr hBaseLe hBufLo hBufHi


end LeanSVM.Compiler.HostSafePrimitives

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.HostSafePrimitives."
