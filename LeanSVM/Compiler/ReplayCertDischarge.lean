/- LeanSVM.Compiler.ReplayCertDischarge (`#110` H2a):
   Direct-ABI `FullReplayCertificate.toChainRefines` bridge (matching
   `FullCursorReplayCertificate.toChainRefines`) plus universal `SyscallPreservesRodata`
   and `HostSafePriv` discharge lemmas for pure-log, clock/rent stack-buffer, and
   empty-`.rodata` programs with active backend spills (`spillCount ≥ 1`). -/
import LeanSVM.Compiler.StrictElfDischargeCursor

set_option autoImplicit false

namespace LeanSVM.Compiler.ReplayCertDischarge

open LeanSVM SBPF Verify Compiler LowerObservation LowerSource LowerSemantics EntrypointSemantics
open LowerProofs LowerCertificate LowerScratchObs LowerABIEndToEnd LowerCursorDisplaced
open LowerStackAlloc ProgramRefinement ProgramMachine ProgramEndToEnd ProgramBlockRefinement
open ProgramCallRefinement CertifiedElf CertifiedEmission CertifiedAdmissibility
open CertificateSHA256 CertificateSHA256Chunks ExecutionContract RuntimeFrameSafety
open SpillReachability RuntimeHostSafety RuntimeHostHandlers LowerSyscallFraming
open LowerProgramReplay LowerFactsReplay OptimizeReplay MachineReplay ElfReplay
open LowerReachSafety LowerReachAlloc LowerReachClock LowerReachEndToEnd
open StrictElfDischarge StrictElfDischargeCursor

/-! ## 1. Direct-ABI `FullReplayCertificate` → `LeanSVM.Svm.ChainRefines` Closure -/

private theorem machineHalts_with_privateRegion {insns : Array Insn} {rodata : ByteArray}
    {x : Input} {z : Output} {priv : Ptr → Prop}
    (h : MachineHalts insns rodata { x with privateRegion := priv } z) :
    MachineHalts insns rodata x z := by
  rcases h with ⟨s0, sN, hIn, hRun, hOut⟩
  exact ⟨s0, sN, hIn, hRun, hOut⟩

/-- Every per-frame spill-private address of a valid direct-ABI `FullReplayCertificate`
    lies strictly below `ACC_MEM_LO`. -/
theorem FullReplayCertificate.directSpillPriv_below_acc (c : FullReplayCertificate) :
    ∀ addr : UInt64,
      directSpillPriv c.optReplay.optProg c.frameCert c.machineReplay sbpfInitStackSp addr →
      addr.toNat < ACC_MEM_LO.toNat := by
  have hL := c.hFrameLayout
  simp only [checkFrameLayout, Bool.and_eq_true, decide_eq_true_eq] at hL
  have hB := sbpfInitStackSp_frame_bounds hL.1.1.2 hL.1.1.1
  intro addr hP
  exact Nat.lt_trans (frameSpillPrivate_subset_backendPrivate hL.1.1.2 c.hCertFrames hB.1 hB.2 hP).2
    (by decide)

/-- Core refinement step for direct-ABI `FullReplayCertificate`: produces the halting symbolic
    sBPF machine execution with exact return code, host state, account-memory agreement,
    trap-freedom, and determinism. -/
theorem FullReplayCertificate.machineHalts_of_runEntry {P : Input → SvmState → Prop}
    (hImpl : ∀ x s, P x s → RuntimeInputContract x s)
    (hAbi : ∀ x s, P x s → P (abiObservationInput x) s)
    (c : FullReplayCertificate) (dispatch : Entrypoint)
    (hSource : SourceCorrespondenceOn P dispatch c.lowerReplay.monoProg c.lowerReplay.rodata)
    {x : Input} {s post : SvmState} {rc : UInt64}
    (hP : P x s) (hSp : x.initStackSp = sbpfInitStackSp)
    (hPriv : x.privateRegion = directSpillPriv c.optReplay.optProg c.frameCert c.machineReplay
      x.initStackSp)
    (hRodata : RodataMirror x.initMem x.rodataBase c.optReplay.optProg.rodata)
    (hRoBound : x.rodataBase.toNat + c.optReplay.optProg.rodata.size ≤ STACK_MEM_LO.toNat)
    (hCpiPriv : HostRespectsPrivate (directSpillPriv c.optReplay.optProg c.frameCert
      c.machineReplay x.initStackSp) x.hostState.cpiHandler x.hostState.cpiReturnDataHandler)
    (hLower : CertifiedEndToEnd.LowerEvidence.RefinementConditions
      c.toLowerEvidence c.lowerReplay.target (abiObservationInput x))
    (hr : SolanaM.runEntry (dispatch x.ptr) s = (rc, post)) :
    ∃ z, MachineHalts c.machineReplay.whole c.optReplay.optProg.rodata x z ∧
      z.retCode = rc ∧ z.finalHost = post.toMeta ∧
      (∀ addr, ACC_MEM_LO.toNat ≤ addr.toNat → z.finalMem addr = post.mem addr) ∧
      (∀ n, (machineRun c.machineReplay.whole c.optReplay.optProg.rodata n (initState x)).status ≠
        .trapped) ∧
      (∀ other, MachineHalts c.machineReplay.whole c.optReplay.optProg.rodata x other →
        other = z) := by
  have hContract := hImpl x s hP
  have ha := c.toRuntimeAdmissibility hContract hSp hPriv hRodata hRoBound hCpiPriv
  let xa := abiObservationInput x
  have hContractAbi := runtimeInputContract_abiObservation hContract
  obtain ⟨y, hy, hrep⟩ := hSource xa s hContractAbi.inputRep (hAbi x s hP) rc post hr
  obtain ⟨priv, hl, hprivate⟩ : ∃ priv : Input → Ptr → Prop,
      LowerScratchObs.LowerRefinesOutsideAt priv c.lowerReplay.monoProg c.lowerReplay.rodata
        c.lowerReplay.target xa ∧ (∀ addr, priv xa addr → xa.privateRegion addr) := by
    rcases hLower with hlegacy | ⟨_, priv, hscratch, haccess, hprivate⟩
    · exact ⟨LowerScratchObs.EmptyPrivate,
        LowerScratchObs.lowerRefines_weaken
          (LowerEndToEnd.validateLowerProgram_sound _ _ _ _ hlegacy) _ xa, fun _ h => False.elim h⟩
    · exact ⟨priv, c.lowerReplay.direct_sound_checked priv xa hscratch haccess, hprivate⟩
  have hsep : ∀ addr, ¬ xa.privateRegion addr →
      ¬ LowerScratchObs.CombinedPrivate priv (fun _ => x.privateRegion) xa addr := fun _ hv hp =>
    hp.elim (fun h => hv (hprivate _ h)) (fun h => hv (Or.inr h))
  obtain ⟨z, hz, hobs, _, _⟩ := LowerScratchObs.compose_validated_lower_and_machine_obs
    (visible := fun _ addr => ¬ xa.privateRegion addr) hsep hl
    (c.hOptLink ▸ c.optReplay.validate) (c.hMachLink ▸ c.machineReplay.validateMachineProgram)
    (machineAdmissible_of_runtime ha) hy
  have hInsns : c.machineReplay.whole = certifiedInsns c.optReplay.optProg
      c.machineReplay.entryReplay.fc (c.machineReplay.helperReplays.map (·.fc)) :=
    c.hMachLink ▸ c.machineReplay.hWhole
  have hz' : MachineHalts c.machineReplay.whole c.optReplay.optProg.rodata x z := by rwa [hInsns]
  have hout := hrep.transport ⟨hobs.1, hobs.2.1, fun addr hv => hobs.2.2 addr (hsep addr hv)⟩
  exact ⟨z, hz', hout.1, hout.2.1,
    fun addr had => hout.mem_eq addr (abiObservationInput_account_visible ha addr had),
    machineHalts_fault_free hz', fun other ho => machineHalts_deterministic _ _ _ _ _ ho hz'⟩

/-- **DIRECT-ABI AUDIT-SURFACE BRIDGE (`FullReplayCertificate.toChainRefines`)**: discharges
    the compiler-validator-free `LeanSVM.Svm.ChainRefines` theorem directly from a closed
    direct-ABI `FullReplayCertificate`, `ElfReplay.assemble_of_replay`, and `assemble_sound`. -/
theorem FullReplayCertificate.toChainRefines (c : FullReplayCertificate)
    (dispatch : Entrypoint) (cpiTcb : VerifyCpiHandler → Prop)
    (hUniq : SBPF.AssembleBridge.uniqueLabels (SBPF.AssembleBridge.labelNames c.machineReplay.whole.toList) = true)
    (hRegs : c.machineReplay.whole.toList.all SBPF.RawDecoder.insnRegsFit4 = true)
    (hCall32 : SBPF.AssembleBridge.callOffsetsFitInt32
      (SBPF.AssembleBridge.collectLabelsFrom c.machineReplay.whole.toList [] 0).1
      c.machineReplay.whole.toList 0 = true)
    (hSys : SBPF.AssembleBridge.noSyscallCollision c.machineReplay.whole = true)
    (hRoBound : (if c.optReplay.optProg.rodata.size > 0 then (8 : UInt64) else 0).toNat +
      c.optReplay.optProg.rodata.size ≤ STACK_MEM_LO.toNat)
    (hCpiPriv : ∀ cpi, cpiTcb cpi →
      HostRespectsPrivate
        (directSpillPriv c.optReplay.optProg c.frameCert c.machineReplay sbpfInitStackSp)
        cpi (fun _ _ => none))
    (hSource : SourceCorrespondenceOn RuntimeInputContract dispatch c.lowerReplay.monoProg
      c.lowerReplay.rodata)
    (hLower : ∀ (x : Input) (s : SvmState),
      RuntimeInputContract x s → x.initStackSp = sbpfInitStackSp →
      CertifiedEndToEnd.LowerEvidence.RefinementConditions
        c.toLowerEvidence c.lowerReplay.target (abiObservationInput x))
    (hErrNz : ∀ (x : Input) (s : SvmState) (errCode : UInt64) (post : SvmState),
      RuntimeInputContract x s → dispatch ACC_MEM_LO s = .err errCode post → errCode ≠ 0) :
    LeanSVM.Svm.ChainRefines c.elfBytes c.elfReplay.textChunk.bytes c.optReplay.optProg.rodata
      (if c.optReplay.optProg.rodata.size > 0 then 8 else 0) cpiTcb dispatch := by
  let priv := directSpillPriv c.optReplay.optProg c.frameCert c.machineReplay sbpfInitStackSp
  let roBase : UInt64 := if c.optReplay.optProg.rodata.size > 0 then 8 else 0
  have mkRun : ∀ (s : SvmState) (x : Input) (rc : UInt64) (post : SvmState),
      LeanSVM.Svm.ChainExecSpec c.optReplay.optProg.rodata roBase cpiTcb s x →
      SolanaM.runEntry (dispatch x.ptr) s = (rc, post) →
      ∃ z : Output, MachineHalts c.machineReplay.whole c.optReplay.optProg.rodata x z ∧
        z.retCode = rc ∧ AccMemEq (machineSvmState z) post := by
    intro s x rc post hExec hRun
    obtain ⟨ch, pId, metas, signers, ix, cpi, hsEq, hRic, hSp, hRo, hMir, hCpi⟩ := hExec
    let x' : Input := { x with privateRegion := priv }
    have hRic' : RuntimeInputContract x' s :=
      hRic.with_privateRegion priv (FullReplayCertificate.directSpillPriv_below_acc c)
    have hHostEq : x.hostState = s.toMeta := hRic.inputRep.2.2
    have hCpiEq : x'.hostState.cpiHandler = cpi := by
      change x.hostState.cpiHandler = cpi
      rw [hHostEq, hsEq]
      rfl
    have hRetEq : x'.hostState.cpiReturnDataHandler = fun _ _ => none := by
      change x.hostState.cpiReturnDataHandler = fun _ _ => none
      rw [hHostEq, hsEq]
      rfl
    have hPrivEq : x'.privateRegion = directSpillPriv c.optReplay.optProg c.frameCert c.machineReplay
        x'.initStackSp := by
      change priv = directSpillPriv c.optReplay.optProg c.frameCert c.machineReplay x.initStackSp
      rw [hSp]
    have hCpiPriv' : HostRespectsPrivate
        (directSpillPriv c.optReplay.optProg c.frameCert c.machineReplay x'.initStackSp)
        x'.hostState.cpiHandler x'.hostState.cpiReturnDataHandler := by
      rw [hCpiEq, hRetEq]
      change HostRespectsPrivate (directSpillPriv c.optReplay.optProg c.frameCert
        c.machineReplay x.initStackSp) cpi (fun _ _ => none)
      rw [hSp]
      exact hCpiPriv cpi hCpi
    obtain ⟨z, hHalts, hRc, _, hMem, _, _⟩ :=
      FullReplayCertificate.machineHalts_of_runEntry (fun _ _ h => h)
        (fun _ _ h => runtimeInputContract_abiObservation h)
        c dispatch hSource hRic' hSp hPrivEq (hRo ▸ hMir) (hRo ▸ hRoBound) hCpiPriv'
        (hLower x' s hRic' hSp) hRun
    exact ⟨z, machineHalts_with_privateRegion hHalts, hRc, fun addr hLo => hMem addr hLo⟩
  exact LeanSVM.Svm.ChainRefines.of_assembledMachine
    (asm := { bytes := c.elfReplay.textChunk.bytes, insnCount := c.elfReplay.textChunk.endPc })
    c.hReadback (ElfReplay.assemble_of_replay c.elfReplay) hUniq hRegs hCall32 hSys
    (fun s x post hExec hDisp => by
      have ⟨_, _, _, _, _, _, _, hRic, _, _, _, _⟩ := hExec
      have hRun : SolanaM.runEntry (dispatch x.ptr) s = (0, post) := by
        unfold SolanaM.runEntry
        rw [hRic.ptrEq, hDisp]
      exact mkRun s x 0 post hExec hRun)
    (fun s x errCode post hExec hDisp => by
      have ⟨_, _, _, _, _, _, _, hRic, _, _, _, _⟩ := hExec
      have hNz : errCode ≠ 0 := hErrNz x s errCode post hRic hDisp
      have hBeq : (errCode == 0) = false := beq_false_of_ne hNz
      have hRun : SolanaM.runEntry (dispatch x.ptr) s = (errCode, post) := by
        unfold SolanaM.runEntry
        rw [hRic.ptrEq, hDisp]
        simp only [hBeq, Bool.false_eq_true, ↓reduceIte]
      exact mkRun s x errCode post hExec hRun)

/-! ## 2. Universal `SyscallPreservesRodata` & `HostSafePriv` Discharge Kit -/

/-- Any program with empty `.rodata` (`p.rodata.size = 0`) trivially preserves `RodataMirror`. -/
theorem emptyRodata_preservesRodata {p : Program} {x : Input} (hEmpty : p.rodata.size = 0) :
    SyscallPreservesRodata p x :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ k hk => absurd hk (by omega)

/-- Computable syntactic check that every `.syscall` in `p` has its symbol in `allowed`. -/
def hasOnlySyscallsIn (allowed : List String) (p : Program) : Bool :=
  (p.entry :: p.helpers.toList).all fun f =>
    f.blocks.toList.all fun b =>
      b.stmts.toList.all fun s =>
        match s with
        | .syscall _ sym _ => allowed.contains sym
        | _ => true

/-- Any reachable `.syscall` in a program satisfying `hasOnlySyscallsIn allowed p = true`
    calls a symbol in `allowed`. -/
theorem syscall_sym_mem_of_hasOnlySyscallsIn {allowed : List String} {p : Program} {x : Input}
    {f dst sym args ss ir env}
    (hOnly : hasOnlySyscallsIn allowed p = true)
    (hr : IRReach p x f (.stmts (.syscall dst sym args :: ss)) ir env) :
    sym ∈ allowed := by
  obtain ⟨hfMem, b, hbMem, hSub⟩ := hr.loc_in_prog
  simp only [hasOnlySyscallsIn, List.all_eq_true] at hOnly
  have hC := hOnly f hfMem b hbMem (.syscall dst sym args) (hSub _ (List.mem_cons_self ..))
  exact List.contains_iff_mem.mp hC

/-- Pure-logging / return-data-setting syscalls do not modify memory and preserve `RodataMirror`. -/
theorem rodataMirror_pureSyscall {sym : String}
    {a : UInt64 × UInt64 × UInt64 × UInt64 × UInt64}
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

/-- `sol_get_rent_sysvar` with either null or stack output pointer preserves `RodataMirror`
    below `STACK_MEM_LO`. -/
theorem rodataMirror_rent_above_stack {a : UInt64 × UInt64 × UInt64 × UInt64 × UInt64}
    {mem mem' : UInt64 → UInt8} {env env' : Host} {rv base : UInt64} {ro : ByteArray}
    (hCall : CompileProofs.solanaSyscallSem.call "sol_get_rent_sysvar" a mem env = some (rv, mem', env'))
    (hRo : base.toNat + ro.size ≤ STACK_MEM_LO.toNat)
    (hPtr : a.1 = 0 ∨ STACK_MEM_LO.toNat ≤ a.1.toNat)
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
      exact rodataMirror_writeBytes_above_stack (SvmState.ofMemMeta mem env) a.1 base _ ro
        hMir hRo hLo (by omega)

/-- Any program whose only syscalls are pure logging / return-data calls preserves any `.rodata`. -/
theorem syscallPreservesRodata_of_pureSyscalls {p : Program} {x : Input}
    (hOnly : hasOnlySyscallsIn
      ["sol_log_64_", "sol_log_compute_units_", "sol_log_", "sol_set_return_data"] p = true) :
    SyscallPreservesRodata p x := by
  intro f dst sym args ss ir env rv mem' env' hr hCall hMir
  have hMem := syscall_sym_mem_of_hasOnlySyscallsIn hOnly hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
  exact rodataMirror_pureSyscall hMem hCall hMir

/-- Universal `HostSafePriv` discharge for programs whose only syscalls are `sol_log_64_` and
    `sol_log_compute_units_` (works with arbitrary active backend spills `spillCount ≥ 1`). -/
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

/-! ## 3. Per-Frame Stack-Buffer Separation for `sol_get_clock_sysvar` & `sol_get_rent_sysvar` -/

private theorem signExt16_neg_toNat_local (off : Int16) (hLo : -(4096 : Int) ≤ off.toInt)
    (hHi : off.toInt ≤ -8) :
    (Proofs.signExt16 off).toNat = 2 ^ 64 - (-off.toInt).toNat := by
  unfold Proofs.signExt16
  have hMod : (Int64.ofInt off.toInt).toUInt64.toNat =
      (off.toInt % (2 ^ 64 : Int)).toNat := by
    change (BitVec.ofInt 64 off.toInt).toNat = (off.toInt % (2 ^ 64 : Int)).toNat
    rw [BitVec.toNat_ofInt]
    rfl
  rw [hMod]
  have hEmod : off.toInt % (2 ^ 64 : Int) = off.toInt + (2 ^ 64 : Int) := by
    rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
  rw [hEmod]
  omega

/-- Exact byte-address range of any spill byte in `inFrameSpill sp base total`. -/
theorem inFrameSpill_toNat_bounds {sp : UInt64} {base total : Nat} {a : Ptr}
    (hLo : total ≤ sp.toNat) (hTot : total ≤ 4096) (hSpill : inFrameSpill sp base total a) :
    sp.toNat - total ≤ a.toNat ∧ a.toNat < sp.toNat - base := by
  obtain ⟨off, k, hoLo, hoHi, hk, rfl⟩ := hSpill
  have hSE := signExt16_neg_toNat_local off (by omega) (by omega)
  let d := (-off.toInt).toNat
  have hSpLt : sp.toNat < 2 ^ 64 := sp.toNat_lt
  have hMid : (sp + Proofs.signExt16 off).toNat = sp.toNat - d := by
    rw [UInt64.toNat_add, hSE]
    change (sp.toNat + (2 ^ 64 - d)) % 2 ^ 64 = sp.toNat - d
    have hEq : sp.toNat + (2 ^ 64 - d) = (sp.toNat - d) + 2 ^ 64 := by omega
    rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hkMod : k % 2 ^ 64 = k := Nat.mod_eq_of_lt (by omega)
  have hFin : (sp + Proofs.signExt16 off + UInt64.ofNat k).toNat = sp.toNat - d + k := by
    rw [UInt64.toNat_add, hMid, UInt64.toNat_ofNat', hkMod]
    exact Nat.mod_eq_of_lt (by omega)
  omega

/-- Every saved caller frame in a `Reach` state has stack pointer at strictly smaller depth `d' < d`,
    with `fr.1 = x.initStackSp + 4096 * d'` and `fr.2.2 ≤ cert.maxFrameBytes`. -/
theorem reach_saved_bounds {cert p ec hs x f fc d saved loc ir env}
    (hCert : checkCertFrames cert ec hs = true)
    (hr : Reach p ec hs x f fc d saved loc ir env) :
    fcTotal fc ≤ cert.maxFrameBytes ∧
    ∀ fr ∈ saved, ∃ d', d' < d ∧ fr.1 = x.initStackSp + 4096 * UInt64.ofNat d' ∧
      fr.2.2 ≤ cert.maxFrameBytes := by
  have hParts : fcTotal ec ≤ cert.maxFrameBytes ∧ ∀ hc ∈ hs, fcTotal hc ≤ cert.maxFrameBytes := by
    simp only [checkCertFrames, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hCert
    exact hCert
  induction hr with
  | entry =>
    exact ⟨hParts.1, fun _ h => nomatch h⟩
  | callee hr' _ _ hFcMem _ ih =>
    refine ⟨hParts.2 _ hFcMem, fun fr hMem => ?_⟩
    rcases List.mem_cons.mp hMem with rfl | hTail
    · exact ⟨_, Nat.lt_succ_self _, reach_stackPtr hr', ih.1⟩
    · obtain ⟨d', hd', hSp', hTot'⟩ := ih.2 fr hTail
      exact ⟨d', Nat.lt_succ_of_lt hd', hSp', hTot'⟩
  | body _ _ ih | plain _ _ ih | syscall _ _ ih | resume _ _ _ _ ih | jump _ _ _ _ _ _ ih =>
    exact ih

/-- Any stack buffer `[ptr, ptr + n)` inside the current frame's local allocation region
    `[ir.stackPtr - fcBase fc, ir.stackPtr)` is automatically `BufferSeparated` from
    `ActiveAndSaved fc ir.stackPtr saved` at arbitrary call depth `d`. -/
theorem bufferSeparated_activeAndSaved_of_frameSlot {cert p ec hs x f fc d saved loc ir env}
    (hLay : checkFrameLayout cert p = true) (hCert : checkCertFrames cert ec hs = true)
    (hSpLo : STACK_MEM_LO.toNat + cert.maxFrameBytes ≤ x.initStackSp.toNat)
    (hSpHi : x.initStackSp.toNat + 4096 * cert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hr : Reach p ec hs x f fc d saved loc ir env)
    {ptr : Ptr} {n : Nat}
    (hBaseLe : fcBase fc ≤ 4096)
    (hBufLo : ir.stackPtr.toNat - fcBase fc ≤ ptr.toNat)
    (hBufHi : ptr.toNat + n ≤ ir.stackPtr.toNat) :
    ptr.toNat + n ≤ 2 ^ 64 ∧ BufferSeparated ptr n (ActiveAndSaved fc ir.stackPtr saved) := by
  have hMaxF : cert.maxFrameBytes ≤ 4096 := (checkFrameLayout_parts hLay).2.1
  have hStackHiLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hd : d ≤ cert.maxDepth := reach_depth_bound hLay hr
  have hSp := reach_stackPtr hr
  obtain ⟨hFcTot, hSaved⟩ := reach_saved_bounds hCert hr
  have hNoWrap : x.initStackSp.toNat + 4096 * d < 2 ^ 64 := by omega
  have hSpNat : ir.stackPtr.toNat = x.initStackSp.toNat + 4096 * d := by
    rw [hSp, UInt64.toNat_add, UInt64.toNat_mul,
      show (4096 : UInt64).toNat = 4096 from rfl, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (show d < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show 4096 * d < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (by omega)]
  refine ⟨by omega, fun a hBuf hAct => ?_⟩
  obtain ⟨hALo, hAHi⟩ := hBuf
  rcases hAct with hCur | ⟨fr, hFrMem, hFrSpill⟩
  · have hB := inFrameSpill_toNat_bounds (by omega) (by omega) hCur
    omega
  · obtain ⟨d', hd', hFrSp, hFrTot⟩ := hSaved fr hFrMem
    have hFrSpNat : fr.1.toNat = x.initStackSp.toNat + 4096 * d' := by
      rw [hFrSp, UInt64.toNat_add, UInt64.toNat_mul,
        show (4096 : UInt64).toNat = 4096 from rfl, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (show d' < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show 4096 * d' < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (by omega)]
    have hB := inFrameSpill_toNat_bounds (by omega) (by omega) hFrSpill
    have hStep4096 : 4096 * (d' + 1) ≤ 4096 * d := Nat.mul_le_mul_left 4096 hd'
    omega

/-- Reusable `SyscallArgsSafe` discharger for `sol_get_clock_sysvar` targeting a 40-byte slot
    in the current frame's local stack allocation region `[ir.stackPtr - fcBase fc, ir.stackPtr)`. -/
theorem syscallArgsSafe_clock_of_frameSlot {cert p ec hs x f fc d saved loc ir env}
    {vis priv : Ptr → Prop} {a : UInt64 × UInt64 × UInt64 × UInt64 × UInt64} {irMem machMem : Memory}
    (hLay : checkFrameLayout cert p = true) (hCert : checkCertFrames cert ec hs = true)
    (hSpLo : STACK_MEM_LO.toNat + cert.maxFrameBytes ≤ x.initStackSp.toNat)
    (hSpHi : x.initStackSp.toNat + 4096 * cert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hr : Reach p ec hs x f fc d saved loc ir env)
    (hBaseLe : fcBase fc ≤ 4096)
    (hBufLo : ir.stackPtr.toNat - fcBase fc ≤ a.1.toNat)
    (hBufHi : a.1.toNat + 40 ≤ ir.stackPtr.toNat) :
    SyscallArgsSafe vis (ActiveAndSaved fc ir.stackPtr saved) priv
      "sol_get_clock_sysvar" a env irMem machMem :=
  fun _ _ _ =>
    bufferSeparated_activeAndSaved_of_frameSlot hLay hCert hSpLo hSpHi hr hBaseLe hBufLo hBufHi

/-- Reusable `SyscallArgsSafe` discharger for `sol_get_rent_sysvar` targeting a 24-byte slot
    in the current frame's local stack allocation region `[ir.stackPtr - fcBase fc, ir.stackPtr)`. -/
theorem syscallArgsSafe_rent_of_frameSlot {cert p ec hs x f fc d saved loc ir env}
    {vis priv : Ptr → Prop} {a : UInt64 × UInt64 × UInt64 × UInt64 × UInt64} {irMem machMem : Memory}
    (hLay : checkFrameLayout cert p = true) (hCert : checkCertFrames cert ec hs = true)
    (hSpLo : STACK_MEM_LO.toNat + cert.maxFrameBytes ≤ x.initStackSp.toNat)
    (hSpHi : x.initStackSp.toNat + 4096 * cert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hr : Reach p ec hs x f fc d saved loc ir env)
    (hBaseLe : fcBase fc ≤ 4096)
    (hBufLo : ir.stackPtr.toNat - fcBase fc ≤ a.1.toNat)
    (hBufHi : a.1.toNat + 24 ≤ ir.stackPtr.toNat) :
    SyscallArgsSafe vis (ActiveAndSaved fc ir.stackPtr saved) priv
      "sol_get_rent_sysvar" a env irMem machMem :=
  fun _ _ _ =>
    bufferSeparated_activeAndSaved_of_frameSlot hLay hCert hSpLo hSpHi hr hBaseLe hBufLo hBufHi

end LeanSVM.Compiler.ReplayCertDischarge

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.ReplayCertDischarge."
