/-
  LeanSVM.Compiler.RuntimeHostSafety — Milestone M12 (`#169` / `lean-svm#73`):
  Host noninterference & spill preservation for all syscalls and `defaultCpiHandler`, lifting
  `HostRespectsPrivate` + `FrameLayoutCert` to `RuntimeAdmissibility.host` over `Reach`.
-/
import LeanSVM.Compiler.RuntimeCpiPrivacy
import LeanSVM.Compiler.RuntimeHostHandlers
import LeanSVM.Compiler.RuntimeFrameSafety
import LeanSVM.Compiler.LowerSyscallFraming
import LeanSVM.Verify.Hygiene
set_option autoImplicit false
namespace LeanSVM.Compiler.RuntimeHostSafety
open LeanSVM LeanSVM.Verify LeanSVM.Compiler Proofs CompileProofs LowerObservation LowerProofs
open ProgramRefinement ProgramMachine ProgramBlockRefinement ProgramCallRefinement
open CertifiedAdmissibility LowerSyscallFraming RuntimeFrameSafety RuntimeCpiPrivacy RuntimeHostHandlers
/-! ### 1. Host Noninterference & Memory Contracts -/
abbrev CpiHandler := RuntimeCpiPrivacy.CpiHandler
abbrev CpiReturnDataHandler := RuntimeCpiPrivacy.CpiReturnDataHandler
abbrev HostRespectsPrivate := RuntimeCpiPrivacy.HostRespectsPrivate
abbrev cpiProp (env : Host) (m : Memory) (inv : CpiInvocation) : Memory := (env.cpiHandler m inv).2
abbrev pOf (env : Host) (m₁ m₂ : Memory) (a : Args) : Memory := cpiProp env m₂ (invocation m₁ env a)
structure HostMemoryContract (priv : Ptr → Prop) (env : Host) (a : Args) (m₁ m₂ : Memory) : Prop where
  handler : HostRespectsPrivate priv env.cpiHandler env.cpiReturnDataHandler
  baselineNone : env.cpiBaselineMem = none
  invEq : invocation m₁ env a = invocation m₂ env a
  inputsVisible : CpiInputsVisible priv m₁ m₂ (invocation m₁ env a)
  privValidEq : cpiPrivilegesValid m₁ (invocation m₁ env a) = cpiPrivilegesValid m₂ (invocation m₁ env a)
  infosValidEq : cpiAccountInfosValid m₁ (invocation m₁ env a) = cpiAccountInfosValid m₂ (invocation m₁ env a)
  balancedEq : cpiLamportsBalanced m₁ (pOf env m₁ m₁ a) (invocation m₁ env a) =
    cpiLamportsBalanced m₂ (pOf env m₁ m₂ a) (invocation m₁ env a)
  dataLensEq : cpiDataLensValid m₁ (pOf env m₁ m₁ a) (invocation m₁ env a) (cpiActiveInfos m₁ (invocation m₁ env a)) =
    cpiDataLensValid m₂ (pOf env m₁ m₂ a) (invocation m₁ env a) (cpiActiveInfos m₂ (invocation m₁ env a))
  dataIncEq : cpiTotalDataIncrease m₁ (pOf env m₁ m₁ a) (invocation m₁ env a)
      (cpiActiveInfos m₁ (invocation m₁ env a)) =
    cpiTotalDataIncrease m₂ (pOf env m₁ m₂ a) (invocation m₁ env a) (cpiActiveInfos m₂ (invocation m₁ env a))
  /-- What the record of the call shows of the accounts afterwards, with their new lengths. Only a call whose
  length checks passed is recorded, so only for such a call. -/
  returnedEq : cpiDataLensValid m₁ (pOf env m₁ m₁ a) (invocation m₁ env a)
      (cpiActiveInfos m₁ (invocation m₁ env a)) = true →
    (cpiActiveInfos m₁ (invocation m₁ env a)).map
      (cpiSnapshotLeft (cpiMemory m₁ (pOf env m₁ m₁ a) env (invocation m₁ env a))) =
    (cpiActiveInfos m₂ (invocation m₁ env a)).map
      (cpiSnapshotLeft (cpiMemory m₂ (pOf env m₁ m₂ a) env (invocation m₁ env a)))
  windowsEq : cpiWindows m₁ (pOf env m₁ m₁ a) env (invocation m₁ env a) =
    cpiWindows m₂ (pOf env m₁ m₂ a) env (invocation m₁ env a)
  /-- Only for a call whose length checks passed: otherwise a window can wrap. -/
  windowsDisjoint : cpiDataLensValid m₁ (pOf env m₁ m₁ a) (invocation m₁ env a)
      (cpiActiveInfos m₁ (invocation m₁ env a)) = true →
    ∀ w ∈ cpiWindows m₂ (pOf env m₁ m₂ a) env (invocation m₁ env a), ∀ addr, priv addr → w.contains addr = false
/-- A call that the syscall refuses before it asks the handler: for its arguments, or for a length that an account
info says (`cpiInfoLensValid`, which reads the info array and the records). -/
def Rejected (a : Args) (mem : Memory) (host : SvmMeta) : Prop :=
  (a.1 == 0 || (a.2.2.1 != 0 && a.2.1 == 0) || a.2.2.1 > 255 ||
    !cpiInfosBelowInput a.2.1 a.2.2.1 || !cpiInfoLensValid host.callerSlots (decodeCpiInfos mem a.2.1 a.2.2.1.toNat)) = true
theorem rejected_err {a : Args} {s : SvmState} (h : Rejected a s.mem s.toMeta) :
    sysInvokeSignedC a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2 s = .err 1 s := by
  unfold sysInvokeSignedC
  exact ite_eq_left h
abbrev HostSafe (p : Program) (ec : FuncCert) (hs : List FuncCert) (x : Input) : Prop :=
  ∀ f fc d saved dst sym args ss D ir env,
    ReachD p ec hs x f fc d saved D (.stmts (.syscall dst sym args :: ss)) ir env →
    (∀ a, ProgramEndToEnd.ActiveAndSaved fc ir.stackPtr saved a → D a) →
    (∀ a, D a → x.privateRegion a) →
    (∀ a, ProgramEndToEnd.ActiveAndSaved fc ir.stackPtr saved a →
      stmtNextDirty D ir (.syscall dst sym args) a) ∧
    (∀ mem rv mem' env', MemAgreeOutside D ir.mem mem →
      SpillFrame (stmtNextDirty D ir (.syscall dst sym args))
        (ProgramEndToEnd.ActiveAndSaved fc ir.stackPtr saved)
        (fun m => solanaSyscallSem.call sym (evalCallArgs ir args) m env) ir.mem mem rv mem' env') ∧
    -- A refused call stays refused on the machine's memory.
    (∀ mem, MemAgreeOutside D ir.mem mem →
      solanaSyscallSem.call sym (evalCallArgs ir args) ir.mem env = none →
      solanaSyscallSem.call sym (evalCallArgs ir args) mem env = none)
/-- With the stack cell: besides, no reachable host call writes it. -/
theorem HostSafe.withCell {p : Program} {ec : FuncCert} {hs : List FuncCert} {x : Input} (h : HostSafe p ec hs x)
    (hc : ∀ f fc d saved dst sym args ss D ir env,
      ReachD p ec hs x f fc d saved D (.stmts (.syscall dst sym args :: ss)) ir env →
      ∀ mem rv mem' env', solanaSyscallSem.call sym (evalCallArgs ir args) mem env = some (rv, mem', env') →
        ∀ a, ProgramEndToEnd.cellOf p a → mem' a = mem a) : ∀ f fc d saved dst sym args ss D ir env,
    ReachD p ec hs x f fc d saved D (.stmts (.syscall dst sym args :: ss)) ir env →
    (∀ a, ProgramEndToEnd.ActiveAndSaved fc ir.stackPtr saved a → D a) →
    (∀ a, D a → x.privateRegion a) →
    (∀ a, ProgramEndToEnd.ActiveAndSaved fc ir.stackPtr saved a →
      stmtNextDirty D ir (.syscall dst sym args) a) ∧
    (∀ mem rv mem' env', MemAgreeOutside D ir.mem mem →
      SpillFrame (stmtNextDirty D ir (.syscall dst sym args))
        (fun a => ProgramEndToEnd.ActiveAndSaved fc ir.stackPtr saved a ∨ ProgramEndToEnd.cellOf p a)
        (fun m => solanaSyscallSem.call sym (evalCallArgs ir args) m env) ir.mem mem rv mem' env') ∧
    (∀ mem, MemAgreeOutside D ir.mem mem →
      solanaSyscallSem.call sym (evalCallArgs ir args) ir.mem env = none →
      solanaSyscallSem.call sym (evalCallArgs ir args) mem env = none) := by
  intro f fc d saved dst sym args ss D ir env hr hAct hPriv
  obtain ⟨keep, frame, refused⟩ := h f fc d saved dst sym args ss D ir env hr hAct hPriv
  refine ⟨keep, fun mem rv mem' env' hm => ?_, refused⟩
  have base := frame mem rv mem' env' hm
  refine ⟨base.1, fun run mem2 run2 => ?_⟩
  have out := base.2 run mem2 run2
  exact ⟨out.1, fun a ha => ha.elim (out.2 a)
    (hc f fc d saved dst sym args ss D ir env hr mem rv mem2 env' run2 a)⟩

/-! ### 2. Syscall `SpillFrame` Theorems -/
theorem clock_spillFrame (S F : Ptr → Prop) (a : Args) (md : SvmMeta) (irMem machMem : Memory)
    (rv : UInt64) (mem' : Memory) (env' : Host) (hAgree : MemAgreeOutside S irMem machMem)
    (hOut : a.1 ≠ 0 → a.1.toNat < ACC_MEM_LO.toNat → a.1.toNat % 8 = 0 →
      a.1.toNat + 40 ≤ 2 ^ 64 ∧ BufferSeparated a.1 40 F) :
    SpillFrame S F (fun m => solanaSyscallSem.call "sol_get_clock_sysvar" a m md) irMem machMem rv mem' env' :=
  sfOf fun hCall => by
  by_cases h0 : a.1 = 0
  · simp only [solanaSyscallSem, sysGetClock, h0, beq_self_eq_true, ↓reduceIte, SvmState.toMeta_ofMemMeta] at hCall ⊢
    cases hCall
    exact ⟨machMem, rfl, hAgree, fun _ _ => rfl⟩
  · by_cases hBad : a.1.toNat ≥ ACC_MEM_LO.toNat ∨ a.1.toNat % 8 ≠ 0
    · simp only [solanaSyscallSem, sysGetClock_abort a.1 _ hBad] at hCall
      cases hCall
    · have hLt : a.1.toNat < ACC_MEM_LO.toNat := Nat.lt_of_not_ge fun h => hBad (Or.inl h)
      have hMod : a.1.toNat % 8 = 0 := Classical.byContradiction fun h => hBad (Or.inr h)
      obtain ⟨hWrap, hSep⟩ := hOut h0 hLt hMod
      have hEval : ∀ m, solanaSyscallSem.call "sol_get_clock_sysvar" a m md =
          some (0, (((((SvmState.ofMemMeta m md).writeU64 a.1 md.slot).writeU64 (a.1 + 8)
            md.epochStartTimestamp).writeU64 (a.1 + 16) md.epoch).writeU64 (a.1 + 24)
            md.leaderScheduleEpoch).writeU64 (a.1 + 32) md.unixTimestamp |>.mem, md) := fun m => by
        simp only [solanaSyscallSem, sysGetClock, beq_false_of_ne h0, decide_eq_false (Nat.not_le.mpr hLt), hMod,
          bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        rfl
      rw [hEval irMem] at hCall
      cases hCall
      refine ⟨_, hEval machMem, svmWr64 _ _ (svmWr64 _ _ (svmWr64 _ _ (svmWr64 _ _ (svmWr64 _ _ hAgree)))),
        fun addr hF => ?_⟩
      have hOut8 : ∀ (k v : UInt64) (s : SvmState), k.toNat + 8 ≤ 40 →
          (s.writeU64 (a.1 + k) v).mem addr = s.mem addr := fun k v s hk => by
        have hAcc : ACC_MEM_LO.toNat = 0x400000000 := rfl
        have hAK : (a.1 + k).toNat = a.1.toNat + k.toNat := by rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
        refine SvmState.mem_writeU64_outside s (a.1 + k) addr v (UInt64.le_iff_toNat_le.mpr (by
          have : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := rfl
          omega)) (if hlo : addr.toNat < (a.1 + k).toNat then Or.inl (UInt64.lt_iff_toNat_lt.mpr hlo) else Or.inr (by
          have hAK8 : (a.1 + k + 8).toNat = a.1.toNat + k.toNat + 8 := by
            rw [UInt64.toNat_add, hAK, show (8 : UInt64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
          have hGe : a.1.toNat + 40 ≤ addr.toNat :=
            Classical.byContradiction fun hlt => hSep addr ⟨by omega, by omega⟩ hF
          exact UInt64.le_iff_toNat_le.mpr (by omega)))
      rw [hOut8 32 _ _ (by decide), hOut8 24 _ _ (by decide), hOut8 16 _ _ (by decide), hOut8 8 _ _ (by decide)]
      simpa only [UInt64.add_zero, SvmState.ofMemMeta] using hOut8 0 _ _ (by decide)
theorem sha256_spillFrame (S F : Ptr → Prop) (a : Args) (md : SvmMeta) (irMem machMem : Memory)
    (rv : UInt64) (mem' : Memory) (env' : Host) (hAgree : MemAgreeOutside S irMem machMem)
    (hSafe : ShaValid a.1 a.2.1 a.2.2.1 → SlicesVisible S (SvmState.ofMemMeta irMem md) a.1 a.2.1.toNat ∧
      a.2.2.1.toNat + 32 ≤ 2 ^ 64 ∧ BufferSeparated a.2.2.1 32 F) :
    SpillFrame S F (fun m => solanaSyscallSem.call "sol_sha256" a m md) irMem machMem rv mem' env' :=
  sfOf fun hCall => by
  have hDrop : ∀ m, solanaSyscallSem.call "sol_sha256" a m md =
      solanaSyscallSem.call "sol_sha256" (a.1, a.2.1, a.2.2.1, 0, 0) m md := fun _ => by simp only [solanaSyscallSem]
  rw [hDrop irMem] at hCall
  rw [hDrop machMem]
  have hC := hCall
  simp only [solanaSyscallSem] at hC
  unfold sysSha256 at hC
  obtain ⟨hValid, hNull⟩ := Bool.or_eq_false_iff.mp (step_ite hC).1
  obtain ⟨hVis, hWrap, hSep⟩ := hSafe hValid
  have ⟨h1, h2, hObs⟩ := sha256_calls_agree (fun _ => S) (dummyIn S irMem md) irMem machMem md a.1 a.2.1 a.2.2.1
    hValid hAgree hVis hNull
  dsimp only at h1 h2 hObs
  rw [h1] at hCall
  cases hCall
  exact ⟨_, h2, hObs.2.2, fun addr hF =>
    sha256_protected (SvmState.ofMemMeta machMem md) a.1 a.2.1 a.2.2.1 F hWrap hSep addr hF⟩
theorem pda_spillFrame (S F : Ptr → Prop) (a : Args) (md : SvmMeta) (irMem machMem : Memory)
    (rv : UInt64) (mem' : Memory) (env' : Host) (hAgree : MemAgreeOutside S irMem machMem)
    (hSafe : (a.2.2.1 == 0 || a.2.1 > MAX_PDA_SEEDS || (a.2.1 != 0 && (a.1 == 0 || a.1.toNat % 8 != 0))) = false →
      decodeSignerSeedGroup irMem a.1 a.2.1.toNat = decodeSignerSeedGroup machMem a.1 a.2.1.toNat ∧
      BytesVisible S a.2.2.1 32 ∧ a.2.2.2.1.toNat + 32 ≤ 2 ^ 64 ∧ BufferSeparated a.2.2.2.1 32 F ∧ ¬ F a.2.2.2.2) :
    SpillFrame S F (fun m => solanaSyscallSem.call "sol_try_find_program_address" a m md) irMem machMem rv mem' env' :=
  sfOf fun hCall => by
  rcases a with ⟨a1, a2, a3, a4, a5⟩
  have hC : (match sysTryFindProgramAddress a1 a2 a3 a4 a5 (SvmState.ofMemMeta irMem md) with
    | .ok rc s => some (rc, s.mem, s.toMeta) | .err _ _ => none) = some (rv, mem', env') := hCall
  cases hV1 : (a3 == 0 || decide (a2 > MAX_PDA_SEEDS) || (a2 != 0 && (a1 == 0 || a1.toNat % 8 != 0)))
  case true => unfold sysTryFindProgramAddress at hC
               simp only [hV1, ite_true] at hC
               cases hC
  case false =>
    obtain ⟨hDec, hProg, hWrap, hSep, hBump⟩ := hSafe hV1
    cases hd : decodeSignerSeedGroup irMem a1 a2.toNat with
    | none => unfold sysTryFindProgramAddress at hC
              simp only [hV1, Bool.false_eq_true, ite_false, SvmState.mem_ofMemMeta, hd] at hC
              cases hC
    | some seeds =>
      by_cases hMax : a2 = MAX_PDA_SEEDS
      · have hE : ∀ m, decodeSignerSeedGroup m a1 a2.toNat = some seeds →
            solanaSyscallSem.call "sol_try_find_program_address" (a1, a2, a3, a4, a5) m md = some (1, m, md) :=
          fun m hdm => by
          change (match sysTryFindProgramAddress a1 a2 a3 a4 a5 (SvmState.ofMemMeta m md) with
            | .ok rc s => some (rc, s.mem, s.toMeta) | .err _ _ => none) = some (1, m, md)
          unfold sysTryFindProgramAddress
          simp only [hV1, Bool.false_eq_true, ite_false, SvmState.mem_ofMemMeta]
          rw [hdm, hMax]
          simp only [beq_self_eq_true, ite_true]
          rfl
        rw [hE irMem hd] at hCall
        cases hCall
        exact ⟨machMem, hE machMem (hDec ▸ hd), hAgree, fun _ _ => rfl⟩
      · cases hf : tryFindPda seeds ((SvmState.ofMemMeta irMem md).readBytes a3 32) with
        | none =>
          have he := readBytes_agree S (SvmState.ofMemMeta irMem md) (SvmState.ofMemMeta machMem md) a3 32 hAgree hProg
          have hE : ∀ m, decodeSignerSeedGroup m a1 a2.toNat = some seeds →
              tryFindPda seeds ((SvmState.ofMemMeta m md).readBytes a3 32) = none →
              solanaSyscallSem.call "sol_try_find_program_address" (a1, a2, a3, a4, a5) m md = some (1, m, md) :=
            fun m hdm hfm => by
              change (match sysTryFindProgramAddress a1 a2 a3 a4 a5 (SvmState.ofMemMeta m md) with
                | .ok rc s => some (rc, s.mem, s.toMeta) | .err _ _ => none) = some (1, m, md)
              unfold sysTryFindProgramAddress
              simp only [hV1, Bool.false_eq_true, ite_false, SvmState.mem_ofMemMeta, hdm, beq_false_of_ne hMax,
                tryFindPdaDecoded]
              rw [hfm]
              rfl
          rw [hE irMem hd hf] at hCall
          cases hCall
          exact ⟨machMem, hE machMem (hDec ▸ hd) (he ▸ hf), hAgree, fun _ _ => rfl⟩
        | some res =>
          rcases res with ⟨digest, bump⟩
          cases hV3 : (a4 == 0 || a5 == 0 || (decide (a4.toNat ≤ a5.toNat) && decide (a5.toNat < a4.toNat + 32)))
          case true =>
            unfold sysTryFindProgramAddress at hC
            simp only [hV1, Bool.false_eq_true, ite_false, SvmState.mem_ofMemMeta, hd, beq_false_of_ne hMax,
              tryFindPdaDecoded] at hC
            rw [hf] at hC
            unfold applyPdaResult at hC
            simp only [hV3, ite_true] at hC
            cases hC
          case false =>
            have ⟨h1, h2, hObs⟩ := pda_calls_agree (fun _ => S) (dummyIn S irMem md) irMem machMem md
              a1 a2 a3 a4 a5 seeds digest bump ⟨hV1, hMax, hV3⟩ hAgree hd (hDec ▸ hd) hProg hf
            dsimp only at h1 h2 hObs
            rw [h1] at hCall
            cases hCall
            have hNoOv : ¬ Buffer a4 32 a5 := fun ⟨hlo, hhi⟩ => by
              have hOv := (Bool.or_eq_false_iff.mp hV3).2
              simp [decide_eq_true hlo, decide_eq_true hhi] at hOv
            exact ⟨_, h2, hObs.2.2, fun addr hF => (pda_buffer_frame (SvmState.ofMemMeta machMem md) a4 a5 digest bump
              ((tryFindPda_some_spec seeds _ hf).2.2.1 ▸ Sha256.hash_length _) hWrap hNoOv).2.2.2 addr
              (fun hb => hb.elim (fun h => hSep addr h hF) (fun heq => hBump (heq ▸ hF)))⟩
/-- Bytes in the low read-only segment cannot be private stack slots. -/
theorem nullRead_visible (priv : UInt64 → Prop) (n mapped : Nat)
    (hp : ∀ a, priv a → STACK_MEM_LO.toNat ≤ a.toNat)
    (hm : mapped ≤ STACK_MEM_LO.toNat) (hn : n ≤ mapped) : BytesVisible priv 0 n := by
  suffices ∀ (p : UInt64) (k : Nat), p.toNat + k ≤ mapped → BytesVisible priv p k from
    this 0 n (by simpa using hn)
  intro p k
  induction k generalizing p with
  | zero => intro; trivial
  | succ k ih =>
    intro bound
    constructor
    · intro h
      have := hp p h
      omega
    · apply ih
      rw [UInt64.toNat_add]
      have one : (1 : UInt64).toNat = 1 := rfl
      have := Nat.mod_le (p.toNat + (1 : UInt64).toNat) (2^64)
      omega

theorem returnData_spillFrame (S F : Ptr → Prop) (a : Args) (md : SvmMeta) (irMem machMem : Memory)
    (rv : UInt64) (mem' : Memory) (env' : Host) (hAgree : MemAgreeOutside S irMem machMem) :
    ((a.2.1 ≤ MAX_RETURN_DATA → (a.2.1.toNat ≤ md.roMapped ∨ a.1 ≠ 0) → BytesVisible S a.1 a.2.1.toNat) →
      SpillFrame S F (fun m => solanaSyscallSem.call "sol_set_return_data" a m md) irMem machMem rv mem' env') ∧
    ((0 < min a.2.1.toNat md.returnData.length → a.1.toNat + min a.2.1.toNat md.returnData.length ≤ 2 ^ 64 ∧
        BufferSeparated a.1 (min a.2.1.toNat md.returnData.length) F ∧ a.2.2.1.toNat + 32 ≤ 2 ^ 64 ∧
        BufferSeparated a.2.2.1 32 F) →
      SpillFrame S F (fun m => solanaSyscallSem.call "sol_get_return_data" a m md) irMem machMem rv mem' env') := by
  refine ⟨fun hSetIn => sfOf fun hCall => ?_, fun hGetOut => sfOf fun hCall => ?_⟩
  · have bound : ∀ mem, (SvmState.ofMemMeta mem md).roMapped = md.roMapped := fun _ => rfl
    simp only [solanaSyscallSem, sysSetReturnData, bound] at hCall ⊢
    obtain ⟨hC, hCall'⟩ := step_ite_u hCall
    simp only [hC, Bool.false_eq_true, ↓reduceIte]
    cases hCall'
    have hLe : a.2.1 ≤ MAX_RETURN_DATA := UInt64.not_lt.mp (of_decide_eq_false (Bool.or_eq_false_iff.mp hC).1)
    have hPtr : a.2.1.toNat ≤ md.roMapped ∨ a.1 ≠ 0 := by
      by_cases hz : a.1 = 0
      · have h2 := (Bool.or_eq_false_iff.mp hC).2
        simp [hz] at h2
        exact Or.inl h2
      · exact Or.inr hz
    have hRd := readBytes_agree S (SvmState.ofMemMeta irMem md) (SvmState.ofMemMeta machMem md)
      a.1 a.2.1.toNat hAgree (hSetIn hLe hPtr)
    exact ⟨machMem, by rw [hRd]
                       simp only [SvmState.toMeta, SvmState.ofMemMeta], hAgree, fun _ _ => rfl⟩
  · let cl := min a.2.1.toNat md.returnData.length
    simp only [solanaSyscallSem, sysGetReturnData] at hCall ⊢
    dsimp only [SvmState.ofMemMeta] at hCall ⊢
    by_cases hZ : cl = 0
    · simp only [cl] at hZ
      simp only [beq_iff_eq.mpr hZ, ↓reduceIte, SvmState.toMeta] at hCall ⊢
      cases hCall
      exact ⟨machMem, rfl, hAgree, fun _ _ => rfl⟩
    · have hBZ : (min a.2.1.toNat md.returnData.length == 0) = false := beq_false_of_ne hZ
      simp only [hBZ, Bool.false_eq_true, ↓reduceIte] at hCall ⊢
      obtain ⟨hBad, hCall'⟩ := step_ite hCall
      obtain ⟨hW1, hS1, hW2, hS2⟩ := hGetOut (Nat.pos_of_ne_zero hZ)
      cases hCall'
      refine ⟨_, ?_, writeBytes_agree S _ _ _ _ (writeBytes_agree S _ (SvmState.ofMemMeta machMem md) _ _ hAgree),
        fun addr hF => (wb_out _ _ addr _ 32 (pad32_length _) hW2 hS2 hF).trans
          (wb_out _ _ addr _ cl (List.length_take_of_le (Nat.min_le_right _ _)) hW1 hS1 hF)⟩
      split
      · rename_i _ _ hT
        split at hT
        · cases hT
        · cases hT
          simp only [writeBytes_meta]
          rfl
      · rename_i _ _ hT
        split at hT
        · rename_i hC
          exact absurd (hBad.symm.trans hC) Bool.false_ne_true
        · cases hT
private theorem readLogString_agree {S : Ptr → Prop} {m₁ m₂ : Memory} {p : UInt64} {n : Nat}
    (hAgree : MemAgreeOutside S m₁ m₂) (hVis : BytesVisible S p n) :
    readLogString m₁ p n = readLogString m₂ p n := by
  have hBytes : ∀ k (q : UInt64), BytesVisible S q k →
      (List.range k).map (fun i => m₁ (q + UInt64.ofNat i)) =
      (List.range k).map (fun i => m₂ (q + UInt64.ofNat i)) := by
    intro k
    induction k with
    | zero => intro _ _
              rfl
    | succ k ih =>
      intro q ⟨hq0, hqRest⟩
      have h0 : m₁ (q + UInt64.ofNat 0) = m₂ (q + UInt64.ofNat 0) := by
        simpa only [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] using hAgree q hq0
      have hShift : ∀ i : Nat, q + 1 + UInt64.ofNat i = q + UInt64.ofNat (i + 1) := fun i => by
        rw [UInt64.add_assoc]
        congr 1
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.toNat_ofNat']
        change (1 % 2 ^ 64 + i % 2 ^ 64) % 2 ^ 64 = (i + 1) % 2 ^ 64
        omega
      simp only [List.range_succ_eq_map, List.map_cons, h0, List.map_map]
      congr 1
      have hRec := ih (q + 1) hqRest
      simpa only [Function.comp_def, hShift] using hRec
  simp only [readLogString, hBytes n p hVis]
theorem log_spillFrame (S F : Ptr → Prop) (a : Args) (md : SvmMeta) (irMem machMem : Memory)
    (rv : UInt64) (mem' : Memory) (env' : Host) (hAgree : MemAgreeOutside S irMem machMem)
    (hVis : BytesVisible S a.1 a.2.1.toNat) :
    SpillFrame S F (fun m => solanaSyscallSem.call "sol_log_" a m md) irMem machMem rv mem' env' :=
  sfOf fun hCall => by
  simp only [solanaSyscallSem, sysLog, SvmState.mem_ofMemMeta] at hCall ⊢
  cases hCall
  rw [readLogString_agree hAgree hVis]
  exact ⟨machMem, rfl, hAgree, fun _ _ => rfl⟩
theorem logCu_spillFrame (S F : Ptr → Prop) (a : Args) (md : SvmMeta) (irMem machMem : Memory)
    (rv : UInt64) (mem' : Memory) (env' : Host) (hAgree : MemAgreeOutside S irMem machMem) :
    SpillFrame S F (fun m => solanaSyscallSem.call "sol_log_compute_units_" a m md)
      irMem machMem rv mem' env' :=
  sfOf fun hCall => by
  simp only [solanaSyscallSem, sysLogComputeUnits, SvmState.toMeta_ofMemMeta, SvmState.mem_ofMemMeta] at hCall ⊢
  cases hCall
  exact ⟨machMem, rfl, hAgree, fun _ _ => rfl⟩
private theorem memcpy_loop_meta (dst src len : UInt64) (n : Nat) (st : SvmState) :
    (sysMemcpy.loop dst src len n st).toMeta = st.toMeta := by
  induction n generalizing st with
  | zero => rfl
  | succ k ih =>
    unfold sysMemcpy.loop
    exact ih _
private theorem bytesVisible_idx {S : Ptr → Prop} {src : UInt64} {len : Nat}
    (hVis : BytesVisible S src len) : ∀ idx < len, ¬ S (src + UInt64.ofNat idx) := by
  intro idx hi
  induction len generalizing src idx with
  | zero => omega
  | succ k ih =>
    cases idx with
    | zero => simpa only [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] using hVis.1
    | succ j =>
      have hShift : src + UInt64.ofNat (j + 1) = src + 1 + UInt64.ofNat j := by
        rw [UInt64.add_assoc]
        congr 1
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.toNat_ofNat']
        change (j + 1) % 2 ^ 64 = (1 % 2 ^ 64 + j % 2 ^ 64) % 2 ^ 64
        omega
      rw [hShift]
      exact ih hVis.2 j (Nat.lt_of_succ_lt_succ hi)
private theorem memcpy_loop_agree_and_frame {S F : Ptr → Prop} (dst src len : UInt64)
    (hVis : BytesVisible S src len.toNat)
    (hWrap : dst.toNat + len.toNat ≤ 2 ^ 64) (hSep : BufferSeparated dst len.toNat F) :
    ∀ n (_hN : n ≤ len.toNat) (s₁ s₂ : SvmState), MemAgreeOutside S s₁.mem s₂.mem →
      MemAgreeOutside S (sysMemcpy.loop dst src len n s₁).mem (sysMemcpy.loop dst src len n s₂).mem ∧
      ∀ addr, F addr → (sysMemcpy.loop dst src len n s₂).mem addr = s₂.mem addr := by
  have hVisIdx := bytesVisible_idx hVis
  intro n
  induction n with
  | zero => intro _ _ _ hAg
            exact ⟨hAg, fun _ _ => rfl⟩
  | succ k ih =>
    intro hk s₁ s₂ hAg
    unfold sysMemcpy.loop
    let offNat := len.toNat - (k + 1)
    let offU64 : UInt64 := UInt64.ofNat offNat
    have hOffLt : offNat < len.toNat := by omega
    have hOffEq : offNat.toUInt64 = offU64 := rfl
    have hSrcEq : s₁.readU8 (src + offU64) = s₂.readU8 (src + offU64) :=
      hAg _ (hVisIdx offNat hOffLt)
    have hAgNext : MemAgreeOutside S
        (s₁.writeU8 (dst + offU64) (s₁.readU8 (src + offU64))).mem
        (s₂.writeU8 (dst + offU64) (s₂.readU8 (src + offU64))).mem := by
      rw [hSrcEq]
      exact svmWr8 _ _ hAg
    obtain ⟨hLoopAg, hLoopF⟩ := ih (by omega) _ _ hAgNext
    refine ⟨hLoopAg, fun addr hF => ?_⟩
    rw [hOffEq, hLoopF addr hF]
    have hDstAdd : (dst + offU64).toNat = dst.toNat + offNat := by
      rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show offNat < 2 ^ 64 by omega)]
      exact Nat.mod_eq_of_lt (by omega)
    have hNe : addr ≠ dst + offU64 := fun hEq => by
      subst hEq
      exact hSep (dst + offU64) ⟨by omega, by omega⟩ hF
    simp [SvmState.writeU8, hNe]
theorem memcpy_spillFrame (S F : Ptr → Prop) (a : Args) (md : SvmMeta) (irMem machMem : Memory)
    (rv : UInt64) (mem' : Memory) (env' : Host) (hAgree : MemAgreeOutside S irMem machMem)
    (hSafe : a.2.2.1 ≠ 0 →
      (a.1.toNat + a.2.2.1.toNat ≤ a.2.1.toNat ∨ a.2.1.toNat + a.2.2.1.toNat ≤ a.1.toNat) →
      BytesVisible S a.2.1 a.2.2.1.toNat ∧ a.1.toNat + a.2.2.1.toNat ≤ 2 ^ 64 ∧ BufferSeparated a.1 a.2.2.1.toNat F) :
    SpillFrame S F (fun m => solanaSyscallSem.call "sol_memcpy_" a m md) irMem machMem rv mem' env' :=
  sfOf fun hCall => by
  simp only [solanaSyscallSem, sysMemcpy_eq_loop] at hCall ⊢
  obtain ⟨hGuard, hOk⟩ := step_ite_u hCall
  simp only [hGuard, Bool.false_eq_true, ↓reduceIte]
  by_cases hLen0 : a.2.2.1 = 0
  · cases hOk
    have hZ : a.2.2.1.toNat = 0 := hLen0 ▸ rfl
    simp only [hZ, sysMemcpy.loop, SvmState.mem_ofMemMeta, SvmState.toMeta_ofMemMeta]
    exact ⟨machMem, rfl, hAgree, fun _ _ => rfl⟩
  · have hDisj : a.1.toNat + a.2.2.1.toNat ≤ a.2.1.toNat ∨ a.2.1.toNat + a.2.2.1.toNat ≤ a.1.toNat := by
      simp only [bne_iff_ne.mpr hLen0, Bool.true_and, Bool.not_eq_false', Bool.or_eq_true,
        decide_eq_true_eq] at hGuard
      exact hGuard
    obtain ⟨hVis, hWrap, hSep⟩ := hSafe hLen0 hDisj
    cases hOk
    obtain ⟨hLoopAg, hLoopF⟩ := memcpy_loop_agree_and_frame a.1 a.2.1 a.2.2.1 hVis hWrap hSep
      a.2.2.1.toNat (Nat.le_refl _) (SvmState.ofMemMeta irMem md) (SvmState.ofMemMeta machMem md) hAgree
    refine ⟨_, ?_, hLoopAg, fun addr hF => hLoopF addr hF⟩
    simp only [memcpy_loop_meta, SvmState.toMeta_ofMemMeta]
private theorem memcmpLoop_agree {S : Ptr → Prop} (a b : UInt64) : ∀ n (off : UInt64)
    (s₁ s₂ : SvmState), MemAgreeOutside S s₁.mem s₂.mem →
    BytesVisible S (a + off) n → BytesVisible S (b + off) n →
    s₁.memcmpLoop a b n off = s₂.memcmpLoop a b n off
  | 0, _, _, _, _, _, _ => rfl
  | k + 1, off, s₁, s₂, hAg, ⟨ha0, haRest⟩, ⟨hb0, hbRest⟩ => by
    unfold SvmState.memcmpLoop SvmState.readU8
    dsimp only
    rw [hAg _ ha0, hAg _ hb0]
    by_cases heq : (s₂.mem (a + off) == s₂.mem (b + off)) = true
    · simp only [heq, ↓reduceIte]
      have hShiftA : a + (off + 1) = a + off + 1 := (UInt64.add_assoc a off 1).symm
      have hShiftB : b + (off + 1) = b + off + 1 := (UInt64.add_assoc b off 1).symm
      exact memcmpLoop_agree a b k (off + 1) s₁ s₂ hAg (hShiftA ▸ haRest) (hShiftB ▸ hbRest)
    · simp only [Bool.eq_false_iff.mpr heq, Bool.false_eq_true, ↓reduceIte]
private theorem svmWr32 {S : Ptr → Prop} {s₁ s₂ : SvmState} (p : UInt64) (v : UInt32)
    (hm : MemAgreeOutside S s₁.mem s₂.mem) :
    MemAgreeOutside S (s₁.writeU32 p v).mem (s₂.writeU32 p v).mem :=
  svmWr8 _ _ (svmWr8 _ _ (svmWr8 _ _ (svmWr8 _ _ hm)))
private theorem writeU32_out {F : Ptr → Prop} (s : SvmState) (p addr : UInt64) (v : UInt32)
    (hw : p.toNat + 4 ≤ 2 ^ 64) (hs : BufferSeparated p 4 F) (hF : F addr) :
    (s.writeU32 p v).mem addr = s.mem addr := by
  have hk : ∀ k : Nat, k < 4 → addr ≠ p + UInt64.ofNat k := fun k hkt hEq => by
    subst hEq
    have hAdd : (p + UInt64.ofNat k).toNat = p.toNat + k := by
      rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega)]
      exact Nat.mod_eq_of_lt (show p.toNat + k < 2 ^ 64 by omega)
    exact hs (p + UInt64.ofNat k) ⟨by omega, by omega⟩ hF
  have h1 : (addr == p + 1) = false := beq_false_of_ne (hk 1 (by decide))
  have h2 : (addr == p + 2) = false := beq_false_of_ne (hk 2 (by decide))
  have h3 : (addr == p + 3) = false := beq_false_of_ne (hk 3 (by decide))
  have h0 : (addr == p) = false :=
    beq_false_of_ne (by simpa only [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] using hk 0 (by decide))
  have h21 : p + 2 + 1 = p + 3 := by
    rw [UInt64.add_assoc]
    rfl
  simp only [SvmState.writeU32, SvmState.writeU16, SvmState.writeU8, h21, h0, h1, h2, h3,
    Bool.false_eq_true, ↓reduceIte]
theorem memcmp_spillFrame (S F : Ptr → Prop) (a : Args) (md : SvmMeta) (irMem machMem : Memory)
    (rv : UInt64) (mem' : Memory) (env' : Host) (hAgree : MemAgreeOutside S irMem machMem)
    (hSafe : a.2.2.2.1.toNat % 4 = 0 →
      BytesVisible S a.1 a.2.2.1.toNat ∧ BytesVisible S a.2.1 a.2.2.1.toNat ∧ BufferSeparated a.2.2.2.1 4 F) :
    SpillFrame S F (fun m => solanaSyscallSem.call "sol_memcmp_" a m md) irMem machMem rv mem' env' :=
  sfOf fun hCall => by
  simp only [solanaSyscallSem, sysMemcmp] at hCall ⊢
  obtain ⟨hGuard, hOk⟩ := step_ite_u hCall
  simp only [hGuard, Bool.false_eq_true, ↓reduceIte]
  cases hOk
  have hMod4 : a.2.2.2.1.toNat % 4 = 0 := by simpa using hGuard
  obtain ⟨hVA, hVB, hSep⟩ := hSafe hMod4
  have hLt : a.2.2.2.1.toNat < 2 ^ 64 := a.2.2.2.1.toNat_lt
  have hWrap : a.2.2.2.1.toNat + 4 ≤ 2 ^ 64 := by omega
  have hCmp : (SvmState.ofMemMeta irMem md).memcmpLoop a.1 a.2.1 a.2.2.1.toNat 0 =
      (SvmState.ofMemMeta machMem md).memcmpLoop a.1 a.2.1 a.2.2.1.toNat 0 :=
    memcmpLoop_agree a.1 a.2.1 a.2.2.1.toNat 0 _ _ hAgree (by simpa using hVA) (by simpa using hVB)
  rw [hCmp]
  exact ⟨_, rfl, svmWr32 _ _ hAgree, fun addr hF => writeU32_out _ _ addr _ hWrap hSep hF⟩
private theorem hash32_spillFrame (S F : Ptr → Prop) (h : List UInt8 → List UInt8)
    (hLen : ∀ m, (h m).length = 32) (a : Args) (md : SvmMeta) (irMem machMem : Memory)
    (rv : UInt64) (mem' : Memory) (env' : Host) (hAgree : MemAgreeOutside S irMem machMem)
    (hSafe : ShaValid a.1 a.2.1 a.2.2.1 → SlicesVisible S (SvmState.ofMemMeta irMem md) a.1 a.2.1.toNat ∧
      a.2.2.1.toNat + 32 ≤ 2 ^ 64 ∧ BufferSeparated a.2.2.1 32 F) :
    SpillFrame S F (fun m =>
      match if a.2.2.1 == 0 || (a.2.1 != 0 && (a.1 == 0 || a.1.toNat % 8 != 0)) || a.2.1 > 20000 ||
          (SvmState.ofMemMeta m md).hasNullSlice a.1 a.2.1.toNat then
          SvmStep.err Err.invalidArgument (SvmState.ofMemMeta m md)
        else
          let st := SvmState.ofMemMeta m md
          SvmStep.ok 0 (st.writeBytes a.2.2.1 (h (st.readSliceVec a.1 a.2.1.toNat))) with
      | SvmStep.ok rc s => some (rc, s.mem, s.toMeta)
      | SvmStep.err _ _ => none) irMem machMem rv mem' env' :=
  sfOf fun hCall => by
  dsimp only at hCall ⊢
  obtain ⟨hCond, hOk⟩ := step_ite hCall
  obtain ⟨hValid, hNull⟩ := Bool.or_eq_false_iff.mp hCond
  obtain ⟨hVis, hWrap, hSep⟩ := hSafe hValid
  cases hOk
  have hNullM := (nullSlices_agree S (SvmState.ofMemMeta irMem md) (SvmState.ofMemMeta machMem md)
    a.1 a.2.1.toNat hAgree hVis rfl).symm.trans hNull
  have hRd := readSlices_agree S (SvmState.ofMemMeta irMem md) (SvmState.ofMemMeta machMem md)
    a.1 a.2.1.toNat hAgree hVis
  simp only [hValid, hNullM, Bool.or_false, Bool.false_eq_true, ↓reduceIte, writeBytes_meta,
    SvmState.toMeta_ofMemMeta]
  refine ⟨((SvmState.ofMemMeta machMem md).writeBytes a.2.2.1
      (h ((SvmState.ofMemMeta irMem md).readSliceVec a.1 a.2.1.toNat))).mem,
    ?_, writeBytes_agree S (SvmState.ofMemMeta irMem md) (SvmState.ofMemMeta machMem md) _ _ hAgree,
    fun addr hF => wb_out (SvmState.ofMemMeta machMem md) _ addr _ 32 (hLen _) hWrap hSep hF⟩
  rw [hRd]
theorem keccak256_spillFrame (S F : Ptr → Prop) (a : Args) (md : SvmMeta) (irMem machMem : Memory)
    (rv : UInt64) (mem' : Memory) (env' : Host) (hAgree : MemAgreeOutside S irMem machMem)
    (hSafe : ShaValid a.1 a.2.1 a.2.2.1 → SlicesVisible S (SvmState.ofMemMeta irMem md) a.1 a.2.1.toNat ∧
      a.2.2.1.toNat + 32 ≤ 2 ^ 64 ∧ BufferSeparated a.2.2.1 32 F) :
    SpillFrame S F (fun m => solanaSyscallSem.call "sol_keccak256" a m md) irMem machMem rv mem' env' := by
  change SpillFrame S F (fun m =>
    match sysKeccak256 a.1 a.2.1 a.2.2.1 (SvmState.ofMemMeta m md) with
    | SvmStep.ok v s' => some (v, s'.mem, s'.toMeta) | SvmStep.err _ _ => none) irMem machMem rv mem' env'
  unfold sysKeccak256
  exact hash32_spillFrame S F Keccak256.hash Keccak256.hash_length a md irMem machMem rv mem' env' hAgree hSafe
theorem blake3_spillFrame (S F : Ptr → Prop) (a : Args) (md : SvmMeta) (irMem machMem : Memory)
    (rv : UInt64) (mem' : Memory) (env' : Host) (hAgree : MemAgreeOutside S irMem machMem)
    (hSafe : ShaValid a.1 a.2.1 a.2.2.1 → SlicesVisible S (SvmState.ofMemMeta irMem md) a.1 a.2.1.toNat ∧
      a.2.2.1.toNat + 32 ≤ 2 ^ 64 ∧ BufferSeparated a.2.2.1 32 F) :
    SpillFrame S F (fun m => solanaSyscallSem.call "sol_blake3" a m md) irMem machMem rv mem' env' := by
  change SpillFrame S F (fun m =>
    match sysBlake3 a.1 a.2.1 a.2.2.1 (SvmState.ofMemMeta m md) with
    | SvmStep.ok v s' => some (v, s'.mem, s'.toMeta) | SvmStep.err _ _ => none) irMem machMem rv mem' env'
  unfold sysBlake3
  exact hash32_spillFrame S F Blake3.hash Blake3.hash_length a md irMem machMem rv mem' env' hAgree hSafe
theorem secp256k1_spillFrame (S F : Ptr → Prop) (a : Args) (md : SvmMeta) (irMem machMem : Memory)
    (rv : UInt64) (mem' : Memory) (env' : Host) (hAgree : MemAgreeOutside S irMem machMem)
    (hSafe : a.1 ≠ 0 → a.2.2.1 ≠ 0 → a.2.2.2.1 ≠ 0 → a.2.1 ≤ 3 →
      BytesVisible S a.1 32 ∧ BytesVisible S a.2.2.1 64 ∧
      a.2.2.2.1.toNat + 64 ≤ 2 ^ 64 ∧ BufferSeparated a.2.2.2.1 64 F) :
    SpillFrame S F (fun m => solanaSyscallSem.call "sol_secp256k1_recover" a m md)
      irMem machMem rv mem' env' :=
  sfOf fun hCall => by
  simp only [solanaSyscallSem, sysSecp256k1Recover] at hCall ⊢
  obtain ⟨hNull, hRest⟩ := step_ite hCall
  simp only [hNull, Bool.false_eq_true, ↓reduceIte] at hRest ⊢
  have hArgsNZ : a.2.2.2.1 ≠ 0 ∧ a.1 ≠ 0 ∧ a.2.2.1 ≠ 0 := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hNull
    exact ⟨hNull.1.1, hNull.1.2, hNull.2⟩
  by_cases hGt3 : a.2.1 > 3
  · simp only [hGt3, ↓reduceIte, SvmState.mem_ofMemMeta, SvmState.toMeta_ofMemMeta] at hRest ⊢
    cases hRest
    exact ⟨machMem, rfl, hAgree, fun _ _ => rfl⟩
  · have hLe3 : a.2.1 ≤ 3 := UInt64.not_lt.mp hGt3
    simp only [hGt3, ↓reduceIte] at hRest ⊢
    obtain ⟨hHashVis, hSigVis, hWrap, hSep⟩ := hSafe hArgsNZ.2.1 hArgsNZ.2.2 hArgsNZ.1 hLe3
    have hHashEq := readBytes_agree S (SvmState.ofMemMeta irMem md) (SvmState.ofMemMeta machMem md)
      a.1 32 hAgree hHashVis
    have hSigEq := readBytes_agree S (SvmState.ofMemMeta irMem md) (SvmState.ofMemMeta machMem md)
      a.2.2.1 64 hAgree hSigVis
    rw [hHashEq, hSigEq] at hRest
    have hRecH : ∀ m, (SvmState.ofMemMeta m md).secp256k1RecoverHandler = md.secp256k1RecoverHandler := fun _ => rfl
    rw [hRecH irMem] at hRest
    rw [hRecH machMem]
    cases hRec : md.secp256k1RecoverHandler
        (ByteArray.mk ((SvmState.ofMemMeta machMem md).readBytes a.1 32).toArray) a.2.1
        (ByteArray.mk ((SvmState.ofMemMeta machMem md).readBytes a.2.2.1 64).toArray) with
    | ok pk =>
      simp only [hRec] at hRest ⊢
      by_cases hSz : pk.size = 64
      · have hSzB : (pk.size == 64) = true := beq_iff_eq.mpr hSz
        simp only [hSzB, ↓reduceIte, writeBytes_meta, SvmState.toMeta_ofMemMeta] at hRest ⊢
        cases hRest
        have hLen64 : pk.data.toList.length = 64 := Array.length_toList.trans hSz
        exact ⟨_, rfl, writeBytes_agree S (SvmState.ofMemMeta irMem md) (SvmState.ofMemMeta machMem md)
            _ _ hAgree,
          fun addr hF => wb_out (SvmState.ofMemMeta machMem md) _ addr _ 64 hLen64 hWrap hSep hF⟩
      · have hSzB : (pk.size == 64) = false := beq_false_of_ne hSz
        simp only [hSzB, Bool.false_eq_true, ↓reduceIte, SvmState.mem_ofMemMeta, SvmState.toMeta_ofMemMeta] at hRest ⊢
        cases hRest
        exact ⟨machMem, rfl, hAgree, fun _ _ => rfl⟩
    | error code =>
      by_cases hCode : (code == 1 || code == 2 || code == 3) = true
      · simp only [hRec, hCode, ↓reduceIte, SvmState.mem_ofMemMeta, SvmState.toMeta_ofMemMeta] at hRest ⊢
        cases hRest
        exact ⟨machMem, rfl, hAgree, fun _ _ => rfl⟩
      · simp only [hRec, Bool.eq_false_iff.mpr hCode, Bool.false_eq_true, ↓reduceIte,
          SvmState.mem_ofMemMeta, SvmState.toMeta_ofMemMeta] at hRest ⊢
        cases hRest
        exact ⟨machMem, rfl, hAgree, fun _ _ => rfl⟩
theorem rent_spillFrame (S F : Ptr → Prop) (a : Args) (md : SvmMeta) (irMem machMem : Memory)
    (rv : UInt64) (mem' : Memory) (env' : Host) (hAgree : MemAgreeOutside S irMem machMem)
    (hOut : a.1 ≠ 0 → a.1.toNat < ACC_MEM_LO.toNat → a.1.toNat % 8 = 0 →
      a.1.toNat + 24 ≤ 2 ^ 64 ∧ BufferSeparated a.1 24 F) :
    SpillFrame S F (fun m => solanaSyscallSem.call "sol_get_rent_sysvar" a m md) irMem machMem rv mem' env' :=
  sfOf fun hCall => by
  by_cases h0 : a.1 = 0
  · simp only [solanaSyscallSem, sysGetRent, h0, beq_self_eq_true, ↓reduceIte, SvmState.toMeta_ofMemMeta] at hCall ⊢
    cases hCall
    exact ⟨machMem, rfl, hAgree, fun _ _ => rfl⟩
  · by_cases hBad : a.1.toNat ≥ ACC_MEM_LO.toNat ∨ a.1.toNat % 8 ≠ 0
    · simp only [solanaSyscallSem, sysGetRent_abort a.1 _ hBad] at hCall
      cases hCall
    · have hLt : a.1.toNat < ACC_MEM_LO.toNat := Nat.lt_of_not_ge fun h => hBad (Or.inl h)
      have hMod : a.1.toNat % 8 = 0 := Classical.byContradiction fun h => hBad (Or.inr h)
      obtain ⟨hWrap, hSep⟩ := hOut h0 hLt hMod
      have hRent : ∀ m, (SvmState.ofMemMeta m md).rent = md.rent := fun _ => rfl
      have hEval : ∀ m, solanaSyscallSem.call "sol_get_rent_sysvar" a m md =
          some (0, ((SvmState.ofMemMeta m md).writeBytes a.1 md.rent.toBytes).mem, md) := fun m => by
        simp only [solanaSyscallSem, sysGetRent, beq_false_of_ne h0, decide_eq_false (Nat.not_le.mpr hLt), hMod,
          bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        rw [writeBytes_meta, SvmState.toMeta_ofMemMeta, hRent m]
      rw [hEval irMem] at hCall
      cases hCall
      exact ⟨_, hEval machMem, writeBytes_agree S _ _ _ _ hAgree,
        fun addr hF => wb_out _ _ addr _ 24 (RentSysvar.toBytes_length md.rent) hWrap hSep hF⟩
private theorem createPda_eval_off (seedBytes : List UInt8) (a : Args) (m : Memory) (md : SvmMeta)
    (hV1 : (a.2.2.1 == 0 || decide (a.2.1 > MAX_PDA_SEEDS) || (a.2.1 != 0 && a.1 == 0)) = false)
    (hV2 : (a.2.1 != 0 && a.1.toNat % 8 != 0) = false)
    (hDec : decodeSignerSeedGroup m a.1 a.2.1.toNat = some seedBytes)
    (hOff : LeanSVM.Ed25519.isOffCurveBytes
      (Sha256.hash (seedBytes ++ (SvmState.ofMemMeta m md).readBytes a.2.2.1 32 ++ pdaMarkerBytes)) = false) :
    solanaSyscallSem.call "sol_create_program_address" a m md = some (1, m, md) := by
  change (match sysCreateProgramAddress a.1 a.2.1 a.2.2.1 a.2.2.2.1 (SvmState.ofMemMeta m md) with
    | .ok rc s => some (rc, s.mem, s.toMeta) | .err _ _ => none) = _
  unfold sysCreateProgramAddress
  simp only [hV1, hV2, Bool.false_eq_true, ↓reduceIte, SvmState.mem_ofMemMeta, hDec, hOff,
    SvmState.toMeta_ofMemMeta]
private theorem createPda_eval_on (seedBytes : List UInt8) (a : Args) (m : Memory) (md : SvmMeta)
    (hV1 : (a.2.2.1 == 0 || decide (a.2.1 > MAX_PDA_SEEDS) || (a.2.1 != 0 && a.1 == 0)) = false)
    (hV2 : (a.2.1 != 0 && a.1.toNat % 8 != 0) = false)
    (hDec : decodeSignerSeedGroup m a.1 a.2.1.toNat = some seedBytes)
    (hOn : LeanSVM.Ed25519.isOffCurveBytes
      (Sha256.hash (seedBytes ++ (SvmState.ofMemMeta m md).readBytes a.2.2.1 32 ++ pdaMarkerBytes)) = true) :
    solanaSyscallSem.call "sol_create_program_address" a m md =
      if a.2.2.2.1 == 0 then none
      else some (0, ((SvmState.ofMemMeta m md).writeBytes a.2.2.2.1
        (Sha256.hash (seedBytes ++ (SvmState.ofMemMeta m md).readBytes a.2.2.1 32 ++ pdaMarkerBytes))).mem, md) := by
  change (match sysCreateProgramAddress a.1 a.2.1 a.2.2.1 a.2.2.2.1 (SvmState.ofMemMeta m md) with
    | .ok rc s => some (rc, s.mem, s.toMeta) | .err _ _ => none) = _
  unfold sysCreateProgramAddress
  simp only [hV1, hV2, Bool.false_eq_true, ↓reduceIte, SvmState.mem_ofMemMeta, hDec, hOn]
  cases (a.2.2.2.1 == 0)
  · simp only [Bool.false_eq_true, ↓reduceIte, writeBytes_meta, SvmState.toMeta_ofMemMeta]
  · rfl
theorem createPda_spillFrame (S F : Ptr → Prop) (a : Args) (md : SvmMeta) (irMem machMem : Memory)
    (rv : UInt64) (mem' : Memory) (env' : Host) (hAgree : MemAgreeOutside S irMem machMem)
    (hSafe : (a.2.2.1 == 0 || a.2.1 > MAX_PDA_SEEDS || (a.2.1 != 0 && (a.1 == 0 || a.1.toNat % 8 != 0))) = false →
      decodeSignerSeedGroup irMem a.1 a.2.1.toNat = decodeSignerSeedGroup machMem a.1 a.2.1.toNat ∧
      BytesVisible S a.2.2.1 32 ∧ (a.2.2.2.1 ≠ 0 → a.2.2.2.1.toNat + 32 ≤ 2 ^ 64 ∧ BufferSeparated a.2.2.2.1 32 F)) :
    SpillFrame S F (fun m => solanaSyscallSem.call "sol_create_program_address" a m md)
      irMem machMem rv mem' env' :=
  sfOf fun hCall => by
  have hC : (match sysCreateProgramAddress a.1 a.2.1 a.2.2.1 a.2.2.2.1 (SvmState.ofMemMeta irMem md) with
    | .ok rc s => some (rc, s.mem, s.toMeta) | .err _ _ => none) = some (rv, mem', env') := hCall
  cases hV1 : (a.2.2.1 == 0 || decide (a.2.1 > MAX_PDA_SEEDS) || (a.2.1 != 0 && a.1 == 0))
  case true =>
    unfold sysCreateProgramAddress at hC
    simp only [hV1, ↓reduceIte] at hC
    cases hC
  case false =>
    cases hV2 : (a.2.1 != 0 && a.1.toNat % 8 != 0)
    case true =>
      unfold sysCreateProgramAddress at hC
      simp only [hV1, Bool.false_eq_true, ↓reduceIte, hV2] at hC
      cases hC
    case false =>
      have hGuard : (a.2.2.1 == 0 || a.2.1 > MAX_PDA_SEEDS ||
          (a.2.1 != 0 && (a.1 == 0 || a.1.toNat % 8 != 0))) = false := by
        simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hV1 hV2 ⊢
        rcases hV2 with hZ | hMod
        · exact ⟨hV1.1, Or.inl hZ⟩
        · exact ⟨hV1.1, hV1.2.elim (fun h => Or.inl h) (fun h => Or.inr ⟨h, hMod⟩)⟩
      obtain ⟨hDecEq, hPidVis, hOutSpec⟩ := hSafe hGuard
      cases hd : decodeSignerSeedGroup irMem a.1 a.2.1.toNat with
      | none =>
        unfold sysCreateProgramAddress at hC
        simp only [hV1, hV2, Bool.false_eq_true, ↓reduceIte, SvmState.mem_ofMemMeta, hd] at hC
        cases hC
      | some seedBytes =>
        have hPidEq := readBytes_agree S (SvmState.ofMemMeta irMem md) (SvmState.ofMemMeta machMem md)
          a.2.2.1 32 hAgree hPidVis
        have hDigLen : (Sha256.hash
            (seedBytes ++ (SvmState.ofMemMeta machMem md).readBytes a.2.2.1 32 ++ pdaMarkerBytes)).length = 32 :=
          Sha256.hash_length _
        cases hOff : LeanSVM.Ed25519.isOffCurveBytes
            (Sha256.hash (seedBytes ++ (SvmState.ofMemMeta machMem md).readBytes a.2.2.1 32 ++ pdaMarkerBytes))
        · have hOffIr : LeanSVM.Ed25519.isOffCurveBytes
              (Sha256.hash (seedBytes ++ (SvmState.ofMemMeta irMem md).readBytes a.2.2.1 32 ++ pdaMarkerBytes)) =
              false := hPidEq ▸ hOff
          rw [createPda_eval_off seedBytes a irMem md hV1 hV2 hd hOffIr] at hCall
          cases hCall
          exact ⟨machMem, createPda_eval_off seedBytes a machMem md hV1 hV2 (hDecEq ▸ hd) hOff,
            hAgree, fun _ _ => rfl⟩
        · have hOnIr : LeanSVM.Ed25519.isOffCurveBytes
              (Sha256.hash (seedBytes ++ (SvmState.ofMemMeta irMem md).readBytes a.2.2.1 32 ++ pdaMarkerBytes)) =
              true := hPidEq ▸ hOff
          rw [createPda_eval_on seedBytes a irMem md hV1 hV2 hd hOnIr] at hCall
          rw [createPda_eval_on seedBytes a machMem md hV1 hV2 (hDecEq ▸ hd) hOff]
          cases hZ : (a.2.2.2.1 == 0)
          · simp only [hZ, Bool.false_eq_true, ↓reduceIte] at hCall ⊢
            have hNZ : a.2.2.2.1 ≠ 0 := by simpa using hZ
            obtain ⟨hWrap, hSep⟩ := hOutSpec hNZ
            cases hCall
            rw [hPidEq]
            exact ⟨_, rfl, writeBytes_agree S (SvmState.ofMemMeta irMem md) (SvmState.ofMemMeta machMem md)
                a.2.2.2.1 _ hAgree,
              fun addr hF => wb_out (SvmState.ofMemMeta machMem md) a.2.2.2.1 addr _ 32 hDigLen hWrap hSep hF⟩
          · simp only [hZ, ↓reduceIte] at hCall
            cases hCall
private theorem rejected_spillFrame {S F : Ptr → Prop} {a : Args} {env : Host} {irMem machMem : Memory}
    {rv : UInt64} {mem' : Memory} {env' : Host} (rejected : Rejected a irMem env) :
    SpillFrame S F (fun m => solanaSyscallSem.call "sol_invoke_signed_c" a m env) irMem machMem rv mem' env' :=
  sfOf fun hCall => by
  change (match sysInvokeSignedC a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2 (SvmState.ofMemMeta irMem env) with
    | .ok rc s' => some (rc, s'.mem, s'.toMeta)
    | .err _ _ => none) = _ at hCall
  rw [rejected_err (s := SvmState.ofMemMeta irMem env) rejected] at hCall
  cases hCall
theorem invokeSigned_spillFrame_sub (S F priv : Ptr → Prop) (hS : ∀ a, S a → priv a)
    (hF : ∀ a, F a → priv a) (a : Args) (env : Host) (irMem machMem : Memory)
    (rv : UInt64) (mem' : Memory) (env' : Host) (hAgree : MemAgreeOutside S irMem machMem)
    (hc : HostMemoryContract priv env a irMem machMem) :
    SpillFrame S F (fun m => solanaSyscallSem.call "sol_invoke_signed_c" a m env) irMem machMem rv mem' env' :=
  sfOf fun hCall => by
  have hAgPriv : MemAgreeOutside priv irMem machMem := fun addr hNP => hAgree addr fun h => hNP (hS addr h)
  let inv := invocation irMem env a
  let p1 := cpiProp env irMem inv
  let p2 := cpiProp env machMem inv
  obtain ⟨hRc, hProp⟩ := hc.handler.cpi irMem machMem inv hAgPriv hc.inputsVisible
  have hR1 : CpiReady irMem p1 env a := by
    have hC := hCall
    simp only [solanaSyscallSem] at hC
    unfold sysInvokeSignedC at hC
    obtain ⟨hPtr, hC⟩ := step_ite hC
    simp only [SvmState.ofMemMeta, hc.baselineNone, Option.isSome_none, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte] at hC
    obtain ⟨hPv, hC⟩ := step_ite hC
    obtain ⟨hRc0, hC⟩ := step_ite hC
    obtain ⟨hBal, hC⟩ := step_ite hC
    obtain ⟨hLen, hC⟩ := step_ite hC
    obtain ⟨hBud, _⟩ := step_ite hC
    have hPv' := Bool.or_eq_false_iff.mp hPv
    have hPtr' := Bool.or_eq_false_iff.mp hPtr
    have hLens : cpiInfoLensValid env.callerSlots (decodeCpiInfos irMem a.2.1 a.2.2.1.toNat) = true := by
      simpa [SvmState.ofMemMeta] using hPtr'.2
    exact ⟨hPtr'.1, by simpa [inv, invocation] using hPv'.1, by simpa [inv, invocation] using hPv'.2,
      hLens, hc.baselineNone,
      Prod.ext (by simpa [inv, invocation, bne] using hRc0) rfl,
      by simpa [inv, invocation, p1, cpiProp, SvmState.ofMemMeta, hc.baselineNone] using hBal,
      by simpa [inv, invocation, p1, cpiProp] using hLen, by simpa [inv, invocation, p1, cpiProp] using hBud⟩
  have hR2 : CpiReady machMem p2 env a :=
    { pointers := hR1.pointers, privileges := hc.invEq ▸ hc.privValidEq ▸ hR1.privileges,
      infos := hc.invEq ▸ hc.infosValidEq ▸ hR1.infos, baseline := hc.baselineNone,
      recorded := by
        change cpiInfoLensValid (invocation machMem env a).callerSlots (invocation machMem env a).infos = true
        rw [← hc.invEq]
        exact hR1.recorded,
      callee := hc.invEq ▸ Prod.ext (hRc.symm.trans (by simpa [inv] using congrArg Prod.fst hR1.callee)) rfl,
      balanced := by
        rw [← hc.invEq]
        change cpiLamportsBalanced machMem p2 inv = true
        rw [← hc.balancedEq]
        exact hR1.balanced
      lengths := hc.invEq ▸ hc.dataLensEq ▸ hR1.lengths, budget := hc.invEq ▸ hc.dataIncEq ▸ hR1.budget }
  have hInvEq := hc.invEq
  have ⟨h1, h2, hObs⟩ := invoke_calls_agree (fun _ => priv) (dummyIn priv irMem env) irMem machMem p1 p2 env a
    hR1 hR2 hAgPriv hProp hInvEq (hInvEq ▸ hc.windowsEq) (hInvEq ▸ hc.dataIncEq)
    (by
      simp only [cpiReturn, ← hInvEq]
      rw [hc.handler.retData irMem machMem (invocation irMem env a) hAgPriv hc.inputsVisible])
    (by
      rw [← hInvEq]
      exact cpiCallOf_agree hAgPriv (hc.returnedEq hR1.lengths) hc.inputsVisible)
  dsimp only at h1 h2 hObs
  rw [h1] at hCall
  cases hCall
  have hNoWin : ∀ addr, priv addr →
      ((cpiWindows machMem p2 env (invocation machMem env a)).any (·.contains addr)) = false :=
    fun addr hP => Bool.eq_false_iff.mpr fun h => by
      obtain ⟨w, hw, hcW⟩ := List.any_eq_true.mp h
      rw [← hInvEq] at hw
      rw [hc.windowsDisjoint hR1.lengths w hw addr hP] at hcW
      cases hcW
  refine ⟨_, by rw [show cpiHost irMem p1 env (invocation irMem env a) =
                      cpiHost machMem p2 env (invocation machMem env a) from hObs.2.1]
                exact h2, fun addr hNotS => ?_, fun addr hAddrF => ?_⟩
  · by_cases hP : priv addr
    · have hAny2 := hNoWin addr hP
      have hAny1 : ((cpiWindows irMem p1 env (invocation irMem env a)).any (·.contains addr)) = false := by
        show ((cpiWindows irMem p1 env inv).any (·.contains addr)) = false
        rw [hc.windowsEq, hInvEq]
        exact hAny2
      simp only [cpiMemory, hAny1, hAny2, Bool.false_eq_true, ↓reduceIte]
      exact hAgree addr hNotS
    · exact hObs.2.2 addr hP
  · simp only [cpiMemory, hNoWin addr (hF addr hAddrF), Bool.false_eq_true, ↓reduceIte]
theorem invokeSigned_spillFrame (priv : Ptr → Prop) (a : Args) (env : Host) (irMem machMem : Memory)
    (rv : UInt64) (mem' : Memory) (env' : Host) (hAgree : MemAgreeOutside priv irMem machMem)
    (hc : HostMemoryContract priv env a irMem machMem) :
    SpillFrame priv priv (fun m => solanaSyscallSem.call "sol_invoke_signed_c" a m env) irMem machMem rv mem' env' :=
  invokeSigned_spillFrame_sub priv priv priv (fun _ h => h) (fun _ h => h)
    a env irMem machMem rv mem' env' hAgree hc
/-! ### 4. `defaultCpiHandler_respects_private`, Negative Privacy & `reach_host_spillFrame` -/
theorem defaultCpiHandler_respects_private (priv : Ptr → Prop) :
    HostRespectsPrivate priv defaultCpiHandler (fun _ _ => none) :=
  RuntimeCpiPrivacy.defaultCpiHandler_respects_private priv
theorem arbitrary_cpi_not_private :
    ¬ LowerEffects.Respects (fun a => a = 99) "sol_invoke_signed_c" ∧
    ¬ HostRespectsPrivate (fun a => a = 99) inspectingHost.cpiHandler inspectingHost.cpiReturnDataHandler := by
  refine ⟨invoke_does_not_respect_arbitrary_privacy, fun hResp => ?_⟩
  have hVis : CpiInputsVisible (fun a => a = 99) zeroMemory privateByteMemory
      (invocation zeroMemory inspectingHost emptyCpiArgs) := by
    refine ⟨fun off ho h => ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have : (0 + UInt64.ofNat off).toNat = 99 := congrArg UInt64.toNat h
      simp at this
      omega
    · intro _ ho _
      simp [invocation, decodeCpiInvocation, emptyCpiArgs, zeroMemory, memReadU64, memReadU32] at ho
    · intro _ ho _
      simp [invocation, decodeCpiInvocation, emptyCpiArgs, zeroMemory, memReadU64, memReadU32] at ho
    · intro _ hm
      simp [invocation, decodeCpiInvocation, emptyCpiArgs, zeroMemory, memReadU64, memReadU32, decodeCpiMetas] at hm
    · intro _ _ hi
      cases hi
    · intro _ hcs
      simp [invocation, decodeCpiInvocation, emptyCpiArgs, inspectingHost] at hcs
  have hEq := (hResp.cpi zeroMemory privateByteMemory _ cpi_private_inputs_agree.1 hVis).1
  simp [inspectingHost, zeroMemory, privateByteMemory] at hEq
private abbrev HashArgsSafe (vis prot : Ptr → Prop) (a : Args) (env : Host) (irMem : Memory) : Prop :=
  ShaValid a.1 a.2.1 a.2.2.1 → SlicesVisible vis (SvmState.ofMemMeta irMem env) a.1 a.2.1.toNat ∧
    a.2.2.1.toNat + 32 ≤ 2 ^ 64 ∧ BufferSeparated a.2.2.1 32 prot
/-- Argument-level privacy (`vis`, `priv`) and active-spill separation (`prot`) contract covering all
    17 `supportedHostSyscalls`. Output buffers only need separation from `prot` (active/saved spills),
    permitting syscalls to overwrite and clear inactive dirty bytes in `vis \ prot`. -/
def SyscallArgsSafe (vis prot priv : Ptr → Prop) (sym : String) (a : Args) (env : Host)
    (irMem machMem : Memory) : Prop :=
  match sym with
  | "sol_log_" => BytesVisible vis a.1 a.2.1.toNat
  | "sol_log_64_" | "sol_log_compute_units_" => True
  | "sol_memcpy_" => a.2.2.1 ≠ 0 →
      (a.1.toNat + a.2.2.1.toNat ≤ a.2.1.toNat ∨ a.2.1.toNat + a.2.2.1.toNat ≤ a.1.toNat) →
      BytesVisible vis a.2.1 a.2.2.1.toNat ∧
      a.1.toNat + a.2.2.1.toNat ≤ 2 ^ 64 ∧ BufferSeparated a.1 a.2.2.1.toNat prot
  | "sol_memset_" => ∀ addr, prot addr → ¬ MemsetWrites a.1 a.2.2.1 addr
  | "sol_memcmp_" => a.2.2.2.1.toNat % 4 = 0 →
      BytesVisible vis a.1 a.2.2.1.toNat ∧ BytesVisible vis a.2.1 a.2.2.1.toNat ∧
      BufferSeparated a.2.2.2.1 4 prot
  | "sol_sha256" | "sol_keccak256" | "sol_blake3" => HashArgsSafe vis prot a env irMem
  | "sol_secp256k1_recover" => a.1 ≠ 0 → a.2.2.1 ≠ 0 → a.2.2.2.1 ≠ 0 → a.2.1 ≤ 3 →
      BytesVisible vis a.1 32 ∧ BytesVisible vis a.2.2.1 64 ∧
      a.2.2.2.1.toNat + 64 ≤ 2 ^ 64 ∧ BufferSeparated a.2.2.2.1 64 prot
  | "sol_get_clock_sysvar" => a.1 ≠ 0 → a.1.toNat < ACC_MEM_LO.toNat → a.1.toNat % 8 = 0 →
      a.1.toNat + 40 ≤ 2 ^ 64 ∧ BufferSeparated a.1 40 prot
  | "sol_get_rent_sysvar" => a.1 ≠ 0 → a.1.toNat < ACC_MEM_LO.toNat → a.1.toNat % 8 = 0 →
      a.1.toNat + 24 ≤ 2 ^ 64 ∧ BufferSeparated a.1 24 prot
  | "sol_set_return_data" => a.2.1 ≤ MAX_RETURN_DATA → (a.2.1.toNat ≤ env.roMapped ∨ a.1 ≠ 0) →
      BytesVisible vis a.1 a.2.1.toNat
  | "sol_get_return_data" => 0 < min a.2.1.toNat env.returnData.length →
      a.1.toNat + min a.2.1.toNat env.returnData.length ≤ 2 ^ 64 ∧
      BufferSeparated a.1 (min a.2.1.toNat env.returnData.length) prot ∧
      a.2.2.1.toNat + 32 ≤ 2 ^ 64 ∧ BufferSeparated a.2.2.1 32 prot
  | "sol_create_program_address" =>
      (a.2.2.1 == 0 || a.2.1 > MAX_PDA_SEEDS || (a.2.1 != 0 && (a.1 == 0 || a.1.toNat % 8 != 0))) = false →
      decodeSignerSeedGroup irMem a.1 a.2.1.toNat = decodeSignerSeedGroup machMem a.1 a.2.1.toNat ∧
      BytesVisible vis a.2.2.1 32 ∧
      (a.2.2.2.1 ≠ 0 → a.2.2.2.1.toNat + 32 ≤ 2 ^ 64 ∧ BufferSeparated a.2.2.2.1 32 prot)
  | "sol_try_find_program_address" =>
      (a.2.2.1 == 0 || a.2.1 > MAX_PDA_SEEDS || (a.2.1 != 0 && (a.1 == 0 || a.1.toNat % 8 != 0))) = false →
      decodeSignerSeedGroup irMem a.1 a.2.1.toNat = decodeSignerSeedGroup machMem a.1 a.2.1.toNat ∧
      BytesVisible vis a.2.2.1 32 ∧ a.2.2.2.1.toNat + 32 ≤ 2 ^ 64 ∧ BufferSeparated a.2.2.2.1 32 prot ∧
      ¬ prot a.2.2.2.2
  | "sol_invoke_signed_c" => (∀ addr, ¬ priv addr) ∨ (Rejected a irMem env ∧ Rejected a machMem env) ∨
      HostMemoryContract priv env a irMem machMem
  | _ => False
/-- Syscall-argument safety predicate over `ReachD` separating dynamic dirty bytes `D` and
    `ActiveAndSaved` spill bytes from the static privacy region `priv`. -/
abbrev HostSafePriv (p : Program) (ec : FuncCert) (hs : List FuncCert) (priv : Ptr → Prop) (x : Input) : Prop :=
  ∀ f fc d saved dst sym args ss D ir env,
    ReachD p ec hs x f fc d saved D (.stmts (.syscall dst sym args :: ss)) ir env →
    (∀ a, ProgramEndToEnd.ActiveAndSaved fc ir.stackPtr saved a → D a) →
    (∀ a, D a → priv a) →
    ∀ machMem, MemAgreeOutside D ir.mem machMem →
      HostRespectsPrivate priv env.cpiHandler env.cpiReturnDataHandler →
      SyscallArgsSafe D (ProgramEndToEnd.ActiveAndSaved fc ir.stackPtr saved) priv
        sym (evalCallArgs ir args) env ir.mem machMem
private theorem spillFrame_clear_of {S C F : Ptr → Prop}
    {op : Memory → Option (UInt64 × Memory × Host)} {irMem machMem : Memory}
    {rv : UInt64} {mem' : Memory} {env' : Host}
    (hSF : SpillFrame S F op irMem machMem rv mem' env')
    (hClear : ∀ mem2, op irMem = some (rv, mem', env') → op machMem = some (rv, mem2, env') →
      ∀ addr, C addr → mem' addr = mem2 addr) :
    SpillFrame (fun a => S a ∧ ¬ C a) F op irMem machMem rv mem' env' :=
  ⟨hSF.1, fun hIR mem2 hMach =>
    let ⟨hAg, hF⟩ := hSF.2 hIR mem2 hMach
    ⟨fun a hNot => by
       by_cases hC : C a
       · exact hClear mem2 hIR hMach a hC
       · exact hAg a fun hS => hNot ⟨hS, hC⟩,
     hF⟩⟩
private theorem spillFrame_noop_clear {S F : Ptr → Prop}
    {op : Memory → Option (UInt64 × Memory × Host)} {irMem machMem : Memory}
    {rv : UInt64} {mem' : Memory} {env' : Host}
    (hSF : SpillFrame S F op irMem machMem rv mem' env') :
    SpillFrame (fun a => S a ∧ ¬ False) F op irMem machMem rv mem' env' :=
  spillFrame_clear_of hSF (fun _ _ _ _ h => False.elim h)
private theorem writeBytes_eq_inside (s₁ s₂ : SvmState) (ptr : UInt64) :
    ∀ (bs : List UInt8) (_hNW : ptr.toNat + bs.length ≤ 2 ^ 64) (a : UInt64),
      ptr.toNat ≤ a.toNat → a.toNat < ptr.toNat + bs.length →
      (s₁.writeBytes ptr bs).mem a = (s₂.writeBytes ptr bs).mem a
  | [], _, a, hLo, hHi => by
    simp only [List.length_nil, Nat.add_zero] at hHi
    omega
  | b :: rest, hNW, a, hLo, hHi => by
    simp only [SvmState.writeBytes, List.length_cons] at hNW hHi ⊢
    cases rest with
    | nil =>
      have rEq : a = ptr := UInt64.toNat_inj.mp (by
        simp only [List.length_nil] at hHi
        omega)
      subst rEq
      simp [SvmState.writeBytes, SvmState.writeU8]
    | cons b2 rest2 =>
      simp only [List.length_cons] at hNW
      have hP1 : (ptr + 1).toNat = ptr.toNat + 1 := by
        rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
      have hNW' : (ptr + 1).toNat + (b2 :: rest2).length ≤ 2 ^ 64 := by
        rw [hP1]
        simp only [List.length_cons]
        omega
      by_cases hEq : a = ptr
      · subst hEq
        rw [SvmState.writeBytes_mem_outside (s₁.writeU8 a b) (a + 1) (b2 :: rest2) a hNW'
            (Or.inl (by
              rw [hP1]
              omega)),
          SvmState.writeBytes_mem_outside (s₂.writeU8 a b) (a + 1) (b2 :: rest2) a hNW'
            (Or.inl (by
              rw [hP1]
              omega))]
        simp [SvmState.writeU8]
      · have hLt : (ptr + 1).toNat ≤ a.toNat := by
          have : a.toNat ≠ ptr.toNat := fun h => hEq (UInt64.toNat_inj.mp h)
          rw [hP1]
          omega
        exact writeBytes_eq_inside (s₁.writeU8 ptr b) (s₂.writeU8 ptr b) (ptr + 1)
          (b2 :: rest2) hNW' a hLt (by
            rw [hP1]
            simp only [List.length_cons] at hHi ⊢
            omega)
private theorem writeU8_eq_written {s₁ s₂ : SvmState} {p a : UInt64} {b : UInt8}
    (h : a = p ∨ s₁.mem a = s₂.mem a) : (s₁.writeU8 p b).mem a = (s₂.writeU8 p b).mem a := by
  simp only [SvmState.writeU8]
  split
  · rfl
  · rename_i hBeq
    exact h.elim (fun hEq => absurd (beq_iff_eq.mpr hEq) hBeq) id
private theorem writeU32_preserves_eq {s₁ s₂ : SvmState} {p a : UInt64} {v : UInt32}
    (hEq : s₁.mem a = s₂.mem a) : (s₁.writeU32 p v).mem a = (s₂.writeU32 p v).mem a := by
  simp only [SvmState.writeU32, SvmState.writeU16]
  exact writeU8_eq_written (Or.inr (writeU8_eq_written (Or.inr (writeU8_eq_written (Or.inr
    (writeU8_eq_written (Or.inr hEq)))))))
private theorem writeU32_eq_written (s₁ s₂ : SvmState) (p a : UInt64) (v : UInt32)
    (hNW : p.toNat + 4 ≤ 2 ^ 64)
    (hLo : p.toNat ≤ a.toNat) (hHi : a.toNat < p.toNat + 4) :
    (s₁.writeU32 p v).mem a = (s₂.writeU32 p v).mem a := by
  have h21 : p + 2 + 1 = p + 3 := by
    rw [UInt64.add_assoc]
    rfl
  obtain ⟨j, hj, rfl⟩ : ∃ j < 4, a = p + UInt64.ofNat j := by
    refine ⟨a.toNat - p.toNat, by omega, UInt64.toNat_inj.mp ?_⟩
    rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  simp only [SvmState.writeU32, SvmState.writeU16, h21]
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl
  · exact writeU8_eq_written (Or.inr (writeU8_eq_written (Or.inr (writeU8_eq_written (Or.inr
      (writeU8_eq_written (Or.inl (by simp))))))))
  · exact writeU8_eq_written (Or.inr (writeU8_eq_written (Or.inr (writeU8_eq_written (Or.inl rfl)))))
  · exact writeU8_eq_written (Or.inr (writeU8_eq_written (Or.inl rfl)))
  · exact writeU8_eq_written (Or.inl rfl)
private theorem writeU64_eq_written (s₁ s₂ : SvmState) (p a v : UInt64)
    (hNW : p.toNat + 8 ≤ 2 ^ 64)
    (h : (p.toNat ≤ a.toNat ∧ a.toNat < p.toNat + 8) ∨ s₁.mem a = s₂.mem a) :
    (s₁.writeU64 p v).mem a = (s₂.writeU64 p v).mem a := by
  simp only [SvmState.writeU64]
  have hU4 : (p + 4).toNat = p.toNat + 4 := by
    rw [UInt64.toNat_add, show (4 : UInt64).toNat = 4 from rfl, Nat.mod_eq_of_lt (by omega)]
  rcases h with ⟨hLo, hHi⟩ | hEq
  · by_cases h4 : a.toNat < p.toNat + 4
    · exact writeU32_preserves_eq (writeU32_eq_written s₁ s₂ p a v.toUInt32 (by omega) hLo h4)
    · exact writeU32_eq_written _ _ (p + 4) a (v >>> 32).toUInt32 (by omega) (by omega) (by omega)
  · exact writeU32_preserves_eq (writeU32_preserves_eq hEq)
private theorem writeU64_clock_step {s₁ s₂ : SvmState} {p addr v : UInt64} {k : Nat}
    (hNW : p.toNat + 40 ≤ 2 ^ 64) (hk : k ≤ 32)
    (h : s₁.mem addr = s₂.mem addr ∨ (p.toNat + k ≤ addr.toNat ∧ addr.toNat < p.toNat + k + 8)) :
    (s₁.writeU64 (p + UInt64.ofNat k) v).mem addr = (s₂.writeU64 (p + UInt64.ofNat k) v).mem addr := by
  have hP : (p + UInt64.ofNat k).toNat = p.toNat + k := by
    rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  exact writeU64_eq_written s₁ s₂ (p + UInt64.ofNat k) addr v (by omega)
    (h.symm.imp (fun ⟨hl, hh⟩ => ⟨by omega, by omega⟩) id)
private theorem writeU64_clock5_eq (s₁ s₂ : SvmState) (p addr v0 v1 v2 v3 v4 : UInt64)
    (hNW : p.toNat + 40 ≤ 2 ^ 64) (hLo : p.toNat ≤ addr.toNat) (hHi : addr.toNat < p.toNat + 40) :
    (((((s₁.writeU64 p v0).writeU64 (p + 8) v1).writeU64 (p + 16) v2).writeU64 (p + 24) v3).writeU64
        (p + 32) v4).mem addr =
    (((((s₂.writeU64 p v0).writeU64 (p + 8) v1).writeU64 (p + 16) v2).writeU64 (p + 24) v3).writeU64
        (p + 32) v4).mem addr := by
  have adv : ∀ (k : Nat) (t₁ t₂ : SvmState) (v : UInt64), k ≤ 32 →
      (t₁.mem addr = t₂.mem addr ∨ p.toNat + k ≤ addr.toNat) →
      ((t₁.writeU64 (p + UInt64.ofNat k) v).mem addr = (t₂.writeU64 (p + UInt64.ofNat k) v).mem addr ∨
        p.toNat + (k + 8) ≤ addr.toNat) := fun k t₁ t₂ v hk h =>
    if hLt : addr.toNat < p.toNat + k + 8 then
      Or.inl (writeU64_clock_step hNW hk (h.imp id (fun hGe => ⟨hGe, hLt⟩)))
    else
      h.elim (fun hEq => Or.inl (writeU64_clock_step hNW hk (Or.inl hEq))) (fun _ => Or.inr (by omega))
  have s0 := adv 0 s₁ s₂ v0 (by decide) (Or.inr hLo)
  have s1 := adv 8 _ _ v1 (by decide) s0
  have s2 := adv 16 _ _ v2 (by decide) s1
  have s3 := adv 24 _ _ v3 (by decide) s2
  simpa only [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero, show UInt64.ofNat 8 = 8 from rfl,
    show UInt64.ofNat 16 = 16 from rfl, show UInt64.ofNat 24 = 24 from rfl,
    show UInt64.ofNat 32 = 32 from rfl] using
    writeU64_clock_step hNW (by decide) (s3.imp id fun h => ⟨h, hHi⟩)
private theorem hash32_clear_spillFrame (D F : Ptr → Prop) (h : List UInt8 → List UInt8)
    (hLen : ∀ m, (h m).length = 32) (a : Args) (md : SvmMeta) (irMem machMem : Memory)
    (rv : UInt64) (mem' : Memory) (env' : Host) (hAgree : MemAgreeOutside D irMem machMem)
    (hSafe : ShaValid a.1 a.2.1 a.2.2.1 → SlicesVisible D (SvmState.ofMemMeta irMem md) a.1 a.2.1.toNat ∧
      a.2.2.1.toNat + 32 ≤ 2 ^ 64 ∧ BufferSeparated a.2.2.1 32 F) :
    SpillFrame (fun addr => D addr ∧ ¬ (ShaValid a.1 a.2.1 a.2.2.1 ∧ a.2.2.1.toNat ≤ addr.toNat ∧
        addr.toNat < a.2.2.1.toNat + 32)) F
      (fun m => match if a.2.2.1 == 0 || (a.2.1 != 0 && (a.1 == 0 || a.1.toNat % 8 != 0)) ||
            a.2.1 > 20000 || (SvmState.ofMemMeta m md).hasNullSlice a.1 a.2.1.toNat then SvmStep.err Err.invalidArgument (SvmState.ofMemMeta m md)
          else let st := SvmState.ofMemMeta m md
               SvmStep.ok 0 (st.writeBytes a.2.2.1 (h (st.readSliceVec a.1 a.2.1.toNat))) with
        | SvmStep.ok rc s => some (rc, s.mem, s.toMeta) | SvmStep.err _ _ => none)
      irMem machMem rv mem' env' :=
  spillFrame_clear_of (hash32_spillFrame D F h hLen a md irMem machMem rv mem' env' hAgree hSafe)
    (fun mem2 hIR hMach addr ⟨hV, hLo, hHi⟩ => by
      have hV' : (a.2.2.1 == 0 || (a.2.1 != 0 && (a.1 == 0 || a.1.toNat % 8 != 0)) ||
          a.2.1 > 20000) = false := hV
      have hRd := readSlices_agree D (SvmState.ofMemMeta irMem md) (SvmState.ofMemMeta machMem md)
        a.1 a.2.1.toNat hAgree (hSafe hV).1
      have hAg := nullSlices_agree D (SvmState.ofMemMeta irMem md) (SvmState.ofMemMeta machMem md)
        a.1 a.2.1.toNat hAgree (hSafe hV).1 rfl
      cases hN : (SvmState.ofMemMeta irMem md).hasNullSlice a.1 a.2.1.toNat with
      | true => simp [hV', hN] at hIR
      | false =>
      have hNM := hAg.symm.trans hN
      simp only [hV', hN, hNM, Bool.or_false, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
        Prod.mk.injEq] at hIR hMach
      rw [← hIR.2.1, ← hMach.2.1, hRd]
      exact writeBytes_eq_inside _ _ a.2.2.1 _ (by
        rw [hLen]
        exact (hSafe hV).2.1) addr hLo (hLen _ ▸ hHi))
private theorem memcpy_loop_clear {S : Ptr → Prop} (dst src len : UInt64)
    (hWrap : dst.toNat + len.toNat ≤ 2 ^ 64)
    (hVisIdx : ∀ idx < len.toNat, ¬ S (src + UInt64.ofNat idx)) :
    ∀ n (_hN : n ≤ len.toNat) (s₁ s₂ : SvmState), MemAgreeOutside S s₁.mem s₂.mem →
      ∀ j < len.toNat, len.toNat - n ≤ j →
        (sysMemcpy.loop dst src len n s₁).mem (dst + UInt64.ofNat j) =
        (sysMemcpy.loop dst src len n s₂).mem (dst + UInt64.ofNat j)
  | 0, _, _, _, _, j, _, hjGe => by omega
  | k + 1, hk, s₁, s₂, hAg, j, hjLt, hjGe => by
    unfold sysMemcpy.loop
    let offNat := len.toNat - (k + 1)
    let offU64 : UInt64 := UInt64.ofNat offNat
    have hOffLt : offNat < len.toNat := by omega
    have hSrcEq : s₁.readU8 (src + offU64) = s₂.readU8 (src + offU64) :=
      hAg _ (hVisIdx offNat hOffLt)
    have hAgNext : MemAgreeOutside S
        (s₁.writeU8 (dst + offU64) (s₁.readU8 (src + offU64))).mem
        (s₂.writeU8 (dst + offU64) (s₂.readU8 (src + offU64))).mem := by
      rw [hSrcEq]
      exact svmWr8 _ _ hAg
    by_cases hJ : j = offNat
    · subst hJ
      have hRec : ∀ m (_hm : m ≤ k) (t₁ t₂ : SvmState),
          t₁.mem (dst + UInt64.ofNat offNat) = t₂.mem (dst + UInt64.ofNat offNat) →
          (sysMemcpy.loop dst src len m t₁).mem (dst + UInt64.ofNat offNat) =
          (sysMemcpy.loop dst src len m t₂).mem (dst + UInt64.ofNat offNat) := by
        intro m
        induction m with
        | zero =>
          intro _ _ _ hEq
          exact hEq
        | succ m' ihm =>
          intro hm' t₁ t₂ hEq
          unfold sysMemcpy.loop
          have hNe : dst + UInt64.ofNat offNat ≠ dst + (len.toNat - (m' + 1)).toUInt64 := by
            intro h
            have h1 := congrArg UInt64.toNat h
            rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.toNat_ofNat',
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
            omega
          apply ihm (by omega)
          simp only [SvmState.writeU8, beq_false_of_ne hNe, Bool.false_eq_true, ↓reduceIte]
          exact hEq
      apply hRec k (Nat.le_refl _)
      rw [hSrcEq]
      dsimp only [SvmState.writeU8, offU64, offNat]
      simp only [beq_self_eq_true, ↓reduceIte]
    · exact memcpy_loop_clear dst src len hWrap hVisIdx k (by omega) _ _ hAgNext j hjLt (by omega)
private theorem hostMemoryContract_symm {priv : Ptr → Prop} {env : Host} {a : Args}
    {m₁ m₂ : Memory} (hAg : MemAgreeOutside priv m₁ m₂) (h : HostMemoryContract priv env a m₁ m₂) :
    HostMemoryContract priv env a m₂ m₁ := by
  have hInv := h.invEq
  obtain ⟨hKey, hData, hMetas, hKeys, hInfos, hSlots⟩ := h.inputsVisible
  have hDec := eqDecodeCpiMetas (n := (invocation m₁ env a).metasLen.toNat) hAg hMetas
  refine
    { handler := h.handler, baselineNone := h.baselineNone, invEq := hInv.symm,
      inputsVisible := ?_, privValidEq := ?_, infosValidEq := ?_, balancedEq := ?_,
      dataLensEq := ?_, dataIncEq := ?_, returnedEq := ?_, windowsEq := ?_, windowsDisjoint := ?_ }
  · rw [← hInv]
    refine ⟨hKey, hData, hMetas, fun m hm => hKeys m (hDec ▸ hm), fun idx info hi => ?_,
      fun cs hcs => ⟨(hSlots cs hcs).1, fun hx idx => ?_⟩⟩
    · obtain ⟨h1, h2, h3⟩ := hInfos idx info hi
      exact ⟨h1.symm, h2.symm, h3⟩
    · obtain ⟨flags, h3⟩ := (hSlots cs hcs).2 hx idx
      exact ⟨fun m hm => ⟨(flags m (hDec ▸ hm)).1.symm, (flags m (hDec ▸ hm)).2.symm⟩, h3⟩
  · rw [← hInv]; exact h.privValidEq.symm
  · rw [← hInv]; exact h.infosValidEq.symm
  · simp only [pOf, ← hInv]; exact h.balancedEq.symm
  · simp only [pOf, ← hInv]; exact h.dataLensEq.symm
  · simp only [pOf, ← hInv]; exact h.dataIncEq.symm
  · intro checked
    have before := h.dataLensEq
    simp only [pOf, ← hInv] at checked before ⊢
    exact (h.returnedEq (before.trans checked)).symm
  · simp only [pOf, ← hInv]; exact h.windowsEq.symm
  · intro checked w hw
    have before := h.dataLensEq
    simp only [pOf, ← hInv] at checked before hw ⊢
    exact h.windowsDisjoint (before.trans checked) w (h.windowsEq ▸ hw)

/-- The inputs of a syscall are in bytes the two memories share, so its argument contract
    does not depend on which of them is the IR's. -/
theorem syscallArgsSafe_symm {D A priv : Ptr → Prop} {sym : String} {a : Args} {env : Host}
    {m₁ m₂ : Memory} (hSub : ∀ x, D x → priv x) (hAg : MemAgreeOutside D m₁ m₂)
    (h : SyscallArgsSafe D A priv sym a env m₁ m₂) :
    SyscallArgsSafe D A priv sym a env m₂ m₁ := by
  have hAgPriv : MemAgreeOutside priv m₁ m₂ := fun x hx => hAg x fun hd => hx (hSub x hd)
  unfold SyscallArgsSafe at h ⊢
  split at h
  case h_18 => exact h.elim
  all_goals try dsimp only at h ⊢
  all_goals try exact h
  case h_7 | h_8 | h_9 =>
    unfold HashArgsSafe at h ⊢
    intro hv
    obtain ⟨hVis, hRest⟩ := h hv
    exact ⟨LowerSyscallFraming.slicesVisible_agree D _ (SvmState.ofMemMeta m₂ env) _ _ hAg hVis, hRest⟩
  case h_15 =>
    intro hv
    exact ⟨(h hv).1.symm, (h hv).2⟩
  case h_16 =>
    intro hv
    exact ⟨(h hv).1.symm, (h hv).2⟩
  case h_17 =>
    exact h.imp_right (Or.imp (fun rejected => ⟨rejected.2, rejected.1⟩) (hostMemoryContract_symm hAgPriv))

/-- On one memory with no private bytes the spill rule asks nothing. -/
private theorem spillFrame_nothing_private {S F priv : Ptr → Prop} {op : Memory → Option (UInt64 × Memory × Host)}
    {irMem : Memory} {rv : UInt64} {mem' : Memory} {env' : Host} (empty : ∀ a, ¬ priv a) (hF : ∀ a, F a → priv a) :
    SpillFrame S F op irMem irMem rv mem' env' :=
  sfOf fun run => ⟨mem', run, fun _ _ => rfl, fun a inF => absurd (hF a inF) (empty a)⟩

/-- The spill rule at one syscall and one machine memory. -/
theorem syscall_spillFrame_at {A D priv : Ptr → Prop} {ir : IRState} {env : Host}
    {dst : Option VReg} {sym : String} {args : Array VReg}
    (hSub : ∀ a, D a → priv a) (hF : ∀ a, A a → priv a)
    (mem : Memory) (rv : UInt64) (mem' : Memory) (env' : Host) (hAg : MemAgreeOutside D ir.mem mem)
    (hs : SyscallArgsSafe D A priv sym (evalCallArgs ir args) env ir.mem mem) :
    SpillFrame (stmtNextDirty D ir (.syscall dst sym args)) A
      (fun m => solanaSyscallSem.call sym (evalCallArgs ir args) m env) ir.mem mem rv mem' env' := by
  by_cases hSup : sym ∈ ExecutionContract.supportedHostSyscalls
  · simp only [ExecutionContract.supportedHostSyscalls, List.mem_cons, List.not_mem_nil, or_false] at hSup
    rcases hSup with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals dsimp only [SyscallArgsSafe, ProgramRefinement.stmtNextDirty,
        ProgramRefinement.stmtIsStore, Bool.false_eq_true, ↓reduceIte,
        ProgramRefinement.syscallCleared] at hs ⊢
    · exact spillFrame_noop_clear (log_spillFrame _ _ _ _ _ _ _ _ _ hAg hs)
    · exact spillFrame_noop_clear (log64_spillFrame _ _ _ _ _ _ _ _ _ _ _ _ _ hAg)
    · exact spillFrame_noop_clear (logCu_spillFrame _ _ _ _ _ _ _ _ _ hAg)
    · exact spillFrame_clear_of (memcpy_spillFrame _ _ _ _ _ _ _ _ _ hAg hs)
        (fun mem2 hIR hMach addr ⟨hNonOv, hWrap, hLo, hHi⟩ => by
          let a := evalCallArgs ir args
          by_cases hLen0 : a.2.2.1 = 0
          · rw [hLen0, UInt64.toNat_zero] at hHi
            omega
          · have ⟨hVis, _, _⟩ := hs hLen0 hNonOv
            simp only [solanaSyscallSem, sysMemcpy_eq_loop] at hIR hMach
            obtain ⟨_, hOk1⟩ := step_ite_u hIR
            obtain ⟨_, hOk2⟩ := step_ite_u hMach
            simp only [Option.some.injEq, Prod.mk.injEq] at hOk1 hOk2
            rw [← hOk1.2.1, ← hOk2.2.1]
            have hLo' : a.1.toNat ≤ addr.toNat := hLo
            have hHi' : addr.toNat < a.1.toNat + a.2.2.1.toNat := hHi
            have haLt := addr.toNat_lt
            have hj : addr.toNat - a.1.toNat < a.2.2.1.toNat := by omega
            have hEqAddr : addr = a.1 + UInt64.ofNat (addr.toNat - a.1.toNat) := UInt64.toNat_inj.mp (by
              rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega),
                Nat.mod_eq_of_lt (by omega)]
              omega)
            rw [hEqAddr]
            exact memcpy_loop_clear a.1 a.2.1 a.2.2.1 hWrap (bytesVisible_idx hVis)
              a.2.2.1.toNat (Nat.le_refl _) _ _ hAg _ hj (Nat.sub_self _ ▸ Nat.zero_le _))
    · exact spillFrame_clear_of (memset_spillFrame _ _ _ _ _ _ _ _ _ _ _ _ _ hAg hs)
        (fun mem2 hIR hMach addr ⟨j, hj, hEq⟩ => by
          let a := evalCallArgs ir args
          simp only [solanaSyscallSem, sysMemset] at hIR hMach
          obtain ⟨_, hOk1⟩ := step_ite_u hIR
          obtain ⟨_, hOk2⟩ := step_ite_u hMach
          simp only [Option.some.injEq, Prod.mk.injEq] at hOk1 hOk2
          rw [← hOk1.2.1, ← hOk2.2.1]
          simp only [memFillBytes]
          have hSubJ : (addr - (evalCallArgs ir args).1).toNat = j := by
            rw [hEq, UInt64.add_comm, UInt64.add_sub_cancel, UInt64.toNat_ofNat',
              Nat.mod_eq_of_lt (Nat.lt_trans hj (evalCallArgs ir args).2.2.1.toNat_lt)]
          simp only [hSubJ, hj, ↓reduceIte])
    · exact spillFrame_clear_of (memcmp_spillFrame _ _ _ _ _ _ _ _ _ hAg hs)
        (fun mem2 hIR hMach addr ⟨hMod4, hLo, hHi⟩ => by
          let a := evalCallArgs ir args
          have hMod4' : a.2.2.2.1.toNat % 4 = 0 := hMod4
          obtain ⟨hVA, hVB, _⟩ := hs hMod4
          have hWrap : a.2.2.2.1.toNat + 4 ≤ 2 ^ 64 := by
            have := a.2.2.2.1.toNat_lt
            omega
          simp only [solanaSyscallSem, sysMemcmp] at hIR hMach
          obtain ⟨_, hOk1⟩ := step_ite_u hIR
          obtain ⟨_, hOk2⟩ := step_ite_u hMach
          simp only [Option.some.injEq, Prod.mk.injEq] at hOk1 hOk2
          rw [← hOk1.2.1, ← hOk2.2.1]
          have hCmp := memcmpLoop_agree a.1 a.2.1 a.2.2.1.toNat 0
            (SvmState.ofMemMeta ir.mem env) (SvmState.ofMemMeta mem env) hAg
            (by simpa using hVA) (by simpa using hVB)
          change (SvmState.ofMemMeta ir.mem env).memcmpLoop a.1 a.2.1 a.2.2.1.toNat 0 =
              (SvmState.ofMemMeta mem env).memcmpLoop a.1 a.2.1 a.2.2.1.toNat 0 at hCmp
          rw [hCmp]
          exact writeU32_eq_written _ _ a.2.2.2.1 addr _ hWrap hLo hHi)
    · simp only [solanaSyscallSem, sysSha256]
      exact hash32_clear_spillFrame D A
        Sha256.hash Sha256.hash_length _ env ir.mem mem rv mem' env' hAg hs
    · simp only [solanaSyscallSem, sysKeccak256]
      exact hash32_clear_spillFrame D A
        Keccak256.hash Keccak256.hash_length _ env ir.mem mem rv mem' env' hAg hs
    · simp only [solanaSyscallSem, sysBlake3]
      exact hash32_clear_spillFrame D A
        Blake3.hash Blake3.hash_length _ env ir.mem mem rv mem' env' hAg hs
    · exact spillFrame_noop_clear (secp256k1_spillFrame _ _ _ _ _ _ _ _ _ hAg hs)
    · exact spillFrame_clear_of (clock_spillFrame _ _ _ _ _ _ _ _ _ hAg hs)
        (fun mem2 hIR hMach addr ⟨h0, hLt, hMod, hLo, hHi⟩ => by
          let a := evalCallArgs ir args
          have h0' : (evalCallArgs ir args).1 ≠ 0 := h0
          have hMod' : (evalCallArgs ir args).1.toNat % 8 = 0 := hMod
          have hAcc : ACC_MEM_LO.toNat = 0x400000000 := rfl
          have hLt' : (evalCallArgs ir args).1.toNat < ACC_MEM_LO.toNat := hAcc ▸ hLt
          have hWrap40 : a.1.toNat + 40 ≤ 2 ^ 64 := (hs h0' hLt' hMod').1
          have hC0 : ((evalCallArgs ir args).1 == 0) = false := beq_false_of_ne h0'
          have hC1 : (decide ((evalCallArgs ir args).1.toNat ≥ ACC_MEM_LO.toNat) ||
              ((evalCallArgs ir args).1.toNat % 8 != 0)) = false := by
            simp [decide_eq_false (Nat.not_le.mpr hLt'), hMod']
          simp only [solanaSyscallSem, sysGetClock, hC0, hC1, Bool.false_eq_true, ↓reduceIte,
            Option.some.injEq, Prod.mk.injEq] at hIR hMach
          rw [← hIR.2.1, ← hMach.2.1]
          exact writeU64_clock5_eq _ _ a.1 addr _ _ _ _ _ hWrap40 hLo hHi)
    · exact spillFrame_clear_of (rent_spillFrame _ _ _ _ _ _ _ _ _ hAg hs)
        (fun mem2 hIR hMach addr ⟨h0, hLt, hMod, hLo, hHi⟩ => by
          let a := evalCallArgs ir args
          have h0' : (evalCallArgs ir args).1 ≠ 0 := h0
          have hMod' : (evalCallArgs ir args).1.toNat % 8 = 0 := hMod
          have hAcc : ACC_MEM_LO.toNat = 0x400000000 := rfl
          have hLt' : (evalCallArgs ir args).1.toNat < ACC_MEM_LO.toNat := hAcc ▸ hLt
          have hC0 : ((evalCallArgs ir args).1 == 0) = false := beq_false_of_ne h0'
          have hC1 : (decide ((evalCallArgs ir args).1.toNat ≥ ACC_MEM_LO.toNat) ||
              ((evalCallArgs ir args).1.toNat % 8 != 0)) = false := by
            simp [decide_eq_false (Nat.not_le.mpr hLt'), hMod']
          simp only [solanaSyscallSem, sysGetRent, hC0, hC1, Bool.false_eq_true, ↓reduceIte,
            Option.some.injEq, Prod.mk.injEq] at hIR hMach
          rw [← hIR.2.1, ← hMach.2.1]
          exact writeBytes_eq_inside _ _ a.1 env.rent.toBytes (by
            rw [RentSysvar.toBytes_length]
            exact (hs h0 hLt' hMod).1) addr hLo hHi)
    · exact spillFrame_noop_clear ((returnData_spillFrame _ _ _ _ _ _ _ _ _ hAg).1 hs)
    · exact spillFrame_noop_clear ((returnData_spillFrame _ _ _ _ _ _ _ _ _ hAg).2 hs)
    · exact spillFrame_noop_clear (createPda_spillFrame _ _ _ _ _ _ _ _ _ hAg hs)
    · exact spillFrame_noop_clear (pda_spillFrame _ _ _ _ _ _ _ _ _ hAg hs)
    · rcases hs with empty | rejected | hs
      · obtain rfl : ir.mem = mem := funext fun a => hAg a fun h => empty a (hSub a h)
        exact spillFrame_noop_clear (spillFrame_nothing_private empty hF)
      · exact spillFrame_noop_clear (rejected_spillFrame rejected.1)
      · exact spillFrame_noop_clear
          (invokeSigned_spillFrame_sub D A
            priv hSub hF _ _ _ _ _ _ _ hAg hs)
  · refine ⟨(fun hIR => by
        simp only [ExecutionContract.solanaSyscallSem_unsupported_none sym hSup] at hIR
        cases hIR),
      (fun hIR _ _ => by
        simp only [ExecutionContract.solanaSyscallSem_unsupported_none sym hSup] at hIR
        cases hIR)⟩

/-- The spill rule at one syscall requires only its current argument contract.
    Requirements on handlers enter through the CPI case of `SyscallArgsSafe`. -/
theorem syscall_spillFrame {A D priv : Ptr → Prop} {ir : IRState} {env : Host}
    {dst : Option VReg} {sym : String} {args : Array VReg}
    (hAct : ∀ a, A a → D a) (hSub : ∀ a, D a → priv a)
    (hSafe : ∀ mem, MemAgreeOutside D ir.mem mem →
      SyscallArgsSafe D A priv sym (evalCallArgs ir args) env ir.mem mem) :
    (∀ a, A a → stmtNextDirty D ir (.syscall dst sym args) a) ∧
    (∀ mem rv mem' env', MemAgreeOutside D ir.mem mem →
      SpillFrame (stmtNextDirty D ir (.syscall dst sym args)) A
        (fun m => solanaSyscallSem.call sym (evalCallArgs ir args) m env) ir.mem mem rv mem' env') ∧
    (∀ mem, MemAgreeOutside D ir.mem mem →
      solanaSyscallSem.call sym (evalCallArgs ir args) ir.mem env = none →
      solanaSyscallSem.call sym (evalCallArgs ir args) mem env = none) := by
  have hF : ∀ a, A a → priv a := fun a ha => hSub a (hAct a ha)
  refine ⟨?_, fun mem rv mem' env' hAg =>
      syscall_spillFrame_at hSub hF mem rv mem' env' hAg (hSafe mem hAg),
    fun mem hAg hNone => ?_⟩
  · intro a ha
    refine ⟨hAct a ha, ?_⟩
    have hs := hSafe ir.mem (fun _ _ => rfl)
    by_cases hSup : sym ∈ ExecutionContract.supportedHostSyscalls
    · simp only [ExecutionContract.supportedHostSyscalls, List.mem_cons, List.not_mem_nil, or_false] at hSup
      rcases hSup with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals dsimp only [SyscallArgsSafe, ProgramRefinement.syscallCleared] at hs ⊢
      all_goals try exact False.elim
      · rintro ⟨hNonOv, _, hLo, hHi⟩
        have hNZ : (evalCallArgs ir args).2.2.1 ≠ 0 := fun h0 => by
          rw [h0, UInt64.toNat_zero] at hHi
          omega
        exact (hs hNZ hNonOv).2.2 a ⟨hLo, hHi⟩ ha
      · exact hs a ha
      · rintro ⟨hMod4, hLo, hHi⟩
        exact (hs hMod4).2.2 a ⟨hLo, hHi⟩ ha
      · rintro ⟨hV, hLo, hHi⟩
        exact (hs hV).2.2 a ⟨hLo, hHi⟩ ha
      · rintro ⟨hV, hLo, hHi⟩
        exact (hs hV).2.2 a ⟨hLo, hHi⟩ ha
      · rintro ⟨hV, hLo, hHi⟩
        exact (hs hV).2.2 a ⟨hLo, hHi⟩ ha
      · rintro ⟨h0, hLt, hMod, hLo, hHi⟩
        exact (hs h0 hLt hMod).2 a ⟨hLo, hHi⟩ ha
      · rintro ⟨h0, hLt, hMod, hLo, hHi⟩
        exact (hs h0 hLt hMod).2 a ⟨hLo, hHi⟩ ha
    · have hUn : ProgramRefinement.syscallCleared ir sym args a = False := by
        unfold ProgramRefinement.syscallCleared
        dsimp only
        split
        all_goals first | rfl | exact absurd (by simp [ExecutionContract.supportedHostSyscalls]) hSup
      rw [hUn]
      exact False.elim
  · -- the rule with the two memories exchanged: a success on `mem` is one on `ir.mem`
    cases hCall : solanaSyscallSem.call sym (evalCallArgs ir args) mem env with
    | none => rfl
    | some res =>
      obtain ⟨rv, mem', env'⟩ := res
      have hAg' : MemAgreeOutside D mem ir.mem := fun a ha => (hAg a ha).symm
      have h := syscall_spillFrame_at (ir := ir.setMem mem) (dst := dst) (args := args) hSub hF
        ir.mem rv mem' env' hAg' (syscallArgsSafe_symm hSub hAg (hSafe mem hAg))
      obtain ⟨mem2, h2⟩ := h.1 hCall
      change solanaSyscallSem.call sym (evalCallArgs ir args) ir.mem env = some (rv, mem2, env') at h2
      rw [hNone] at h2
      cases h2

/-- Polymorphic M12 `HostSafe` discharge over any privacy predicate `priv` across all 17 syscalls. -/
theorem reach_host_spillFrame_priv {p : Program} {ec : FuncCert} {hs : List FuncCert} {x : Input}
    {priv : Ptr → Prop} (hPriv : x.privateRegion = priv)
    (hResp : HostRespectsPrivate priv x.hostState.cpiHandler x.hostState.cpiReturnDataHandler)
    (hSafe : HostSafePriv p ec hs priv x) :
    HostSafe p ec hs x := by
  intro f fc d saved dst sym args ss D ir env hr hAct hDPriv
  have hSub : ∀ a, D a → priv a := hPriv ▸ hDPriv
  have hH := reach_host_handlers hr.toReach
  exact syscall_spillFrame hAct hSub fun mem agree =>
    hSafe f fc d saved dst sym args ss D ir env hr hAct hSub mem agree (hH.1 ▸ hH.2.1 ▸ hResp)

theorem reach_host_spillFrame {cert : FrameLayoutCert} {p : Program} {ec : FuncCert} {hs : List FuncCert} {x : Input}
    (_hLay : checkFrameLayout cert p = true) (_hCert : checkCertFrames cert ec hs = true)
    (hPriv : x.privateRegion = backendPrivate)
    (hResp : HostRespectsPrivate backendPrivate x.hostState.cpiHandler x.hostState.cpiReturnDataHandler)
    (hSafe : HostSafePriv p ec hs backendPrivate x) : HostSafe p ec hs x :=
  reach_host_spillFrame_priv hPriv hResp hSafe
/-! ### 5. Concrete Kernel-Checked Witness for `defaultCpiHandler` -/
def hostWitnessEntry : Func :=
  { name := "entry", labelPrefix := "", isEntry := true, params := #[0], stackAllocBytes := 16, nextVReg := 2,
    blocks := #[{ id := 0, stmts := #[.syscall (some 1) "sol_invoke_signed_c" #[0]], term := .ret 1 }] }
def hostWitnessProg : Program := { entry := hostWitnessEntry, helpers := #[], rodata := ByteArray.empty }
def hostWitnessCert : FuncCert :=
  let alloc : AllocResult :=
    { locs := ∅, orderedBlocks := hostWitnessEntry.blocks, totalStackBytes := 16, spillCount := 0,
      usesScratch := false }
  { func := hostWitnessEntry, alloc := alloc, inCert := [], outCert := [] }
def hostWitnessLayout : FrameLayoutCert := { maxDepth := 0, maxFrameBytes := 64, entryRank := 0, helperRanks := [] }
def hostWitnessInput : Input :=
  { ptr := ACC_MEM_LO, initMem := fun _ => 0, initStackSp := STACK_MEM_LO + 4096,
    rodataBase := 0, hostState := SvmState.empty.toMeta, privateRegion := backendPrivate }
private def WitnessLoc (ir : IRState) (loc : Location) : Prop :=
  (loc = .block 0 ∧ ir.vregs 0 = ACC_MEM_LO ∧ ir.mem = fun _ => 0) ∨
  (loc = .stmts [.syscall (some 1) "sol_invoke_signed_c" #[0]] ∧ ir.vregs 0 = ACC_MEM_LO ∧ ir.mem = fun _ => 0) ∨
  loc = .stmts []
private theorem hostWitness_reach {f fc d saved loc ir env}
    (hr : Reach hostWitnessProg hostWitnessCert [] hostWitnessInput f fc d saved loc ir env) :
    f = hostWitnessEntry ∧ WitnessLoc ir loc ∧ (env = hostWitnessInput.hostState ∨ loc = .stmts []) := by
  induction hr with
  | entry => exact ⟨rfl, Or.inl ⟨rfl, rfl, rfl⟩, Or.inl rfl⟩
  | callee _ hh _ _ _ ih | resume _ hh _ _ ih | calleeTagWord _ hh _ _ _ ih | resumeTagWord _ hh _ _ ih =>
    rcases ih with ⟨rfl, _, _⟩
    simp [hostWitnessProg, findHelper?] at hh
  | body _ hb ih =>
    rcases ih with ⟨rfl, ⟨h0, hv, hm⟩ | ⟨h1, _⟩ | h2, hHost⟩
    all_goals try cases h1
    all_goals try cases h2
    cases h0
    simp [hostWitnessEntry, findBlock?] at hb
    exact ⟨rfl, Or.inr (Or.inl ⟨hb ▸ rfl, hv, hm⟩),
      Or.inl (hHost.resolve_right (fun c => by cases c))⟩
  | plain _ hs ih =>
    rcases ih with ⟨rfl, ⟨h0, _⟩ | ⟨h1, _⟩ | h2, _⟩
    all_goals try cases h0
    all_goals try cases h2
    cases h1
    cases hs
  | syscall _ _ ih =>
    rcases ih with ⟨rfl, ⟨h0, _⟩ | ⟨h1, _⟩ | h2, _⟩
    all_goals try cases h0
    all_goals try cases h2
    cases h1
    exact ⟨rfl, Or.inr (Or.inr rfl), Or.inr rfl⟩
  | jump _ hb _ ht _ _ ih =>
    rcases ih with ⟨rfl, ⟨h0, _⟩ | ⟨h1, _⟩ | h2, _⟩
    all_goals try cases h1
    all_goals try cases h2
    cases h0
    simp [hostWitnessEntry, findBlock?] at hb
    subst hb
    simp [evalIRTerm] at ht
private theorem acc_spanVis (k len : Nat) (hk : k ≤ 1024) (hl : len ≤ 1024) :
    SpanVis backendPrivate (ACC_MEM_LO + UInt64.ofNat k) len := fun off ho =>
  backendPrivate_account_visible _ (by
    have hAL : ACC_MEM_LO.toNat = 0x400000000 := rfl
    have hOf : ∀ n : Nat, (UInt64.ofNat n).toNat = n % 2 ^ 64 := fun _ => rfl
    have hkM : k % 2 ^ 64 = k := Nat.mod_eq_of_lt (by omega)
    have hoM : off % 2 ^ 64 = off := Nat.mod_eq_of_lt (by omega)
    rw [UInt64.toNat_add, UInt64.toNat_add, hAL, hOf, hOf, hkM, hoM]
    omega)
theorem zeroIx_readU64 {irMem : Memory} {ixPtr : Ptr}
    (hZeroIx : ∀ off < 40, irMem (ixPtr + UInt64.ofNat off) = 0)
    (k : UInt64) (hk : k.toNat + 8 ≤ 40) : memReadU64 irMem (ixPtr + k) = 0 := by
  have hB : ∀ i : UInt64, i.toNat < 8 → irMem (ixPtr + k + i) = 0 := fun i hi => by
    have hEq : ixPtr + k + i = ixPtr + UInt64.ofNat (k.toNat + i.toNat) :=
      UInt64.toNat_inj.mp (by
        simp only [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc])
    rw [hEq]
    exact hZeroIx _ (by omega)
  have h0 : irMem (ixPtr + k) = 0 := by simpa only [UInt64.add_zero] using hB 0 (by decide)
  have h5 : irMem (ixPtr + k + 4 + 1) = 0 := by
    rw [UInt64.add_assoc]
    exact hB (4 + 1) (by decide)
  have h6 : irMem (ixPtr + k + 4 + 2) = 0 := by
    rw [UInt64.add_assoc]
    exact hB (4 + 2) (by decide)
  have h7 : irMem (ixPtr + k + 4 + 3) = 0 := by
    rw [UInt64.add_assoc]
    exact hB (4 + 3) (by decide)
  simp only [memReadU64, memReadU32, h0, hB 1 (by decide), hB 2 (by decide), hB 3 (by decide),
    hB 4 (by decide), h5, h6, h7]
  decide
/-- Shared `HostMemoryContract` builder for a zeroed 40-byte `SolInstruction` at `ixPtr`
    and empty `infos` / `seeds`, parameterized over privacy predicate `priv` and caller slots. -/
theorem zeroIxCpiContract {priv : Ptr → Prop} {ixPtr : Ptr} {env : Host} {irMem machMem : Memory}
    (hAgree : MemAgreeOutside priv irMem machMem) (hBase : env.cpiBaselineMem = none)
    (hResp : HostRespectsPrivate priv env.cpiHandler env.cpiReturnDataHandler)
    (hLowVis : SpanVis priv 0 32) (hIxVis : SpanVis priv ixPtr 40)
    (hZeroIx : ∀ off < 40, irMem (ixPtr + UInt64.ofNat off) = 0)
    (hSlotsVis : ∀ cs ∈ env.callerSlots,
      SpanVis priv cs.info.keyPtr 32 ∧
      (cs.isExecutable = true →
        SpanVis priv cs.info.ownerPtr 32 ∧ SpanVis priv cs.info.lamportsPtr 8 ∧
        SpanVis priv cs.info.dataPtr cs.info.dataLen.toNat)) :
    HostMemoryContract priv env (ixPtr, 0, 0, 0, 0) irMem machMem := by
  have hM : ∀ k : UInt64, k.toNat + 8 ≤ 40 → memReadU64 machMem (ixPtr + k) = 0 := fun k hk =>
    (eqU64 hAgree (vsh k 8 hIxVis hk)).symm.trans (zeroIx_readU64 hZeroIx k hk)
  let inv0 : CpiInvocation :=
    { progKeyPtr := 0, metasPtr := 0, metasLen := 0, dataPtr := 0, dataLen := 0,
      infos := [], seedsPtr := 0, seedsLen := 0,
      callerProgramId := env.callerProgramId, txDataAllocated := env.txDataAllocated,
      callerSlotPrivileges := env.callerSlotPrivileges,
      callerSlots := env.callerSlots, slot := env.slot,
      epochStartTimestamp := env.epochStartTimestamp, epoch := env.epoch,
      leaderScheduleEpoch := env.leaderScheduleEpoch, unixTimestamp := env.unixTimestamp, rent := env.rent }
  have hInv0 : invocation irMem env (ixPtr, 0, 0, 0, 0) = inv0 := by
    simp only [invocation, decodeCpiInvocation,
      show memReadU64 irMem ixPtr = 0 from by
        simpa only [UInt64.add_zero] using zeroIx_readU64 hZeroIx 0 (by decide),
      zeroIx_readU64 hZeroIx 8 (by decide), zeroIx_readU64 hZeroIx 16 (by decide),
      zeroIx_readU64 hZeroIx 24 (by decide), zeroIx_readU64 hZeroIx 32 (by decide),
      UInt64.toNat_zero, decodeCpiInfos]
    rfl
  have hInvM : invocation machMem env (ixPtr, 0, 0, 0, 0) = inv0 := by
    simp only [invocation, decodeCpiInvocation,
      show memReadU64 machMem ixPtr = 0 from by simpa only [UInt64.add_zero] using hM 0 (by decide),
      hM 8 (by decide), hM 16 (by decide), hM 24 (by decide), hM 32 (by decide),
      UInt64.toNat_zero, decodeCpiInfos]
    rfl
  exact
    { handler := hResp, baselineNone := hBase, invEq := hInv0.trans hInvM.symm,
      inputsVisible := (by
        refine ⟨hInv0 ▸ hLowVis, ?_, ?_, ?_, ?_, ?_⟩
        · intro _ ho
          rw [hInv0] at ho
          simp only [inv0, UInt64.toNat_zero] at ho
          omega
        · intro _ ho
          rw [hInv0] at ho
          simp only [inv0, UInt64.toNat_zero] at ho
          omega
        · intro _ hm
          rw [hInv0] at hm
          simp only [inv0, UInt64.toNat_zero, decodeCpiMetas] at hm
          cases hm
        · intro _ _ hi
          rw [hInv0] at hi
          cases hi
        · intro cs hcs
          rw [hInv0] at hcs
          obtain ⟨hK, hEx⟩ := hSlotsVis cs hcs
          refine ⟨hK, fun hex idx => ⟨fun _ _ => ⟨?_, ?_⟩, hEx hex⟩⟩
          · simp [cpiCalleeIsSigner, hInv0, inv0]
          · simp [cpiCalleeIsWritable, hInv0, inv0]),
      privValidEq := by
        rw [hInv0]
        simp [inv0, cpiPrivilegesValid, cpiSignerSeedsValid],
      infosValidEq := by
        rw [hInv0]
        simp [inv0, cpiAccountInfosValid, cpiActiveInfos],
      balancedEq := by
        rw [hInv0]
        simp [inv0, cpiLamportsBalanced, cpiLamportsSumDedup, cpiActiveInfos],
      dataLensEq := by
        rw [hInv0]
        simp [inv0, cpiDataLensValid, cpiActiveInfos],
      dataIncEq := by
        rw [hInv0]
        simp [inv0, cpiTotalDataIncrease, cpiActiveInfos],
      returnedEq := fun _ => by
        rw [hInv0]
        simp [inv0, cpiActiveInfos],
      windowsEq := by
        rw [hInv0]
        simp [inv0, cpiWindows, cpiActiveInfos],
      windowsDisjoint := fun _ w hw => by
        rw [hInv0] at hw
        dsimp only [inv0] at hw
        simp [cpiWindows, cpiActiveInfos] at hw }
private theorem emptyAccZeroIxCpiContract {env : Host} {irMem machMem : Memory}
    (hAgree : MemAgreeOutside backendPrivate irMem machMem) (hBase : env.cpiBaselineMem = none)
    (hResp : HostRespectsPrivate backendPrivate env.cpiHandler env.cpiReturnDataHandler)
    (hZeroIx : ∀ off < 40, irMem (ACC_MEM_LO + UInt64.ofNat off) = 0)
    (noSlots : env.callerSlots = []) :
    HostMemoryContract backendPrivate env (ACC_MEM_LO, 0, 0, 0, 0) irMem machMem := by
  have hAccVis : SpanVis backendPrivate ACC_MEM_LO 40 := by
    simpa only [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] using acc_spanVis 0 40 (by decide) (by decide)
  have hLowVis : SpanVis backendPrivate 0 32 := fun off _ ⟨hLo, _⟩ => by
    rw [UInt64.toNat_add, show (0 : UInt64).toNat = 0 from rfl, UInt64.toNat_ofNat'] at hLo
    have hStk : STACK_MEM_LO.toNat = 0x200000000 := rfl
    omega
  have hZ0 : memReadU64 irMem ACC_MEM_LO = 0 := by
    simpa only [UInt64.add_zero] using zeroIx_readU64 hZeroIx 0 (by decide)
  have hM0 : memReadU64 machMem ACC_MEM_LO = 0 := (eqU64 hAgree (vsh0 8 hAccVis)).symm.trans hZ0
  exact zeroIxCpiContract hAgree hBase hResp hLowVis hAccVis hZeroIx
    (fun _ hcs => by rw [noSlots] at hcs; cases hcs)
theorem hostWitness_hostSafe : HostSafe hostWitnessProg hostWitnessCert [] hostWitnessInput := by
  refine reach_host_spillFrame (cert := hostWitnessLayout) (by decide) (by decide) rfl
    (defaultCpiHandler_respects_private _)
    (fun f fc d saved dst sym args ss D ir env hr _ hDPriv machMem hAg hEnv => ?_)
  obtain ⟨rfl, ⟨h0, _⟩ | ⟨h1, hV0, hMem0⟩ | h2, hHost⟩ := hostWitness_reach hr.toReach
  all_goals try cases h0
  all_goals try cases h2
  cases h1
  have hAgPriv : MemAgreeOutside backendPrivate ir.mem machMem := fun a hNP => hAg a fun hD => hNP (hDPriv a hD)
  rw [show evalCallArgs ir #[0] = (ACC_MEM_LO, 0, 0, 0, 0) by simp [evalCallArgs, hV0]]
  rw [hMem0] at hAgPriv ⊢
  exact .inr <| .inr <| emptyAccZeroIxCpiContract hAgPriv ((reach_host_handlers hr.toReach).2.2 rfl) hEnv (fun _ _ => rfl)
    (by rw [hHost.resolve_right (fun c => by cases c)]; rfl)
private def sampleHost : Host :=
  { SvmState.empty.toMeta with returnData := [1, 2, 3, 4], returnDataProgramId := List.replicate 32 1 }
private def sampleIrMem : Memory :=
  ((SvmState.empty.writeU64 (ACC_MEM_LO + 64) (ACC_MEM_LO + 80)).writeU64 (ACC_MEM_LO + 72) 8).mem
private def sampleSyscallArgs (sym : String) : Args :=
  match sym with
  | "sol_log_" | "sol_set_return_data" => (ACC_MEM_LO, 8, 0, 0, 0)
  | "sol_log_64_" => (1, 2, 3, 4, 5)
  | "sol_memcpy_" => (ACC_MEM_LO, ACC_MEM_LO + 32, 16, 0, 0)
  | "sol_memset_" => (ACC_MEM_LO, 0, 16, 0, 0)
  | "sol_memcmp_" => (ACC_MEM_LO, ACC_MEM_LO + 32, 16, ACC_MEM_LO + 64, 0)
  | "sol_sha256" | "sol_keccak256" | "sol_blake3" => (ACC_MEM_LO + 64, 1, ACC_MEM_LO + 96, 0, 0)
  | "sol_secp256k1_recover" => (ACC_MEM_LO, 0, ACC_MEM_LO + 32, ACC_MEM_LO + 96, 0)
  | "sol_get_clock_sysvar" | "sol_get_rent_sysvar" => (0x100000000, 0, 0, 0, 0)
  | "sol_get_return_data" => (ACC_MEM_LO, 8, ACC_MEM_LO + 16, 0, 0)
  | "sol_create_program_address" => (0, 0, ACC_MEM_LO, ACC_MEM_LO + 32, 0)
  | "sol_try_find_program_address" => (0, 0, ACC_MEM_LO, ACC_MEM_LO + 32, ACC_MEM_LO + 64)
  | "sol_invoke_signed_c" => (ACC_MEM_LO, 0, 0, 0, 0)
  | _ => (0, 0, 0, 0, 0)
private theorem span_outside_backendPrivate {p : Ptr} {n : Nat}
    (hBound : p.toNat + n ≤ STACK_MEM_LO.toNat ∨ ACC_MEM_LO.toNat ≤ p.toNat ∧ p.toNat + n < 2 ^ 64) :
    BytesVisible backendPrivate p n ∧ BufferSeparated p n backendPrivate := by
  have hSL : STACK_MEM_LO.toNat = 0x200000000 := rfl
  have hSH : STACK_MEM_HI.toNat = 0x20003FFF8 := rfl
  have hAL : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hBytes : ∀ k (q : UInt64), q.toNat + k ≤ STACK_MEM_LO.toNat ∨
      ACC_MEM_LO.toNat ≤ q.toNat ∧ q.toNat + k < 2 ^ 64 → BytesVisible backendPrivate q k := by
    intro k
    induction k with
    | zero => intro _ _
              trivial
    | succ k ih =>
      intro q hq
      have hV0 : ¬ backendPrivate q := fun ⟨hLo, hHi⟩ => by omega
      cases k with
      | zero => exact ⟨hV0, trivial⟩
      | succ _ =>
        have hQ1 : (q + 1).toNat = q.toNat + 1 := by
          rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
        refine ⟨hV0, ih (q + 1) ?_⟩
        rcases hq with hL | ⟨hL, hU⟩
        · exact Or.inl (by omega)
        · exact Or.inr ⟨by omega, by omega⟩
  refine ⟨hBytes n p hBound, fun addr ⟨hLoB, hHiB⟩ ⟨hLoP, _⟩ => by omega⟩
private theorem wordVisible_of_bytesVisible {R : Ptr → Prop} {p : Ptr}
    (hb : BytesVisible R p 8) : WordVisible R p := fun q hq => by
  rcases hb with ⟨h0, h1, h2, h3, h4, h5, h6, h7, _⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [UInt64.add_assoc] at *
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
/-- Every one of the 17 syscalls in `ExecutionContract.supportedHostSyscalls` is accepted by
    `SyscallArgsSafe` (never falling into `_ => False`) on concrete non-trapping buffers. -/
theorem syscallArgsSafe_all_17_supported (sym : String)
    (hMem : sym ∈ ExecutionContract.supportedHostSyscalls) (machMem : Memory)
    (hAgree : MemAgreeOutside backendPrivate sampleIrMem machMem) :
    SyscallArgsSafe backendPrivate backendPrivate backendPrivate sym (sampleSyscallArgs sym) sampleHost
      sampleIrMem machMem := by
  have hAcc : ∀ k n : Nat, k + n ≤ 1024 →
      BytesVisible backendPrivate (ACC_MEM_LO + UInt64.ofNat k) n ∧
      BufferSeparated (ACC_MEM_LO + UInt64.ofNat k) n backendPrivate := fun k n hK => by
    have hAL : ACC_MEM_LO.toNat = 0x400000000 := rfl
    have hAdd : (ACC_MEM_LO + UInt64.ofNat k).toNat = ACC_MEM_LO.toNat + k := by
      rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega)]
      exact Nat.mod_eq_of_lt (show ACC_MEM_LO.toNat + k < 2 ^ 64 by omega)
    exact span_outside_backendPrivate (Or.inr ⟨by omega, by omega⟩)
  have h0Acc := hAcc 0
  rw [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] at h0Acc
  have hHashSlices : HashArgsSafe backendPrivate backendPrivate (ACC_MEM_LO + 64, 1, ACC_MEM_LO + 96, 0, 0)
      sampleHost sampleIrMem := fun _ => by
    have hR0 : (SvmState.ofMemMeta sampleIrMem sampleHost).readU64 (ACC_MEM_LO + 64) =
        ACC_MEM_LO + 80 := by decide
    have hR1 : (SvmState.ofMemMeta sampleIrMem sampleHost).readU64 (ACC_MEM_LO + 64 + 8) = 8 := by decide
    refine ⟨?_, by decide, (hAcc 96 32 (by decide)).2⟩
    refine ⟨wordVisible_of_bytesVisible (hAcc 64 8 (by decide)).1,
      wordVisible_of_bytesVisible (hAcc 72 8 (by decide)).1, ?_, trivial⟩
    rw [hR0, hR1]
    exact (hAcc 80 8 (by decide)).1
  have hZeroIx : ∀ off < 40, sampleIrMem (ACC_MEM_LO + UInt64.ofNat off) = 0 := fun off ho => by
    have hOut : ∀ (s : SvmState) (p v : UInt64),
        p ≤ (0xFFFFFFFFFFFFFFF7 : UInt64) → (ACC_MEM_LO + UInt64.ofNat off).toNat < p.toNat →
        (s.writeU64 p v).mem (ACC_MEM_LO + UInt64.ofNat off) = s.mem (ACC_MEM_LO + UInt64.ofNat off) :=
      fun s p v hWrap hLt => SvmState.mem_writeU64_outside s p _ v hWrap
        (Or.inl (UInt64.lt_iff_toNat_lt.mpr hLt))
    have hAL : ACC_MEM_LO.toNat = 0x400000000 := rfl
    have hOff : (ACC_MEM_LO + UInt64.ofNat off).toNat = ACC_MEM_LO.toNat + off := by
      rw [UInt64.toNat_add, UInt64.toNat_ofNat']
      omega
    have h64 : (ACC_MEM_LO + 64 : UInt64).toNat = ACC_MEM_LO.toNat + 64 := by decide
    have h72 : (ACC_MEM_LO + 72 : UInt64).toNat = ACC_MEM_LO.toNat + 72 := by decide
    dsimp only [sampleIrMem]
    rw [hOut _ _ _ (by decide) (by omega), hOut _ _ _ (by decide) (by omega)]
    rfl
  simp only [ExecutionContract.supportedHostSyscalls, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [SyscallArgsSafe, sampleSyscallArgs]
  · exact (h0Acc 8 (by decide)).1
  · exact fun _ _ => ⟨(hAcc 32 16 (by decide)).1, by decide, (h0Acc 16 (by decide)).2⟩
  · exact fun addr ⟨_, hHiP⟩ ⟨j, hj, hEq⟩ => by
      have h16 : (16 : UInt64).toNat = 16 := rfl
      have hAL : ACC_MEM_LO.toNat = 0x400000000 := rfl
      have hSH : STACK_MEM_HI.toNat = 0x20003FFF8 := rfl
      have hJN : j.toUInt64.toNat = j := by
        rw [UInt64.toNat_ofNat']
        exact Nat.mod_eq_of_lt (by omega)
      have hAdd : (ACC_MEM_LO + j.toUInt64).toNat = 0x400000000 + j := by
        rw [UInt64.toNat_add, hJN, hAL]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hEq, hAdd] at hHiP
      omega
  · exact fun _ => ⟨(h0Acc 16 (by decide)).1, (hAcc 32 16 (by decide)).1, (hAcc 64 4 (by decide)).2⟩
  · exact hHashSlices
  · exact hHashSlices
  · exact hHashSlices
  · exact fun _ _ _ _ => ⟨(h0Acc 32 (by decide)).1, (hAcc 32 64 (by decide)).1,
      by decide, (hAcc 96 64 (by decide)).2⟩
  · exact fun _ _ _ => ⟨by decide, (span_outside_backendPrivate (Or.inl (by decide))).2⟩
  · exact fun _ _ _ => ⟨by decide, (span_outside_backendPrivate (Or.inl (by decide))).2⟩
  · exact fun _ _ => (h0Acc 8 (by decide)).1
  · exact fun _ => by
      have hMin : min (8 : UInt64).toNat sampleHost.returnData.length = 4 := by decide
      rw [hMin]
      exact ⟨by decide, (h0Acc 4 (by decide)).2, by decide, (hAcc 16 32 (by decide)).2⟩
  · exact fun _ => ⟨rfl, (h0Acc 32 (by decide)).1, fun _ => ⟨by decide, (hAcc 32 32 (by decide)).2⟩⟩
  · refine fun _ => ⟨rfl, (h0Acc 32 (by decide)).1, by decide, (hAcc 32 32 (by decide)).2,
      fun ⟨_, hHi⟩ => ?_⟩
    have h64 : (ACC_MEM_LO + 64 : UInt64).toNat = 0x400000000 + 64 := by decide
    have hSH : STACK_MEM_HI.toNat = 0x20003FFF8 := rfl
    omega
  · exact .inr <| .inr <| emptyAccZeroIxCpiContract hAgree rfl (defaultCpiHandler_respects_private _) hZeroIx rfl

/-- Non-vacuity check on `sampleSyscallArgs`: CPI uses non-null account-memory `ixPtr`,
    `sol_get_return_data` has positive `min len returnData.length`, and hash syscalls have
    `numSlices = 1` with valid `ShaValid`. -/
theorem sampleSyscalls_nonvacuous :
    (sampleSyscallArgs "sol_invoke_signed_c").1 ≠ 0 ∧
    ACC_MEM_LO.toNat ≤ (sampleSyscallArgs "sol_invoke_signed_c").1.toNat ∧
    0 < min (sampleSyscallArgs "sol_get_return_data").2.1.toNat sampleHost.returnData.length ∧
    1 ≤ (sampleSyscallArgs "sol_sha256").2.1.toNat ∧
    ShaValid (sampleSyscallArgs "sol_sha256").1 (sampleSyscallArgs "sol_sha256").2.1
      (sampleSyscallArgs "sol_sha256").2.2.1 ∧
    ShaValid (sampleSyscallArgs "sol_keccak256").1 (sampleSyscallArgs "sol_keccak256").2.1
      (sampleSyscallArgs "sol_keccak256").2.2.1 ∧
    ShaValid (sampleSyscallArgs "sol_blake3").1 (sampleSyscallArgs "sol_blake3").2.1
      (sampleSyscallArgs "sol_blake3").2.2.1 :=
  ⟨by decide, by decide, by decide, by decide, rfl, rfl, rfl⟩

end LeanSVM.Compiler.RuntimeHostSafety
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.RuntimeHostSafety."
