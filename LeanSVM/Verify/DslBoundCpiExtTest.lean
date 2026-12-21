import LeanSVM.Verify.DslBoundCpiExt
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Compiler.CertifyDriver

/-!
# LeanSVM.Verify.DslBoundCpiExtTest

Concrete non-vacuous execution witnesses and strict 0-heap sBPF v3 certification gate for
`lean-svm#138` (`DslBoundCpiExt`):
1. Runtime stored-key target (`.field vault 0`) + unsigned CPI (`signer := none`) + straight-line
   `IxBytes` (`[.u8 7, .u64 42000]`) -> proves BOTH forward execution (`invokeSigned_forward`) AND
   backward `BoundCpiTrace` (`invokeBoundExt_spec`) with exact target key, exact 9-byte payload,
   `groups = 0 ∧ count = 0`, and singleton `cpiTrace`!
2. Wrong-target rejection witness on runtime stored-key target (`invokeBoundExt_rejects_wrong_target`).
3. `compileEntrypointCertifiedStrict` (`heapBytes = 0`, `lowerValid = true`) for BOTH unsigned
   and 3-seed PDA-signed `VerifiedCpiHandler2` entrypoints with runtime stored-key targets via
   `dsl_entry`!
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslBoundCpiExtTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.DslCpiBind LeanSVM.Verify.DslBoundCpiExt
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslGenericEntry LeanSVM.Verify.MathSpecs

/-! ### 1. Concrete Non-Vacuous Execution Witnesses (Runtime `.field` Target + `IxBytes`) -/

private def pkProg : Pubkey :=
  ⟨0x1111111111111111, 0x2222222222222222, 0x3333333333333333, 0x4444444444444444⟩
private def pkWrong : Pubkey :=
  ⟨0x9999999999999999, 0x8888888888888888, 0x7777777777777777, 0x6666666666666666⟩
private def pkVault : Pubkey :=
  ⟨0xAAAAAAAAAAAAAAAA, 0xBBBBBBBBBBBBBBBB, 0xCCCCCCCCCCCCCCCC, 0xDDDDDDDDDDDDDDDD⟩

private abbrev WSlot := Fin 3
-- 0 = state/vault (writable, stores target key at data+0), 1 = receipt (writable), 2 = coreProg

private def vaultAcc : AccountView := ACC_MEM_LO + 128
private def rcptAcc : AccountView := ACC_MEM_LO + 384
private def progAcc : AccountView := ACC_MEM_LO + 640

private def wCur : Query.Cursor WSlot where
  slot
    | ⟨0, _⟩ => vaultAcc
    | ⟨1, _⟩ => rcptAcc
    | ⟨2, _⟩ => progAcc
  ix  := ⟨ACC_MEM_LO + 896, 16⟩
  pid := ACC_MEM_LO + 992

private def mkWitnessState (storedPk progPk : Pubkey) : SvmState :=
  let s0 : SvmState := {
    SvmState.empty with
    stackSp := STACK_MEM_HI
    cpiHandler := fun m _ => (0, m)
    callerSlotPrivileges := fun _ => none
  }
  let s1 := (s0.writeU8 vaultAcc ABI.nonDupMarker).writeU64 (vaultAcc + ABI.accDataLenOffset) 64
  let s2 := (s1.writeU8 progAcc ABI.nonDupMarker).writeU64 (progAcc + ABI.accDataLenOffset) 0
  let s3 := writePubkey s2 (AccountView.keyPtr vaultAcc) pkVault
  let s4 := writePubkey s3 (AccountView.dataPtr vaultAcc) storedPk
  writePubkey s4 (AccountView.keyPtr progAcc) progPk

@[inline] private def coreWithdrawIx (amt : UInt64) : IxBytes :=
  IxBytes.u8 7 (IxBytes.u64 amt IxBytes.nil)

private abbrev runtimeTarget : TargetKey WSlot :=
  TargetKey.field ⟨0, by decide⟩ 0

@[inline] private def wEntriesRO : BoundEntries WSlot :=
  BoundEntries.cons ⟨0, by decide⟩ false false BoundEntries.nil

@[inline] private def wEntriesWR : BoundEntries WSlot :=
  BoundEntries.cons ⟨0, by decide⟩ true false BoundEntries.nil

private theorem readPk_writePk_disj_w (s : SvmState) (p q : Ptr) (pk : Pubkey)
    (hp : p.toNat + 32 ≤ 2 ^ 64) (hq : q.toNat + 32 ≤ 2 ^ 64)
    (hDisj : q.toNat + 32 ≤ p.toNat ∨ p.toNat + 32 ≤ q.toNat) :
    readPubkey (writePubkey s p pk) q = readPubkey s q := by
  have hCell : ∀ (k : Nat), k ≤ 24 →
      (writePubkey s p pk).readU64 (q + UInt64.ofNat k) = s.readU64 (q + UInt64.ofNat k) := by
    intro k hk
    have hqk : (q + UInt64.ofNat k).toNat = q.toNat + k := add_ofNat_toNat_ext (by omega)
    have hp8 : (p + 8).toNat = p.toNat + 8 := add_ofNat_toNat_ext (k := 8) (by omega)
    have hp16 : (p + 16).toNat = p.toNat + 16 := add_ofNat_toNat_ext (k := 16) (by omega)
    have hp24 : (p + 24).toNat = p.toNat + 24 := add_ofNat_toNat_ext (k := 24) (by omega)
    have h8 : (8 : UInt64).toNat = 8 := rfl
    unfold writePubkey
    rw [readU64_writeU64_disjoint_span _ (p + 24) _ _ (by omega) (by omega) (by
        unfold spansDisjoint
        omega),
      readU64_writeU64_disjoint_span _ (p + 16) _ _ (by omega) (by omega) (by
        unfold spansDisjoint
        omega),
      readU64_writeU64_disjoint_span _ (p + 8) _ _ (by omega) (by omega) (by
        unfold spansDisjoint
        omega),
      readU64_writeU64_disjoint_span _ p _ _ (by omega) (by omega) (by
        unfold spansDisjoint
        omega)]
  unfold readPubkey
  have h0 := hCell 0 (by decide)
  have h8 := hCell 8 (by decide)
  have h16 := hCell 16 (by decide)
  have h24 := hCell 24 (by decide)
  simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at h0
  change Pubkey.mk ((writePubkey s p pk).readU64 q)
      ((writePubkey s p pk).readU64 (q + UInt64.ofNat 8))
      ((writePubkey s p pk).readU64 (q + UInt64.ofNat 16))
      ((writePubkey s p pk).readU64 (q + UInt64.ofNat 24)) =
    Pubkey.mk (s.readU64 q) (s.readU64 (q + UInt64.ofNat 8))
      (s.readU64 (q + UInt64.ofNat 16)) (s.readU64 (q + UInt64.ofNat 24))
  rw [h0, h8, h16, h24]

private theorem witness_progKey_eq (storedPk progPk : Pubkey) :
    accKey (mkWitnessState storedPk progPk) progAcc = progPk := by
  unfold accKey mkWitnessState
  exact readPubkey_writePubkey_same _ _ _ (by decide)

private theorem witness_storedKey_eq (storedPk progPk : Pubkey) :
    runtimeTarget.read (mkWitnessState storedPk progPk) wCur = storedPk := by
  unfold runtimeTarget TargetKey.field TargetKey.read Query.Key.ptr wCur mkWitnessState
  dsimp only
  rw [show AccountView.dataPtr vaultAcc + 0 = AccountView.dataPtr vaultAcc from u64_add_0 _]
  rw [readPk_writePk_disj_w _ (AccountView.keyPtr progAcc) (AccountView.dataPtr vaultAcc) progPk
    (by decide) (by decide) (Or.inl (by decide))]
  exact readPubkey_writePubkey_same _ _ _ (by decide)

private theorem mkWitness_priv (storedPk progPk : Pubkey) :
    (mkWitnessState storedPk progPk).callerSlotPrivileges = fun _ => none := rfl

private theorem mkWitness_handler (storedPk progPk : Pubkey) :
    (mkWitnessState storedPk progPk).cpiHandler = fun m _ => (0, m) := rfl

private theorem readU64_writePk_disj_lo (s : SvmState) (p : Ptr) (pk : Pubkey)
    (hLo : ACC_MEM_LO.toNat + 8 ≤ p.toNat) (hNW : p.toNat + 32 ≤ 2 ^ 64) :
    (writePubkey s p pk).readU64 ACC_MEM_LO = s.readU64 ACC_MEM_LO := by
  have hp8 : (p + 8).toNat = p.toNat + 8 := add_ofNat_toNat_ext (k := 8) (by omega)
  have hp16 : (p + 16).toNat = p.toNat + 16 := add_ofNat_toNat_ext (k := 16) (by omega)
  have hp24 : (p + 24).toNat = p.toNat + 24 := add_ofNat_toNat_ext (k := 24) (by omega)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  unfold writePubkey
  rw [readU64_writeU64_disjoint_span _ (p + 24) ACC_MEM_LO _ (by omega) (by decide) (by
      unfold spansDisjoint
      omega),
    readU64_writeU64_disjoint_span _ (p + 16) ACC_MEM_LO _ (by omega) (by decide) (by
      unfold spansDisjoint
      omega),
    readU64_writeU64_disjoint_span _ (p + 8) ACC_MEM_LO _ (by omega) (by decide) (by
      unfold spansDisjoint
      omega),
    readU64_writeU64_disjoint_span _ p ACC_MEM_LO _ (by omega) (by decide) (by
      unfold spansDisjoint
      omega)]

private theorem mkWitness_accMemLo_zero (storedPk progPk : Pubkey) :
    (mkWitnessState storedPk progPk).readU64 ACC_MEM_LO = 0 := by
  have hU8 : ∀ (st : SvmState) (a : Ptr) (v : UInt8),
      ACC_MEM_LO.toNat + 8 ≤ a.toNat → (st.writeU8 a v).readU64 ACC_MEM_LO = st.readU64 ACC_MEM_LO := by
    intro st a v hDisj
    apply readU64_eq_of_memEqRange (by decide)
    intro x hx
    obtain ⟨_, hx2⟩ := hx
    have h8 : (8 : UInt64).toNat = 8 := rfl
    simp only [SvmState.writeU8]
    have hNe : x ≠ a := ne_of_toNat_ne_ext (by omega)
    simp [hNe]
  unfold mkWitnessState
  rw [readU64_writePk_disj_lo _ _ _ (by decide) (by decide),
    readU64_writePk_disj_lo _ _ _ (by decide) (by decide),
    readU64_writePk_disj_lo _ _ _ (by decide) (by decide),
    readU64_writeU64_disjoint_span _ _ _ _ (by decide) (by decide) (Or.inr (by decide)),
    hU8 _ _ _ (by decide),
    readU64_writeU64_disjoint_span _ _ _ _ (by decide) (by decide) (Or.inr (by decide)),
    hU8 _ _ _ (by decide)]
  rfl

private theorem cpiDataLensValid_of_no_write (m : Ptr → UInt8) (inv : CpiInvocation)
    (infos : List CpiAccountInfo)
    (hRO : ∀ info ∈ infos, cpiMetaAllowsWrite m inv info = false) :
    cpiDataLensValid m m inv infos = true := by
  induction infos with
  | nil => rfl
  | cons info rest ih =>
    have h0 := hRO info List.mem_cons_self
    have hRest := ih (fun x hx => hRO x (List.mem_cons_of_mem info hx))
    unfold cpiDataLensValid
    simp only [List.all_cons, Bool.and_eq_true, h0, Bool.not_false, Bool.true_or, ↓reduceIte,
      true_and]
    exact hRest

private theorem cpiTotalDataIncrease_same_of_no_write (m : Ptr → UInt8) (inv : CpiInvocation)
    (infos : List CpiAccountInfo)
    (hRO : ∀ info ∈ infos, cpiMetaAllowsWrite m inv info = false) :
    cpiTotalDataIncrease m m inv infos = 0 := by
  induction infos with
  | nil => rfl
  | cons info rest ih =>
    have h0 := hRO info List.mem_cons_self
    have hRest := ih (fun x hx => hRO x (List.mem_cons_of_mem info hx))
    simp [cpiTotalDataIncrease, h0, hRest]

private theorem mkWitness_sp (storedPk progPk : Pubkey) :
    (mkWitnessState storedPk progPk).stackSp = STACK_MEM_HI := rfl
private theorem mkWitness_base (storedPk progPk : Pubkey) :
    (mkWitnessState storedPk progPk).cpiBaselineMem = none := rfl
private theorem mkWitness_link (storedPk progPk : Pubkey) :
    (mkWitnessState storedPk progPk).linkedCalleeProgs = [] := rfl
private theorem mkWitness_tx (storedPk progPk : Pubkey) :
    (mkWitnessState storedPk progPk).txDataAllocated = 0 := rfl

private theorem invokeBoundExt_unsigned_fwd (s : SvmState)
    (hSp0 : s.stackSp = STACK_MEM_HI)
    (hKey : accKey s progAcc = runtimeTarget.read s wCur)
    (hZero0 : s.readU64 ACC_MEM_LO = 0)
    (hPriv0 : s.callerSlotPrivileges = fun _ => none)
    (hH0 : s.cpiHandler = fun m _ => (0, m))
    (hBase0 : s.cpiBaselineMem = none)
    (hLink0 : s.linkedCalleeProgs = [])
    (hTx0 : s.txDataAllocated = 0) :
    ∃ t, invokeBoundExt runtimeTarget 128 16 progAcc (coreWithdrawIx 42000) wEntriesRO none wCur
      Err.incorrectProgramId s = .ok () t := by
  have hPin : requireProgTarget progAcc runtimeTarget wCur Err.incorrectProgramId s = .ok () s :=
    (requireProgTarget_ok_iff ..).mpr ⟨rfl, hKey⟩
  have hAllocIx := stackAlloc_ok_ext s 16 rfl
  let tail : SolanaM Unit :=
    PdaSpecN.withOpt none wCur fun groups count =>
      stackAlloc 128 >>= fun buf =>
      let infos := buf + wEntriesRO.infosOff
      wEntriesRO.emitInfos wCur infos (
        wEntriesRO.emitMetas wCur (buf + 40) (
          CPI.writeInstruction buf (AccountView.keyPtr progAcc) (buf + 40) wEntriesRO.num
            (s.stackSp - 16) (coreWithdrawIx 42000).len >>= fun _ =>
          sysInvokeSignedC buf infos wEntriesRO.num groups count >>= fun rc =>
          SolanaM.require (rc == 0) rc))
  obtain ⟨s1, hIxW, _, hIxFrame, hSp1, hH1, _, _, hPr1, hBase1, hLink1, hTx1, _⟩ :=
    IxBytes.write_spec (s.stackSp - 16) 0 (coreWithdrawIx 42000) tail
      { s with stackSp := s.stackSp - 16 }
      (by
        rw [hSp0]
        decide)
      (by decide)
  have hSp1' : s1.stackSp = STACK_MEM_HI - 16 := by
    rw [hSp1]
    exact congrArg (· - 16) hSp0
  have hInvFwd := CpiMarshalForward.invokeSigned_forward (reserve := 128) (s := s1)
    (program := progAcc)
    (ix := ⟨s.stackSp - 16, (coreWithdrawIx 42000).len⟩)
    (entries := toMetaEntries wCur wEntriesRO.list)
    (views := toAccountViews wCur wEntriesRO.list)
    (groups := 0) (count := 0)
    (aligned := by decide) (fit := by decide)
    (room := by
      unfold StackRoom
      rw [hSp1']
      exact ⟨by decide, by decide⟩)
    (bufNz := by
      rw [hSp1']
      decide)
    (mc := by decide) (vc := by decide)
    (entryFlags := fun e he => by
      simp only [toMetaEntries, wEntriesRO, BoundEntries.cons, BoundEntries.nil, List.map_cons,
        List.map_nil, List.mem_singleton] at he
      subst he
      exact ⟨by decide, by decide⟩)
    (seedsValid := fun u _ => by
      simp [CpiCallArgs.inv, decodeCpiInvocation, cpiSignerSeedsValid, callArgs])
    (entryWindows := fun e he => by
      simp only [toMetaEntries, wEntriesRO, BoundEntries.cons, BoundEntries.nil, List.map_cons,
        List.map_nil, List.mem_singleton] at he
      subst he
      exact ⟨by decide, by decide⟩)
    (viewWindows := fun a ha => by
      simp only [toAccountViews, wEntriesRO, BoundEntries.cons, BoundEntries.nil, List.map_cons,
        List.map_nil, List.mem_singleton] at ha
      subst ha
      exact ⟨by decide, by decide⟩)
    (nodup := by simp [toAccountViews, wEntriesRO, BoundEntries.cons, BoundEntries.nil])
    (priv := fun u _ e he => by
      simp only [toMetaEntries, wEntriesRO, BoundEntries.cons, BoundEntries.nil, List.map_cons,
        List.map_nil, List.mem_singleton] at he
      subst he
      refine ⟨vaultAcc, by simp [toAccountViews, wEntriesRO, BoundEntries.cons, BoundEntries.nil, wCur],
        rfl, ?_, fun h => absurd rfl h, fun h => absurd rfl h⟩
      unfold AgaveAuto.CallerSlotConsistent
      have hZero1 : memReadU64 s1.mem ACC_MEM_LO = 0 := by
        rw [memReadU64_eq_readU64 s1 ACC_MEM_LO]
        have hEq1 : s1.readU64 ACC_MEM_LO = s.readU64 ACC_MEM_LO := by
          apply readU64_eq_of_memEqRange (by decide)
          intro x hx
          obtain ⟨hx1, _⟩ := hx
          exact hIxFrame x (Or.inr (by
            rw [u64_add_0, hSp0]
            have h16 : (STACK_MEM_HI - 16).toNat = STACK_MEM_HI.toNat - 16 := by decide
            have hSt : 16 ≤ STACK_MEM_HI.toNat := by decide
            have hLo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
            have hLen : (coreWithdrawIx 42000).byteLen = 9 := rfl
            omega))
        rw [hEq1, hZero0]
      refine Or.inl ⟨?_, fun mem hMem => ?_⟩
      · simp [decodeCpiCallerSlots, hZero1]
      · have hEqM : memReadU64 mem ACC_MEM_LO = 0 := by
          have hSt : { s1 with mem := mem }.readU64 ACC_MEM_LO = s1.readU64 ACC_MEM_LO := by
            apply readU64_eq_of_memEqRange (by decide)
            intro x hx
            obtain ⟨hx1, _⟩ := hx
            have hLo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
            exact hMem x (by omega)
          rw [memReadU64_eq_readU64 { s1 with mem := mem } ACC_MEM_LO, hSt,
            ← memReadU64_eq_readU64 s1 ACC_MEM_LO, hZero1]
        simp [decodeCpiCallerSlots, hEqM])
    (baseOk := fun u _ hBaseEq _ hSome => by
      have hNone : s1.cpiBaselineMem = none := hBase1.trans hBase0
      rw [hBaseEq, hNone] at hSome
      simp at hSome)
    (callee := fun u hWire _ => by
      have hRO : ∀ info ∈ cpiActiveInfos u.mem
          ((callArgs (s1.stackSp - 128) (toMetaEntries wCur wEntriesRO.list)
            (toAccountViews wCur wEntriesRO.list) 0 0).inv u),
          cpiMetaAllowsWrite u.mem
            ((callArgs (s1.stackSp - 128) (toMetaEntries wCur wEntriesRO.list)
              (toAccountViews wCur wEntriesRO.list) 0 0).inv u) info = false := by
        intro info _
        unfold cpiMetaAllowsWrite
        rw [hWire.metas]
        simp [toMetaEntries, wEntriesRO, BoundEntries.cons, BoundEntries.nil,
          expectedCpiMetasList, expectedCpiMeta]
      refine ⟨u.mem, cpiDataLensValid_of_no_write _ _ _ hRO, ?_, ?_, ?_⟩
      · rw [hH1, hH0]
      · dsimp only
        intro hLink hMode
        have hEmpty : s1.linkedCalleeProgs = [] := hLink1.trans hLink0
        rw [hEmpty] at hLink
        simp [cpiModeOf, hLink] at hMode
        cases hMode
      · have hTxS1 : s1.txDataAllocated = 0 := hTx1.trans hTx0
        rw [hTxS1, cpiTotalDataIncrease_same_of_no_write _ _ _ hRO]
        exact ⟨Nat.le_refl _, by decide⟩)
    (callerSlots := fun a ha => by
      simp only [toAccountViews, wEntriesRO, BoundEntries.cons, BoundEntries.nil, List.map_cons,
        List.map_nil, List.mem_singleton] at ha
      subst ha
      refine ⟨by decide, by decide, ?_⟩
      rw [hPr1, hPriv0]
      rfl)
  obtain ⟨_, t, hInv, _⟩ := hInvFwd
  refine ⟨t, ?_⟩
  have hStep : invokeBoundExt runtimeTarget 128 16 progAcc (coreWithdrawIx 42000) wEntriesRO none
      wCur Err.incorrectProgramId s = tail s1 := by
    unfold invokeBoundExt
    simp only [Bind.bind, SolanaM.bind, hPin, hAllocIx]
    exact hIxW
  rw [hStep]
  have hBodyEq := congrFun (invokeBody_eq_invokeSigned 128 progAcc (s.stackSp - 16)
    (coreWithdrawIx 42000).len wEntriesRO 0 0 wCur) s1
  exact hBodyEq.trans hInv

/-- Concrete forward execution of `invokeBoundExt` on a runtime stored-key target (`.field 0 0`),
    unsigned (`signer := none`), with straight-line `IxBytes` `[.u8 7, .u64 42000]`. -/
theorem witness_unsigned_ok :
    ∃ t, invokeBoundExt runtimeTarget 128 16 progAcc (coreWithdrawIx 42000) wEntriesRO none wCur
      Err.incorrectProgramId (mkWitnessState pkProg pkProg) = .ok () t :=
  invokeBoundExt_unsigned_fwd (mkWitnessState pkProg pkProg)
    (mkWitness_sp pkProg pkProg)
    (by rw [witness_progKey_eq, witness_storedKey_eq])
    (mkWitness_accMemLo_zero pkProg pkProg)
    (mkWitness_priv pkProg pkProg)
    (mkWitness_handler pkProg pkProg)
    (mkWitness_base pkProg pkProg)
    (mkWitness_link pkProg pkProg)
    (mkWitness_tx pkProg pkProg)

/-- End-to-end backward + forward soundness witness on the concrete unsigned runtime-target CPI:
    extracts exact target pubkey `pkProg`, exact 9-byte `[7, 42000_le8]` payload,
    unsigned `(groups = 0, count = 0)`, and singleton `cpiTrace`! -/
theorem witness_unsigned_bound_trace :
    ∃ t groups count sPre uPost,
      let s := mkWitnessState pkProg pkProg
      let ix := coreWithdrawIx 42000
      let call := callArgs (s.stackSp - 16 - 0 - 128)
        (toMetaEntries wCur wEntriesRO.list) (toAccountViews wCur wEntriesRO.list) groups count
      invokeBoundExt runtimeTarget 128 16 progAcc ix wEntriesRO none wCur Err.incorrectProgramId s =
        .ok () t ∧
      BoundCpiTrace pkProg progAcc ⟨s.stackSp - 16, UInt64.ofNat ix.byteLen⟩
        (toMetaEntries wCur wEntriesRO.list) (toAccountViews wCur wEntriesRO.list)
        groups count sPre uPost t call ∧
      memReadBytes uPost.mem (call.inv uPost).dataPtr 9 = ix.toBytes ∧
      groups = 0 ∧ count = 0 ∧
      t.cpiTrace = [call.inv uPost] := by
  obtain ⟨t, hRun⟩ := witness_unsigned_ok
  have hRead := witness_storedKey_eq pkProg pkProg
  obtain ⟨groups, count, sPre, uPost, hTrace, hData, _, hNone, _, hTr, _, _, _⟩ :=
    invokeBoundExt_spec (by decide) (by decide) (by decide) (by decide)
      ⟨by decide, by decide⟩
      (fun e he => by
        simp only [wEntriesRO, BoundEntries.cons, BoundEntries.nil, List.mem_singleton] at he
        subst he
        exact ⟨by decide, by decide⟩)
      (by decide) (by decide) hRun
  rw [hRead] at hTrace
  obtain ⟨hG, hC⟩ := hNone rfl
  have hEmpty : (mkWitnessState pkProg pkProg).cpiTrace = [] := rfl
  rw [hEmpty, List.nil_append] at hTr
  exact ⟨t, groups, count, sPre, uPost, hRun, hTrace, hData, hG, hC, hTr⟩

/-- Wrong-target rejection witness on runtime stored-key target! -/
theorem witness_wrong_target_rejects :
    invokeBoundExt runtimeTarget 128 16 progAcc (coreWithdrawIx 42000) wEntriesRO none wCur
      Err.incorrectProgramId (mkWitnessState pkProg pkWrong) =
    .err Err.incorrectProgramId (mkWitnessState pkProg pkWrong) := by
  apply invokeBoundExt_rejects_wrong_target
  rw [witness_progKey_eq, witness_storedKey_eq]
  decide

/-! ### 2. Strict 0-Heap sBPF v3 Compilation Gate (Runtime Stored-Key Target, Unsigned & PDA-Signed) -/

private def vSpec : AccountSpec WSlot := { writable := true, owner := .program, minSize := 64 }
private def rSpec : AccountSpec WSlot := { writable := true, owner := .program, minSize := 16 }

private abbrev testPda : PdaSpecN WSlot :=
  ⟨0x5641554C, some (.account 0), none, 254⟩

def unsignedRuntimeSpec : BoundCpiSpecExt WSlot UInt64 UInt64 :=
  BoundCpiSpecExt.unsigned runtimeTarget 2 128 16
    (fun _ _ amt => coreWithdrawIx amt)
    (fun _ _ _ => wEntriesWR)

def signedRuntimeSpec : BoundCpiSpecExt WSlot UInt64 UInt64 :=
  BoundCpiSpecExt.signed runtimeTarget 2 128 16
    (fun _ _ amt => coreWithdrawIx amt)
    (fun _ _ _ => wEntriesWR)
    (fun _ _ _ => testPda)

def unsignedBoundHandler : VerifiedCpiHandler2 WSlot 8 UInt64 UInt64 where
  first    := 0
  second   := 1
  specs    := [(0, vSpec), (1, rSpec)]
  distinct := [(0, 1)]
  read     := Query.arg 0 (by decide)
  compute  := fun amt _ => Query.Scalar.pure amt
  fields₁  := fun _ _ _ => LeanSVM.Writes.nil
  fields₂  := fun _ slot _ => LeanSVM.Writes.put 0 slot LeanSVM.Writes.nil
  after    := unsignedRuntimeSpec.toAfter

def signedBoundHandler : VerifiedCpiHandler2 WSlot 8 UInt64 UInt64 where
  first    := 0
  second   := 1
  specs    := [(0, vSpec), (1, rSpec)]
  distinct := [(0, 1)]
  read     := Query.arg 0 (by decide)
  compute  := fun amt _ => Query.Scalar.pure amt
  fields₁  := fun _ _ _ => LeanSVM.Writes.nil
  fields₂  := fun _ slot _ => LeanSVM.Writes.put 0 slot LeanSVM.Writes.nil
  after    := signedRuntimeSpec.toAfter

/-- Real unsigned runtime-target `BoundCpiSpecExt` entrypoint via `unroll_entry` (0 heap!). -/
def unsignedRuntimeBoundEntry (input : Ptr) : SolanaM Unit :=
  unroll_entry [unsignedRuntimeSpec, BoundCpiSpecExt.toAfter, BoundCpiSpecExt.unsigned,
    invokeBoundExt, requireProgTarget, keyPtrExt, coreWithdrawIx, IxBytes.u8, IxBytes.u64,
    IxBytes.nil, wEntriesWR, BoundEntries.cons, BoundEntries.nil, PdaSpecN.withOpt]
    (unsignedBoundHandler.entry getClockSlot Err.invalidAccountData input)

/-- Real PDA-signed runtime-target `BoundCpiSpecExt` entrypoint via `unroll_entry` (0 heap!). -/
def signedRuntimeBoundEntry (input : Ptr) : SolanaM Unit :=
  unroll_entry [signedRuntimeSpec, BoundCpiSpecExt.toAfter, BoundCpiSpecExt.signed,
    invokeBoundExt, requireProgTarget, keyPtrExt, coreWithdrawIx, IxBytes.u8, IxBytes.u64,
    IxBytes.nil, wEntriesWR, BoundEntries.cons, BoundEntries.nil, testPda,
    PdaSpecN.withOpt, PdaSpecN.write]
    (signedBoundHandler.entry getClockSlot Err.invalidAccountData input)

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let env ← Lean.getEnv
  for nm in [``unsignedRuntimeBoundEntry, ``signedRuntimeBoundEntry] do
    match LeanSVM.Compiler.compileEntrypointCertifiedStrict env nm with
    | .ok res =>
      if !res.lowerValid then
        throwError "compileEntrypointCertifiedStrict lowerValid=false for {nm}"
      if res.heapBytes != 0 then
        throwError "compileEntrypointCertifiedStrict allocated {res.heapBytes}B heap for {nm}"
      IO.println s!"[STRICT-CERT OK] {nm}: heap={res.heapBytes}B lowerValid={res.lowerValid}"
    | .error err =>
      throwError "compileEntrypointCertifiedStrict failed for {nm}: {err}"

end LeanSVM.Verify.DslBoundCpiExtTest

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslBoundCpiExtTest."
