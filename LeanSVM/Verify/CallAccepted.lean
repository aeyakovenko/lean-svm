import LeanSVM.Verify.CallRecord
import LeanSVM.Verify.CpiCallerTransport

/-!
# LeanSVM.Verify.CallAccepted

`call_accepted`: a call without a signer seed succeeds, when the called program accepts it. The caller has to show
that the program account is the wanted one, that the passed accounts are distinct accounts of the transaction, and
that the call asks for no right the transaction does not have (`Granted`). Use it to show that a handler can succeed
at all.

What it does not cover: calls signed by a program-derived address, called programs that change an account, linked
programs (`linkedCalleeProgs`), and code whose own writes are checked (`cpiBaselineMem`).
-/
set_option autoImplicit false

namespace LeanSVM.Verify.CallAccepted

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DslBoundCpiExt
open LeanSVM.Verify.DslCpiBind LeanSVM.Verify.DslCpiEffect LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.CpiCallerFrame
open LeanSVM.Verify.CpiCallerTransport
open LeanSVM.Verify.CallRecord

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ixd : ByteArray} {pid : Pubkey} {ι : Type}

/-- What the state of the calling program still shares with the start of the instruction: it has not changed the
    addresses, flags and lengths of the serialized accounts, and has made no call that allocated account data. -/
structure Caller (b : TxSlotBundle c ms sg ixd pid ms.length) (s : SvmState) : Prop where
  top : s.stackSp.toNat ≤ STACK_MEM_HI.toNat
  layout : ∀ x, CallerHeaderByte ACC_MEM_LO b.specs x → s.mem x = b.sPre.mem x
  privileges : s.callerSlotPrivileges = b.sPre.callerSlotPrivileges
  lens : s.callerSlots = b.sPre.callerSlots
  linked : s.linkedCalleeProgs = []
  baseline : s.cpiBaselineMem = none
  allocated : s.txDataAllocated = 0

theorem lens_at {mem : Ptr → UInt8} (p : Ptr) (n : Nat) {info : CpiAccountInfo}
    (h : info ∈ decodeCpiInfos mem p n) : memReadU64 mem (info.infoPtr + 16) = info.dataLen := by
  induction n generalizing p with
  | zero => cases h
  | succ n ih =>
    rcases List.mem_cons.mp h with rfl | h
    · rfl
    · exact ih _ h

/-- Account `i` may be passed with these flags: it is the first mention of its address, `writable` and `signer` are
    asked for only where the transaction has them, and an account passed as writable is no program. -/
structure Granted (b : TxSlotBundle c ms sg ixd pid ms.length) (i : Fin ms.length) (writable signer : Bool) :
    Prop where
  full : b.nonDup i = true
  size : (b.acct i).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat
  write : writable = true → metaIsWritable ms (b.key i) = true ∧ (b.acct i).executable = false
  sign : signer = true → b.key i ∈ sg

variable {b : TxSlotBundle c ms sg ixd pid ms.length} {s : SvmState} {i : Fin ms.length} {wr si : Bool}
  {idx : ι → Fin ms.length}

theorem Caller.slot (C : Caller b s) (hnd : b.nonDup i = true) :
    accKey s (b.slotPtr i.val) = b.key i ∧
      s.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = UInt64.ofNat (b.acct i).data.size ∧
      CallerAccount s (b.slotPtr i.val) ∧ AccWindow (b.slotPtr i.val) := by
  have hI := b.slot_info hnd
  have hStack : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have F := ConstructiveChainAuto.slotFacts b i.isLt hnd
  have hKeyAt : (AccountView.keyPtr (b.slotPtr i.val)).toNat = (b.slotPtr i.val).toNat + 8 :=
    keyPtr_toNat_of_lt (by omega)
  have h80 : (b.slotPtr i.val + ABI.accDataLenOffset).toNat = (b.slotPtr i.val).toNat + 80 :=
    u64_add_ofNat_toNat_noWrap (k := 80) (by omega)
  have layout {x : Ptr} (h : inSpanNat (b.slotPtr i.val) 40 x ∨ inSpan (b.slotPtr i.val + ABI.accDataLenOffset) 8 x) :
      s.mem x = b.sPre.mem x := by
    have hiS : i.val < b.specs.length := (txAccSpecs_length c ms sg).symm ▸ i.isLt
    refine C.layout x (Or.inr (Or.inr ⟨i.val, hiS, ?_⟩))
    refine (ite_eq_right fun hDup => ?_).mpr h
    have hNd : (b.specs[i.val]'hiS).isDup = false := b.hNonDup i hnd
    rw [hNd] at hDup
    cases hDup
  have recorded := callerRecorded_of_serialized b hnd C.lens C.layout
  refine ⟨?_, ?_, ⟨hI.1, by omega, ?_, recorded⟩, ⟨by omega, by omega⟩⟩
  · refine Eq.trans ?_ F.key
    refine readPubkey_eq_of_memEqRange (by omega) fun x hx => layout (Or.inl ?_)
    have h1 := hx.1
    have h2 := hx.2
    have h32 : (32 : UInt64).toNat = 32 := rfl
    exact ⟨by omega, by omega⟩
  · refine Eq.trans ?_ F.dataLen
    exact readU64_eq_of_memEqRange (by omega) fun x hx => layout (Or.inr hx)
  · rw [C.privileges, b.bundle_callerSlotPrivileges_at hnd]
    simp

/-- The header of an account passed as writable says that it is no program. -/
theorem Caller.notProgram (C : Caller b s) (G : Granted b i true si) :
    s.readU8 (b.slotPtr i.val + ABI.accIsExecutableOffset) = 0 := by
  have hI := b.slot_info G.full
  have hiS : i.val < b.specs.length := (txAccSpecs_length c ms sg).symm ▸ i.isLt
  refine Eq.trans ?_ (ConstructiveAuto.notProgram_of_bundle b G.full (G.write rfl).2)
  refine C.layout _ (Or.inr (Or.inr ⟨i.val, hiS, ?_⟩))
  refine (ite_eq_right fun hDup => ?_).mpr (Or.inl ?_)
  · have hNd : (b.specs[i.val]'hiS).isDup = false := b.hNonDup i G.full
    rw [hNd] at hDup
    cases hDup
  · have h3 : (b.slotPtr i.val + ABI.accIsExecutableOffset).toNat = (b.slotPtr i.val).toNat + 3 :=
      u64_add_ofNat_toNat_noWrap (k := 3) (by omega)
    change inSpanNat (b.slotPtr i.val) 40 _
    unfold inSpanNat
    rw [h3]
    omega

theorem Caller.rights (C : Caller b s) (G : Granted b i wr si) :
    AgaveAuto.CallerSlotConsistent s (b.slotPtr i.val) wr ∧
      (wr = true → SplTokenSpecs.accCallerWritable s (b.slotPtr i.val) = true) ∧
      (si = true → SplTokenSpecs.accCallerSigner s (b.slotPtr i.val) = true) := by
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · refine (callerSlotCert_of_serialized (b := b) (i := i) (m := wr) G.full ?_).of_mem_eq C.lens C.layout
    cases wr with
    | false => rfl
    | true => simp [(G.write rfl).2]
  · unfold SplTokenSpecs.accCallerWritable
    rw [C.privileges, b.bundle_callerSlotPrivileges_at G.full]
    exact (G.write h).1
  · unfold SplTokenSpecs.accCallerSigner
    rw [C.privileges, b.bundle_callerSlotPrivileges_at G.full]
    simp [G.sign h]

theorem Caller.admitted (C : Caller b s) {u : SvmState} {call : CpiCallArgs} {program : AccountView}
    {ix : LeanSVM.ByteSlice} {metas : List MetaEntry} {views : List AccountView}
    (wire : CpiInvokeSpec s u call program ix metas views)
    (hViews : ∀ a ∈ views, ∃ i : Fin ms.length, a = b.slotPtr i.val ∧ b.nonDup i = true ∧
      (b.acct i).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat)
    (accepts : s.cpiHandler u.mem (call.inv u) = (0, u.mem)) : Admitted s u call := by
  intro _
  have hAll : ∀ info ∈ (call.inv u).infos, info.dataLen = memReadU64 u.mem (info.lamportsPtr + 8) ∧
      memReadU64 u.mem (info.infoPtr + 16) = info.dataLen ∧ info.dataLen ≤ MAX_ACCOUNT_DATA_LEN := by
    intro info h
    refine ⟨?_, lens_at _ _ h, ?_⟩
    all_goals
      rw [wire.infos] at h
      obtain ⟨a, ha, hInfo, _⟩ := info_of_mem _ _ wire.infosEnd h
      obtain ⟨i, rfl, hnd, hMax⟩ := hViews a ha
      obtain ⟨_, hLen, _, hWin⟩ := C.slot hnd
      have hDl : info.dataLen = s.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) :=
        congrArg CpiAccountInfo.dataLen hInfo
    · have hLp : info.lamportsPtr = b.slotPtr i.val + 72 := congrArg CpiAccountInfo.lamportsPtr hInfo
      have h80 : (b.slotPtr i.val + 80).toNat = (b.slotPtr i.val).toNat + 80 :=
        u64_add_ofNat_toNat_noWrap (k := 80) (by
          have := hWin.2
          omega)
      have hWin1 := hWin.1
      have hWin2 := hWin.2
      have hRoom := C.top
      rw [hDl, hLp, u64_add_assoc]
      exact (readU64_eq_of_memEqRange (s1 := u) (s2 := s) (by
        change (b.slotPtr i.val + 80).toNat + 8 ≤ _
        omega) fun x hx => wire.above x (by
          have h1 : (b.slotPtr i.val + 80).toNat ≤ x.toNat := hx.1
          omega)).symm
    · rw [hDl, hLen]
      refine UInt64.le_iff_toNat_le.mpr ?_
      rw [UInt64.toNat_ofNat']
      exact Nat.le_trans (Nat.mod_le ..) hMax
  refine ⟨u.mem, ?_, ?_, ?_, ?_⟩
  · refine List.all_eq_true.mpr fun info h => ?_
    obtain ⟨h1, h2, h3⟩ := hAll info (cpiActiveInfos_mem h)
    refine Bool.and_eq_true_iff.mpr ⟨by rw [← h1, beq_self_eq_true, Bool.true_or], ?_⟩
    split
    · rfl
    · simp [cpiGrowthOk, cpiLensAgree, ← h1, h2, h3]
  · exact accepts
  · exact beq_self_eq_true _
  · rw [cpiTotalDataIncrease_eq_zero_of_le _ _ _ _ (fun info h _ _ => by
      rw [(hAll info (cpiActiveInfos_mem h)).2.1]
      exact UInt64.le_refl _), C.allocated]
    exact ⟨UInt64.le_refl _, by decide⟩

/-- A call to the wanted program, with distinct accounts and no more rights than the transaction has, succeeds when
    that program accepts it. `accepts`: whatever it is asked, it returns success and changes nothing. -/
theorem call_accepted {target : TargetKey ι} {reserve ixReserve : UInt64} {j : Fin ms.length} {ix : IxBytes}
    {entries : BoundEntries ι} {err : UInt64} (hIxAl : ((ixReserve + 7) &&& 0xfffffffffffffff8) = ixReserve)
    (hIxFit : ix.byteLen ≤ ixReserve.toNat) (hResAl : ((reserve + 7) &&& 0xfffffffffffffff8) = reserve)
    (hResFit : 40 + 72 * entries.list.length ≤ reserve.toNat) (hNum : entries.list.length ≤ 255)
    (hRoom : ixReserve.toNat + reserve.toNat < s.stackSp.toNat) (C : Caller b s)
    (hProgram : b.nonDup j = true) (hKey : accKey s (b.slotPtr j.val) = target.read s (Query.slotCursor b idx))
    (accepts : ∀ mem inv, memReadPubkey mem inv.progKeyPtr = target.read s (Query.slotCursor b idx) →
      s.cpiHandler mem inv = (0, mem))
    (hNodup : (entries.list.map fun e => b.key (idx e.1)).Nodup)
    (hGrant : ∀ e ∈ entries.list, Granted b (idx e.1) e.2.1 e.2.2) :
    ∃ t, invokeBoundExt target reserve ixReserve (b.slotPtr j.val) ix entries none (Query.slotCursor b idx) err s =
      .ok () t := by
  let p := Query.slotCursor b idx
  have hHiLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hTop := C.top
  have hIxSp : (s.stackSp - ixReserve).toNat = s.stackSp.toNat - ixReserve.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
  let tail : SolanaM Unit :=
    CallSigner.withOpt none p fun groups count =>
      stackAlloc reserve >>= fun buf =>
      let infos := buf + entries.infosOff
      entries.emitInfos p infos (
        entries.emitMetas p (buf + 40) (
          CPI.writeInstruction buf (AccountView.keyPtr (b.slotPtr j.val)) (buf + 40) entries.num
            (s.stackSp - ixReserve) ix.len >>= fun _ =>
          sysInvokeSignedC buf infos entries.num groups count >>= fun rc =>
          SolanaM.require (rc == 0) rc))
  obtain ⟨s1, hIxW, _, hFrame, hSp1, hH1, _, _, hPr1, hBase1, hLink1, hTx1, hLens1, -⟩ :=
    IxBytes.write_spec (s.stackSp - ixReserve) 0 ix tail { s with stackSp := s.stackSp - ixReserve }
      (by
        rw [u64_add_0]
        omega) (by
        change 0 + _ < _
        omega)
  have hSp1' : s1.stackSp.toNat = s.stackSp.toNat - ixReserve.toNat := (congrArg UInt64.toNat hSp1).trans hIxSp
  have hAbove (x : Ptr) (hx : STACK_MEM_HI.toNat ≤ x.toNat) : s1.mem x = s.mem x := hFrame x (Or.inr (by
    rw [u64_add_0, hIxSp]
    omega))
  have hStack : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have C1 : Caller b s1 := {
    top := by omega
    layout := fun x hx => (hAbove x (by
      have h1 := CallerHeaderByte.input_le b.validInput hx
      omega)).trans (C.layout x hx)
    privileges := hPr1.trans C.privileges
    lens := hLens1.trans C.lens
    linked := hLink1.trans C.linked
    baseline := hBase1.trans C.baseline
    allocated := hTx1.trans C.allocated }
  have hMLen : (toMetaEntries p entries.list).length = entries.list.length := List.length_map _
  have hVLen : (toAccountViews p entries.list).length = entries.list.length := List.length_map _
  have hBuf : (s1.stackSp - reserve).toNat = s1.stackSp.toNat - reserve.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
  obtain ⟨_, t, hInv, _⟩ := CpiMarshalForward.invokeSigned_forward (reserve := reserve) (s := s1)
    (program := b.slotPtr j.val) (ix := ⟨s.stackSp - ixReserve, ix.len⟩) (entries := toMetaEntries p entries.list)
    (views := toAccountViews p entries.list) (groups := 0) (count := 0) hResAl
    (by
      rw [hMLen, hVLen]
      omega)
    ⟨by omega, by omega⟩ (UInt64.lt_iff_toNat_lt.mpr (by omega)) (hMLen ▸ hNum) (hVLen ▸ hNum)
    (plain := fun e he => by
      obtain ⟨⟨i, w, g⟩, h, rfl⟩ := List.mem_map.mp he
      cases w
      · exact Or.inl rfl
      · exact Or.inr (C1.notProgram (hGrant _ h)))
    (fun e he => by
      obtain ⟨⟨_, w, g⟩, _, rfl⟩ := List.mem_map.mp he
      cases w
      all_goals cases g
      all_goals
        simp only [↓reduceIte, Bool.false_eq_true]
        exact ⟨by decide, by decide⟩)
    (fun u _ => cpiSignerSeedsValid_of_zero _ _ rfl)
    (fun e he => by
      obtain ⟨e, h, rfl⟩ := List.mem_map.mp he
      exact (C1.slot (hGrant e h).full).2.2.2)
    (fun a ha => by
      obtain ⟨e, h, rfl⟩ := List.mem_map.mp ha
      exact (C1.slot (hGrant e h).full).2.2.2)
    (by
      have hKeys : (toAccountViews p entries.list).map (accKey s1) = entries.list.map fun e => b.key (idx e.1) := by
        simp only [toAccountViews, List.map_map]
        exact List.map_congr_left fun e h => (C1.slot (hGrant e h).full).1
      rw [hKeys]
      exact hNodup)
    (fun u _ m he => by
      obtain ⟨e, h, rfl⟩ := List.mem_map.mp he
      obtain ⟨hCons, hWr, hSi⟩ := C1.rights (hGrant e h)
      refine ⟨_, List.mem_map.mpr ⟨e, h, rfl⟩, rfl, ?_, fun hw => hWr ?_, fun hs => Or.inl (hSi ?_)⟩
      · obtain ⟨i, w, g⟩ := e
        cases w
        all_goals exact hCons
      · obtain ⟨i, w, g⟩ := e
        cases w
        · exact absurd rfl hw
        · rfl
      · obtain ⟨i, w, g⟩ := e
        cases g
        · exact absurd rfl hs
        · rfl)
    (fun u _ hBase _ hSome => by
      rw [hBase, C1.baseline] at hSome
      cases hSome)
    (fun u wire => C1.admitted wire (fun a ha => by
      obtain ⟨e, h, rfl⟩ := List.mem_map.mp ha
      exact ⟨idx e.1, rfl, (hGrant e h).full, (hGrant e h).size⟩) (by
      rw [hH1]
      refine accepts _ _ ?_
      rw [wire.programPtr, ← hKey]
      have hWin := (C.slot hProgram).2.2.2
      have hKeyAt : (AccountView.keyPtr (b.slotPtr j.val)).toNat = (b.slotPtr j.val).toNat + 8 :=
        keyPtr_toNat_of_lt (by
          have := hWin.2
          omega)
      have h1 := hWin.1
      have h2 := hWin.2
      refine readPubkey_eq_of_memEqRange (s1 := u) (s2 := s) (by omega) fun x hx => ?_
      have := hx.1
      exact (wire.above x (by omega)).trans (hAbove x (by omega))))
    (fun a ha => by
      obtain ⟨e, h, rfl⟩ := List.mem_map.mp ha
      exact (C1.slot (hGrant e h).full).2.2.1)
  refine ⟨t, ?_⟩
  have hPin : requireProgTarget (b.slotPtr j.val) target p err s = .ok () s :=
    (requireProgTarget_ok_iff ..).mpr ⟨rfl, hKey⟩
  have hStep : invokeBoundExt target reserve ixReserve (b.slotPtr j.val) ix entries none p err s = tail s1 := by
    unfold invokeBoundExt
    simp only [Bind.bind, SolanaM.bind, hPin, stackAlloc_ok_ext s ixReserve hIxAl]
    exact hIxW
  rw [hStep]
  exact (congrFun (invokeBody_eq_invokeSigned reserve (b.slotPtr j.val) (s.stackSp - ixReserve) ix.len entries 0 0 p)
    s1).trans hInv

end LeanSVM.Verify.CallAccepted
