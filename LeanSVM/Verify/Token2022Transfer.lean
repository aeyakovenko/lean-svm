import LeanSVM.Verify.AccountHeaderTactic
import LeanSVM.Verify.ExitViewAuto
import LeanSVM.Verify.CpiInvokeAuto
import LeanSVM.Verify.CpiCallerTransport
import LeanSVM.Verify.SlotFrameAuto
import LeanSVM.Verify.SplTransferAuto
import LeanSVM.Verify.Token2022Cpi
import LeanSVM.Verify.Hygiene

/-!
A checked Token-2022 transfer stages four account views, with or without a PDA signer.
The transaction may have any number of slots. A successful invocation gives the decoded packet,
a frame outside the writable accounts and preservation of positive lamports on foreign accounts.
-/
set_option autoImplicit false
namespace LeanSVM.Verify.Token2022Transfer

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.SplTransferAuto
open LeanSVM.Verify.ExitViewAuto (ExistingFunded)
open WireAuto.CpiBufAuto

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {pid : Pubkey} {hCpi : VerifyCpiHandler}
structure SlotPtrFacts {n : Nat} (b : TxSlotBundle c metas signers ix pid n) (i : Fin n) where
  lo : ACC_MEM_LO.toNat ≤ (b.slotPtr i.val).toNat
  hi : (b.slotPtr i.val).toNat + 88 + (b.acct i).data.size + 10240 < 2 ^ 64
  keyEq : (AccountView.keyPtr (b.slotPtr i.val)).toNat = (b.slotPtr i.val).toNat + 8
  ownEq : (AccountView.ownerPtr (b.slotPtr i.val)).toNat = (b.slotPtr i.val).toNat + 40
  lamEq : (b.slotPtr i.val + ABI.accLamportsOffset).toNat = (b.slotPtr i.val).toNat + 72
  lamEnd : (b.slotPtr i.val + ABI.accLamportsOffset + 8).toNat = (b.slotPtr i.val).toNat + 80
  lenEq : (b.slotPtr i.val + ABI.accDataLenOffset).toNat = (b.slotPtr i.val).toNat + 80
  dataEq : (b.dataPtr i.val).toNat = (b.slotPtr i.val).toNat + 88
  keyPre : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr i.val)) = b.key i
  ownPre : accOwner b.sPre (b.slotPtr i.val) = (b.acct i).owner
  lenPre : b.sPre.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = UInt64.ofNat (b.acct i).data.size
  lenNat : (b.sPre.readU64 (b.slotPtr i.val + ABI.accDataLenOffset)).toNat = (b.acct i).data.size
theorem SlotPtrFacts.of {n : Nat} (b : TxSlotBundle c metas signers ix pid n) {i : Fin n}
    (nd : b.nonDup i = true) : SlotPtrFacts b i :=
  have info := b.slot_info nd
  have : ABI.accLamportsOffset.toNat = 72 ∧ ABI.accDataLenOffset.toNat = 80 ∧ (8 : UInt64).toNat = 8 := ⟨rfl, rfl, rfl⟩
  have hLam := u64_add_toNat_noWrap (a := b.slotPtr i.val) (b := ABI.accLamportsOffset) (by omega)
  ⟨info.1, info.2.1, keyPtr_toNat_of_lt (by omega), ownerPtr_toNat_of_lt (by omega), hLam,
    (u64_add_toNat_noWrap (a := b.slotPtr i.val + ABI.accLamportsOffset) (b := 8) (by omega)).trans (by omega),
    u64_add_toNat_noWrap (a := b.slotPtr i.val) (b := ABI.accDataLenOffset) (by omega), dataPtr_toNat_of_lt (by omega),
    info.2.2.2.1, info.2.2.2.2.1, info.2.2.2.2.2.2.1,
    (congrArg UInt64.toNat info.2.2.2.2.2.2.1).trans (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)])⟩
theorem SlotPtrFacts.dataAdd {n : Nat} {b : TxSlotBundle c metas signers ix pid n} {i : Fin n}
    (sf : SlotPtrFacts b i) {k : Nat} (hk : k ≤ (b.acct i).data.size + 10240) :
    (b.dataPtr i.val + UInt64.ofNat k).toNat = (b.slotPtr i.val).toNat + 88 + k := by
  have := sf.hi
  have := sf.dataEq
  rw [u64_add_ofNat_toNat_noWrap (k := k) (by omega), sf.dataEq]
theorem readPubkey_of_accMem {s t : SvmState} {p : Ptr} (lo : ACC_MEM_LO.toNat ≤ p.toNat)
    (hi : p.toNat + 32 ≤ 2 ^ 64) (h : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s.mem x = t.mem x) :
    readPubkey s p = readPubkey t p :=
  readPubkey_eq_of_memEqRange hi fun x hx => h x (Nat.le_trans lo hx.1)

variable {count : Nat} {token : Fin count}

/-- The decoded four-account transfer and the exact runtime writeback, indexed by the token slot. -/
structure MirrorTransferPrep (b : TxSlotBundle c metas signers ix pid count) (src dst mint auth : Fin count)
    (a signersPtr : Ptr) (amount : UInt64) (hCpi : VerifyCpiHandler) (s0 sA sPost : SvmState) where
  buf : Ptr
  sPrep : SvmState
  proposedMem : UInt64 → UInt8
  inv : CpiInvocation
  hInvEq : inv = decodeCpiInvocation sPrep.mem buf (buf + 104) 4 signersPtr
    (if signersPtr == 0 then 0 else 1) sPrep.callerProgramId sPrep.txDataAllocated sPrep.callerSlotPrivileges
    sPrep.slot sPrep.epochStartTimestamp sPrep.epoch sPrep.leaderScheduleEpoch
    sPrep.unixTimestamp sPrep.rent sPrep.callerSlotOrigDataLens
  hBufEq : buf = a - 344
  hBufNW : buf.toNat + 344 ≤ STACK_MEM_HI.toNat
  hBuf344 : buf.toNat + 344 = a.toNat
  hPrepOut : ∀ x, ¬ inSpanNat buf 344 x → sPrep.mem x = sA.mem x
  hPrepAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sPrep.mem x = s0.mem x
  hPrepSp : sPrep.stackSp = buf
  hPrepHand : sPrep.cpiHandler = hCpi
  hPrepCaller : sPrep.callerProgramId = s0.callerProgramId
  hPrepPriv : sPrep.callerSlotPrivileges = s0.callerSlotPrivileges
  hPrepLens : sPrep.callerSlotOrigDataLens = sA.callerSlotOrigDataLens
  hSys : sysInvokeSignedC buf (buf + 104) 4 signersPtr (if signersPtr == 0 then 0 else 1) sPrep = .ok 0 sPost
  hPrivOk : cpiPrivilegesValid sPrep.mem inv = true
  hHandCall : hCpi sPrep.mem inv = (0, proposedMem)
  hSpPost : sPost.stackSp = sPrep.stackSp
  hHandPost : sPost.cpiHandler = sPrep.cpiHandler
  hCallerPost : sPost.callerProgramId = sPrep.callerProgramId
  hMemPost : ∀ x, sPost.mem x =
    if cpiAddrWritable sPrep.mem proposedMem inv x (cpiModeOf sPrep inv) then proposedMem x else sPrep.mem x
  hInvProg : inv.progKeyPtr = AccountView.keyPtr (b.slotPtr token.val)
  hInvMetasPtr : inv.metasPtr = buf + 40
  hInvMetasLen : inv.metasLen = 4
  hInvInfos : inv.infos = [tcInfo sA (buf + 104) (b.slotPtr src.val), tcInfo sA (buf + 160) (b.slotPtr mint.val),
    tcInfo sA (buf + 216) (b.slotPtr dst.val), tcInfo sA (buf + 272) (b.slotPtr auth.val)]
  hMetas : decodeCpiMetas sPrep.mem inv.metasPtr inv.metasLen.toNat =
    [{ pubkeyPtr := AccountView.keyPtr (b.slotPtr src.val), isWritable := true, isSigner := false },
     { pubkeyPtr := AccountView.keyPtr (b.slotPtr mint.val), isWritable := false, isSigner := false },
     { pubkeyPtr := AccountView.keyPtr (b.slotPtr dst.val), isWritable := true, isSigner := false },
     { pubkeyPtr := AccountView.keyPtr (b.slotPtr auth.val), isWritable := false, isSigner := true }]
  hProgKey22 : readPubkey sPrep inv.progKeyPtr = splToken2022ProgId
  h22 : isToken2022Inv sPrep.mem inv
  hop : sPrep.mem inv.dataPtr = 12
  hamount : memReadU64 sPrep.mem (inv.dataPtr + 1) = amount

private theorem writeMetasList_bind4 (p : Ptr) (a0 a1 a2 a3 : AccountView) (w0 sg0 w1 sg1 w2 sg2 w3 sg3 : UInt8)
    (k : SolanaM Unit) :
    (CPI.writeMeta p a0 w0 sg0 >>= fun _ => CPI.writeMeta (p + 16) a1 w1 sg1 >>= fun _ =>
      CPI.writeMeta (p + 32) a2 w2 sg2 >>= fun _ => CPI.writeMeta (p + 48) a3 w3 sg3 >>= fun _ => k) =
      (writeMetasList p [(a0, w0, sg0), (a1, w1, sg1), (a2, w2, sg2), (a3, w3, sg3)] >>= fun _ => k) := by
  simp only [writeMetasList, bind_assoc, pure_bind, u64_add_assoc, UInt64.reduceAdd]

private theorem writeInfosList_bind4 (p : Ptr) (a0 a1 a2 a3 : AccountView) (k : SolanaM Unit) :
    (CPI.writeAccountInfo p a0 >>= fun _ => CPI.writeAccountInfo (p + 56) a1 >>= fun _ =>
      CPI.writeAccountInfo (p + 112) a2 >>= fun _ => CPI.writeAccountInfo (p + 168) a3 >>= fun _ => k) =
      (writeInfosList p [a0, a1, a2, a3] >>= fun _ => k) := by
  simp only [writeInfosList, bind_assoc, pure_bind, u64_add_assoc, UInt64.reduceAdd]

/-- Preparing the call needs non-duplicate slots only for the token program
and the four accounts in the transfer. Other transaction slots may alias. -/
noncomputable def mirrorExecTransferChecked_prep_slots
    (b : TxSlotBundle c metas signers ix pid count) {src dst mint auth : Fin count}
    (ndToken : b.nonDup token = true)
    (nd : ∀ i ∈ [src, mint, dst, auth], b.nonDup i = true)
    {a signersPtr : Ptr} {amount : UInt64} {decimals : UInt8} {s0 sA sPost : SvmState}
    (hHand0 : s0.cpiHandler = hCpi) (hAH : sA.cpiHandler = s0.cpiHandler)
    (hAC : sA.callerProgramId = s0.callerProgramId) (hAPriv : sA.callerSlotPrivileges = s0.callerSlotPrivileges)
    (hASp : sA.stackSp = a) (hALo : 344 ≤ a.toNat) (hAHi : a.toNat ≤ STACK_MEM_HI.toNat)
    (hAbvA : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sA.mem x = s0.mem x)
    (hA0 : sA.readU64 a = b.slotPtr src.val) (hA1 : sA.readU64 (a + 8) = b.slotPtr mint.val)
    (hA2 : sA.readU64 (a + 16) = b.slotPtr dst.val) (hA3 : sA.readU64 (a + 24) = b.slotPtr auth.val)
    (hTok22 : accKey s0 (b.slotPtr token.val) = splToken2022ProgId)
    (hExec : mirrorExecTransferChecked (b.slotPtr token.val) a amount decimals signersPtr sA = .ok () sPost) :
    MirrorTransferPrep (token := token) b src dst mint auth a signersPtr amount hCpi s0 sA sPost := by
  apply Classical.choice
  as_aux_lemma =>
    iterate 4 replace hExec := LeanSVM.Verify.bind_loadU64_ok hExec
    rw [u64_add_0, hA0, hA1, hA2, hA3] at hExec
    simp only [writeMetasList_bind4, writeInfosList_bind4, bind_ok_iff] at hExec
    obtain ⟨buf, s1, hAlloc, _, sD0, hD0, _, sD1, hD1, _, sD2, hD2, _, sM, hM, _, sI, hI, _, sPrep, hIx, _, _,
      hSys, hReq0⟩ := hExec
    obtain ⟨hRc, rfl⟩ := (require_ok_iff ..).mp hReq0
    cases beq_iff_eq.mp hRc
    have ⟨hBufEq, hBufHi, hs1Eq⟩ := stackAlloc_ok (n := 344) (by decide) (hASp ▸ hALo) hAlloc
    have hBuf344 : buf.toNat + 344 = a.toNat := hASp ▸ hBufHi
    obtain ⟨hNz, _, _, _, _, hSpPost, hHandPost, hCallerPost, _, _, _, _⟩ :=
      sysInvokeSignedC_ok0_elim _ _ _ _ _ _ _ hSys
    have h344Lt : (344 : UInt64) < sA.stackSp := UInt64.lt_iff_toNat_lt.mpr
      (Nat.lt_of_le_of_ne (show (344 : UInt64).toNat ≤ sA.stackSp.toNat from hASp ▸ hALo) fun h =>
        hNz (UInt64.toNat_inj.mp (UInt64.toNat_zero.symm ▸ by
          have : (344 : UInt64).toNat = 344 := rfl
          omega)))
    have ⟨_, bg, sc0⟩ := CpiInvokeAuto.CpiScratchBudget.alloc_frame_eq (by decide) ⟨hASp ▸ hALo, hASp ▸ hAHi⟩
      h344Lt (hBufEq.trans (by rw [hASp])).symm
    obtain ⟨sc1, br1, -⟩ := bg.step_op_u64 (hs1Eq ▸ sc0) (k := 328) (by decide) hD0 hD1
    have hD2' : storeU8 (buf + 337) 0 decimals sD1 = .ok () sD2 := by
      simpa only [storeU8, u64_add_0, u64_add_assoc, UInt64.reduceAdd] using hD2
    obtain ⟨_, wD2⟩ := bg.storeU8_step (k := 337) (by decide) hD2'
    have scD2 := sc1.step_storeU8 ((u64_add_0 (buf + 337)).symm ▸ bg.fit (k := 337) (w := 1) (by decide)) hD2'
    let entries : List CpiInvokeAuto.MetaEntry :=
      [(b.slotPtr src.val, 1, 0), (b.slotPtr mint.val, 0, 0), (b.slotPtr dst.val, 1, 0), (b.slotPtr auth.val, 0, 1)]
    let views := [b.slotPtr src.val, b.slotPtr mint.val, b.slotPtr dst.val, b.slotPtr auth.val]
    let L := CpiInvokeAuto.metasFirstLayout buf entries views signersPtr (if signersPtr == 0 then 0 else 1)
    have ⟨hEL, hVL⟩ : entries.length = 4 ∧ views.length = 4 := ⟨rfl, rfl⟩
    have windows : ∀ acc ∈ views, CpiInvokeAuto.AccWindow acc := fun acc ha => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp
        (show acc ∈ [src, mint, dst, auth].map (fun i => b.slotPtr i.val) from ha)
      exact CpiInvokeAuto.AccWindow.of_inAccMem88 ((inAccMem_slot (nd i hi)).mono (by omega))
    have fitL : L.Fits buf sA.stackSp := by
      apply bg.fits_metasFirst
      all_goals first | rfl | exact hEL ▸ hVL ▸ by decide | exact hEL ▸ by decide | exact hVL ▸ by decide | decide
    obtain ⟨wire, mPtrEq, scU, wAllMem⟩ := bg.marshal_metasFirst_within (L := L) (wAll := 328) (kM := 40)
      (kI := 104) (wM := 64) (wI := 224) (b.slotPtr token.val) ⟨buf + 328, 10⟩ fitL scD2 windows rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide) (by decide) hM hI hIx
    have signed := CpiInvokeAuto.signedCall_of_run (call := L.call) hSys
    have hPrepOut : ∀ x, ¬ inSpanNat buf 344 x → sPrep.mem x = sA.mem x := fun x hx =>
      scU.outside x (by
        unfold inSpanNat at hx
        have : (344 : UInt64).toNat = 344 := rfl
        omega)
    have hPrepAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sPrep.mem x = s0.mem x := fun x hx =>
      (scU.agreeAccMem (hASp ▸ hAHi) x (Nat.le_trans (by decide) hx)).trans (hAbvA x hx)
    have brPrep := (br1.preserveSpan bg (k1 := 328) (k2 := 337) (w1 := 9) (w2 := 1) (by decide) (by decide)
      rfl (Or.inl (by decide)) wD2).preserveSpan bg (k1 := 328) (k2 := 0) (w1 := 9) (w2 := 328) (by decide)
      (by decide) rfl (Or.inr (by decide)) (by simpa only [u64_add_0] using wAllMem)
    have ⟨hOp12, hBytesAmt⟩ := List.cons.inj (brPrep.2 : memReadBytes sPrep.mem (buf + 328) (1 + 8) = _)
    obtain ⟨progLo, progHi, progKey, -⟩ := SlotPtrFacts.of b ndToken
    have hProgKey22 : readPubkey sPrep (L.call.inv sPrep).progKeyPtr = splToken2022ProgId :=
      wire.programPtr ▸ (readPubkey_of_accMem (by omega) (by omega) hPrepAbv).trans hTok22
    exact ⟨⟨buf, sPrep, CpiInvokeAuto.proposal L.call sPrep, L.call.inv sPrep, rfl, hBufEq.trans (by rw [hASp]),
      by omega, hBuf344, hPrepOut, hPrepAbv, scU.sp, scU.handler.trans (hAH.trans hHand0), scU.caller.trans hAC,
      scU.privileges.trans hAPriv, scU.origDataLens, hSys, signed.privileges,
      hHand0 ▸ hAH ▸ scU.handler ▸ signed.success, hSpPost, hHandPost, hCallerPost, signed.writeback,
      wire.programPtr, mPtrEq, (CpiInvokeAuto.IxHdrReady.of_write (bg.hi0 (w := 40) (by decide)) hIx).2.2.2.1,
      by simpa only [show L.call.infosPtr = buf + 104 from rfl, show L.views = views from rfl, views,
        expectedCpiInfosList, expectedCpiInfo, u64_add_assoc, UInt64.reduceAdd] using wire.infos,
      by simpa only [L, CpiInvokeAuto.metasFirstLayout, entries, expectedCpiMetasList, expectedCpiMeta,
        show ((1 : UInt8) != 0) = true from rfl, show ((0 : UInt8) != 0) = false from rfl] using wire.metas,
      hProgKey22, (isProgInv_iff_readPubkey splToken2022ProgId sPrep _).mpr hProgKey22,
      wire.dataPtr ▸ hOp12, wire.dataPtr ▸ ((memReadU64_eq_readU64 sPrep _).trans
        (CpiInvokeAuto.BytesReady.to_readU64 ⟨u64_add_assoc buf 328 1 ▸
          Nat.le_of_lt (bg.lim (k := 329) (w := 8) (by decide)), hBytesAmt⟩))⟩⟩

/-- Compatibility entry point for callers with a bound on the full transaction. -/
noncomputable def mirrorExecTransferChecked_prep
    (b : TxSlotBundle c metas signers ix pid count) (nd : ∀ i, b.nonDup i = true) {src dst mint auth : Fin count}
    {a signersPtr : Ptr} {amount : UInt64} {decimals : UInt8} {s0 sA sPost : SvmState}
    (hHand0 : s0.cpiHandler = hCpi) (hAH : sA.cpiHandler = s0.cpiHandler)
    (hAC : sA.callerProgramId = s0.callerProgramId) (hAPriv : sA.callerSlotPrivileges = s0.callerSlotPrivileges)
    (hASp : sA.stackSp = a) (hALo : 344 ≤ a.toNat) (hAHi : a.toNat ≤ STACK_MEM_HI.toNat)
    (hAbvA : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sA.mem x = s0.mem x)
    (hA0 : sA.readU64 a = b.slotPtr src.val) (hA1 : sA.readU64 (a + 8) = b.slotPtr mint.val)
    (hA2 : sA.readU64 (a + 16) = b.slotPtr dst.val) (hA3 : sA.readU64 (a + 24) = b.slotPtr auth.val)
    (hTok22 : accKey s0 (b.slotPtr token.val) = splToken2022ProgId)
    (hExec : mirrorExecTransferChecked (b.slotPtr token.val) a amount decimals signersPtr sA = .ok () sPost) :
    MirrorTransferPrep (token := token) b src dst mint auth a signersPtr amount hCpi s0 sA sPost :=
  mirrorExecTransferChecked_prep_slots (src := src) (dst := dst) (mint := mint) (auth := auth)
    b (nd token) (fun i _ => nd i) hHand0 hAH hAC hAPriv hASp hALo hAHi hAbvA
    hA0 hA1 hA2 hA3 hTok22 hExec

private theorem alloc_store4_ptrs
    {n : UInt64} {v0 v1 v2 v3 : UInt64} {s0 t : SvmState} {k : Ptr → SolanaM Unit}
    (hAlign : (n + 7 &&& 18446744073709551608) = n) (hn : 32 ≤ n.toNat)
    (hLo : n.toNat ≤ s0.stackSp.toNat) (hHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : (stackAlloc n >>= fun a => storeU64 a 0 v0 >>= fun _ => storeU64 a 8 v1 >>= fun _ =>
      storeU64 a 16 v2 >>= fun _ => storeU64 a 24 v3 >>= fun _ => k a) s0 = .ok () t) :
    ∃ a sA0, a.toNat + n.toNat = s0.stackSp.toNat ∧ a.toNat ≤ STACK_MEM_HI.toNat ∧
      sA0.cpiHandler = s0.cpiHandler ∧ sA0.callerProgramId = s0.callerProgramId ∧
      sA0.callerSlotPrivileges = s0.callerSlotPrivileges ∧
      sA0.callerSlotOrigDataLens = s0.callerSlotOrigDataLens ∧ sA0.stackSp = a ∧
      (∀ x, ¬ inSpanNat a 32 x → sA0.mem x = s0.mem x) ∧
      sA0.readU64 a = v0 ∧ sA0.readU64 (a + 8) = v1 ∧
      sA0.readU64 (a + 16) = v2 ∧ sA0.readU64 (a + 24) = v3 ∧ k a sA0 = .ok () t := by
  have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  simp only [bind_ok_iff] at run
  obtain ⟨a, s1, hAlloc, _, s2, hW0, _, s3, hW1, _, s4, hW2, _, sA0, hW3, hK⟩ := run
  obtain ⟨_, hAHi, hs1⟩ := stackAlloc_ok (n := n) hAlign hLo hAlloc
  have hsA0 : sA0 = writePubkey s1 a ⟨v0, v1, v2, v3⟩ := by
    rw [storeU64_ok_elim hW3, storeU64_ok_elim hW2, storeU64_ok_elim hW1, storeU64_ok_elim hW0, u64_add_0]
    rfl
  subst hsA0
  have hS4 := store4_u64_spec (a := a) (v0 := v0) (v1 := v1) (v2 := v2) (v3 := v3) (s := s1) (by omega)
  exact ⟨a, _, by omega, by omega, hs1 ▸ rfl, hs1 ▸ rfl, hs1 ▸ rfl, hs1 ▸ rfl, hs1 ▸ rfl,
    fun x hx => hs1 ▸ hS4.2.2.2.2 x hx, hS4.1, hS4.2.1, hS4.2.2.1, hS4.2.2.2.1, hK⟩

theorem unsigned_prep_sA (b : TxSlotBundle c metas signers ix pid count) {src dst mint auth : Fin count}
    {amount : UInt64} {dec : UInt8} {s0 t : SvmState}
    (hSpLo : 376 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : CPI.tokenTransferChecked (b.slotPtr token.val) (b.slotPtr src.val) (b.slotPtr mint.val)
      (b.slotPtr dst.val) (b.slotPtr auth.val) amount dec s0 = .ok () t) :
    ∃ a sA, a.toNat + 32 = s0.stackSp.toNat ∧ 344 ≤ a.toNat ∧ a.toNat ≤ STACK_MEM_HI.toNat ∧
      sA.cpiHandler = s0.cpiHandler ∧ sA.callerProgramId = s0.callerProgramId ∧
      sA.callerSlotPrivileges = s0.callerSlotPrivileges ∧ sA.stackSp = a ∧
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sA.mem x = s0.mem x) ∧
      sA.readU64 a = b.slotPtr src.val ∧ sA.readU64 (a + 8) = b.slotPtr mint.val ∧
      sA.readU64 (a + 16) = b.slotPtr dst.val ∧ sA.readU64 (a + 24) = b.slotPtr auth.val ∧
      mirrorExecTransferChecked (b.slotPtr token.val) a amount dec 0 sA = .ok () t := by
  have : (32 : UInt64).toNat = 32 := rfl
  obtain ⟨a, sA, hSpEq, hAHi, hH, hC, hP, -, hSp, hOut, r0, r1, r2, r3, hExec⟩ :=
    alloc_store4_ptrs (n := 32) (by decide) (by decide) (by omega) hSpHi run
  exact ⟨a, sA, hSpEq, by omega, hAHi, hH, hC, hP, hSp, stack_preserves_above_accLo (by omega) hOut,
    r0, r1, r2, r3, hExec⟩
private theorem pda3_stores_lens {k : SolanaM Unit} {sbuf keySeedPtr : Ptr} {tagU32 : UInt32} {bump : UInt8}
    {s sPost : SvmState} (hNW : sbuf.toNat + 72 ≤ 2 ^ 64)
    (hOk : (storeU32 sbuf 0 tagU32 >>= fun _ => storeU8 sbuf 4 bump >>= fun _ =>
      storeU64 (sbuf + 8) 0 sbuf >>= fun _ => storeU64 (sbuf + 8) 8 4 >>= fun _ =>
      storeU64 (sbuf + 8) 16 keySeedPtr >>= fun _ => storeU64 (sbuf + 8) 24 32 >>= fun _ =>
      storeU64 (sbuf + 8) 32 (sbuf + 4) >>= fun _ => storeU64 (sbuf + 8) 40 1 >>= fun _ =>
      storeU64 (sbuf + 56) 0 (sbuf + 8) >>= fun _ => storeU64 (sbuf + 56) 8 3 >>= fun _ => k) s = .ok () sPost) :
    ∃ s', s'.stackSp = s.stackSp ∧ s'.cpiHandler = s.cpiHandler ∧ s'.callerProgramId = s.callerProgramId ∧
      s'.callerSlotPrivileges = s.callerSlotPrivileges ∧ s'.callerSlotOrigDataLens = s.callerSlotOrigDataLens ∧
      Pda3BufAt s' sbuf tagU32 keySeedPtr bump ∧
      (∀ x : UInt64, ¬ inSpanNat sbuf 72 x → s'.mem x = s.mem x) ∧ k s' = .ok () sPost := by
  obtain ⟨s', hSp, hH, hC, -, -, hP, hBuf, hOut, hk⟩ := pda3_stores_bind_ok (k := pure ()) hNW rfl
  cases hk
  exact ⟨_, hSp, hH, hC, hP, rfl, hBuf, hOut, hOk⟩

theorem signed_prep_sA (b : TxSlotBundle c metas signers ix pid count) {src dst mint auth : Fin count}
    {amount : UInt64} {dec : UInt8} {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8} {s0 t : SvmState}
    (hSpLo : 449 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : CPI.tokenTransferCheckedSigned (b.slotPtr token.val) (b.slotPtr src.val) (b.slotPtr mint.val)
      (b.slotPtr dst.val) (b.slotPtr auth.val) amount dec tagU32 keySeedPtr bump s0 = .ok () t) :
    ∃ a sA, a.toNat + 104 = s0.stackSp.toNat ∧ 344 ≤ a.toNat ∧ a.toNat ≤ STACK_MEM_HI.toNat ∧
      sA.cpiHandler = s0.cpiHandler ∧ sA.callerProgramId = s0.callerProgramId ∧
      sA.callerSlotPrivileges = s0.callerSlotPrivileges ∧
      sA.callerSlotOrigDataLens = s0.callerSlotOrigDataLens ∧ sA.stackSp = a ∧
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sA.mem x = s0.mem x) ∧
      sA.readU64 a = b.slotPtr src.val ∧ sA.readU64 (a + 8) = b.slotPtr mint.val ∧
      sA.readU64 (a + 16) = b.slotPtr dst.val ∧ sA.readU64 (a + 24) = b.slotPtr auth.val ∧
      Pda3BufAt sA (a + 32) tagU32 keySeedPtr bump ∧
      mirrorExecTransferChecked (b.slotPtr token.val) a amount dec (a + 32 + 56) sA = .ok () t := by
  have : (104 : UInt64).toNat = 104 := rfl
  have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  unfold CPI.tokenTransferCheckedSigned at run
  obtain ⟨a, sA0, hSpEq, hAHi, hH0, hC0, hP0, hL0, hSp0, hOut0, r0, r1, r2, r3, run⟩ :=
    alloc_store4_ptrs (n := 104) (by decide) (by decide) (by omega) hSpHi run
  have ha32 := ptr_add (b := a) 32 32 (by omega)
  rw [show a + 40 = a + 32 + 8 from (u64_add_assoc a 32 8).symm,
    show a + 88 = a + 32 + 56 from (u64_add_assoc a 32 56).symm] at run
  obtain ⟨sA, hASp, hAH, hAC, hAPriv, hALens, hPdaBuf, hPdaOut, hExec⟩ := pda3_stores_lens (by omega) run
  have hEq (off : UInt64) (ho : off.toNat ≤ 24) : sA.readU64 (a + off) = sA0.readU64 (a + off) :=
    have := u64_add_toNat_noWrap (a := a) (b := off) (by omega)
    have : (8 : UInt64).toNat = 8 := rfl
    readU64_eq_of_memEqRange (by omega) fun x hx =>
      hPdaOut x fun hin => Nat.not_lt_of_le (ha32 ▸ hin.1) (Nat.lt_of_lt_of_le hx.2 (by omega))
  exact ⟨a, sA, hSpEq, by omega, hAHi, hAH.trans hH0, hAC.trans hC0, hAPriv.trans hP0, hALens.trans hL0,
    hASp.trans hSp0, stack_preserves_above_accLo (p := a) (n := 104) (by omega) (fun x hx =>
      (hPdaOut x fun hin => hx ⟨Nat.le_trans (by omega) hin.1, Nat.lt_of_lt_of_le hin.2 (by omega)⟩).trans
        (hOut0 x fun hin => hx ⟨hin.1, Nat.lt_of_lt_of_le hin.2 (by omega)⟩)),
    (u64_add_0 a ▸ hEq 0 (by decide)).trans r0, (hEq 8 (by decide)).trans r1,
    (hEq 16 (by decide)).trans r2, (hEq 24 (by decide)).trans r3, hPdaBuf, hExec⟩
/-- Agave permits a Token-2022 CPI to credit a foreign account, but not drain it. -/
def ForeignFunds (b : TxSlotBundle c metas signers ix pid count) (t : SvmState) : Prop :=
  ∀ i : Fin count, (b.acct i).owner ≠ splToken2022ProgId → (b.acct i).lamports ≠ 0 →
    t.readU64 (b.slotPtr i.val + ABI.accLamportsOffset) ≠ 0

theorem ForeignFunds.live {b : TxSlotBundle c metas signers ix pid count} {t post : SvmState}
    (funds : ForeignFunds b t) (funded : ExistingFunded c metas)
    (i : Fin count) (owner : (b.acct i).owner ≠ splToken2022ProgId)
    {n : Nat} {b' : TxSlotBundle c metas signers ix pid n} {dirty : List Nat}
    (tail : MemStackOr t post (b'.inDirtyDataSlots dirty)) {j : Fin n} (nd : b'.nonDup j = true)
    (idx : j.val = i.val := by rfl) :
    metaIsWritable metas (b.key i) = true → ∀ a, c.accts (b.key i) = some a →
      post.readU64 (b.slotPtr i.val + ABI.accLamportsOffset) ≠ 0 := by
  intro hw a ha
  have kept := (AccountHeaderTactic.AllHeadersPreserved.of_memStackOr_data tail j nd).lamports_eq
  rw [idx] at kept
  have eq : b.acct i = a := AgaveAuto.acctOrEmpty_eq_of_lookup ha
  exact fun zero => funds i owner (eq ▸ funded _ hw _ ha) (kept.trans zero)

private theorem writable_info {mem : UInt64 → UInt8} {inv : CpiInvocation} {s : SvmState} {u v slot : Ptr}
    (wr : cpiMetaAllowsWrite mem inv (tcInfo s u slot) = true) :
    cpiMetaAllowsWrite mem inv (tcInfo s v slot) = true := by
  cases h : inv.callerSlotPrivileges (slot + ABI.accLamportsOffset)
  · cases k : inv.callerSlotPrivileges (AccountView.keyPtr slot)
    all_goals simpa only [cpiMetaAllowsWrite, cpiCallerPrivileges, tcInfo, h, k] using wr
  · simpa only [cpiMetaAllowsWrite, cpiCallerPrivileges, tcInfo, h] using wr

/-- The lamport window applies the full eight-byte credit, in either writeback mode. -/
private theorem credit_word {s t : SvmState} {m : UInt64 → UInt8} {inv : CpiInvocation} {w : CpiAccountInfo}
    (post : ∀ x, t.mem x = if cpiAddrWritable s.mem m inv x (cpiModeOf s inv) then m x else s.mem x)
    (active : w ∈ cpiActiveInfos s.mem inv) (wr : cpiMetaAllowsWrite s.mem inv w = true)
    (bound : w.lamportsPtr.toNat + 8 < 2 ^ 64)
    (credit : (memReadU64 s.mem w.lamportsPtr).toNat ≤ (memReadU64 m w.lamportsPtr).toNat) :
    s.readU64 w.lamportsPtr ≤ t.readU64 w.lamportsPtr := by
  have gain := UInt64.le_iff_toNat_le.mpr credit
  rw [← memReadU64_eq_readU64 s]
  refine UInt64.le_trans gain (UInt64.le_of_eq ?_)
  rw [memReadU64_eq_readU64 { mem := m }]
  refine readU64_eq_of_memEqRange (by omega) ?_
  intro x hx
  have off : x - w.lamportsPtr < 8 := by
    apply UInt64.lt_iff_toNat_lt.mpr
    rw [u64_sub_toNat_noWrap hx.1]
    exact Nat.sub_lt_left_of_lt_add hx.1 hx.2
  have hit : cpiAddrWritable s.mem m inv x (cpiModeOf s inv) = true := by
    refine List.any_eq_true.mpr ⟨w, active, ?_⟩
    simp [cpiAccountWritable, cpiWriteWindowOf, wr, CpiWriteWindow.contains, gain, off]
  exact ((post x).trans (ite_eq_left hit)).symm

section
variable {b : TxSlotBundle c metas signers ix pid count} {src dst mint auth : Fin count}
  {a signersPtr : Ptr} {amount : UInt64} {s0 sA sPost : SvmState}
  (p : MirrorTransferPrep (token := token) b src dst mint auth a signersPtr amount hCpi s0 sA sPost)
  (nd : ∀ i, b.nonDup i = true) {dirty : List (Fin count)}
  (pre : MemStackOr b.sPre s0 (TxCommitFrame.dirtyData b dirty))

/-- Each decoded account info carries the length stored in its descriptor.
Derive the readback from the decoding equation, keeping the record constructor unchanged. -/
theorem MirrorTransferPrep.hInfoDataLen :
    ∀ info ∈ p.inv.infos, memReadU64 p.sPrep.mem (info.infoPtr + 16) = info.dataLen := by
  have readback : ∀ n ptr, ∀ info ∈ decodeCpiInfos p.sPrep.mem ptr n,
      memReadU64 p.sPrep.mem (info.infoPtr + 16) = info.dataLen := by
    intro n
    induction n with
    | zero =>
      intro _ _ h
      cases h
    | succ n ih =>
      intro ptr info h
      simp only [decodeCpiInfos, List.mem_cons] at h
      rcases h with rfl | tail
      · rfl
      · exact ih (ptr + 56) info tail
  rw [p.hInvEq]
  exact readback _ _

include nd pre
private theorem MirrorTransferPrep.keyOf (i : Fin count) :
    readPubkey p.sPrep (AccountView.keyPtr (b.slotPtr i.val)) = b.key i := by
  obtain ⟨hLo, hHi, hKey, -⟩ := SlotPtrFacts.of b (nd i)
  exact (readPubkey_of_accMem (by omega) (by omega) p.hPrepAbv).trans
    (b.slot_hdr_info_of_unchanged (nd i) (b.hdr_unchanged_of_inDirtyDataSlots pre (nd i))).1
theorem MirrorTransferPrep.keyInj {i j : Fin count}
    (h : memEq32 p.sPrep.mem (AccountView.keyPtr (b.slotPtr i.val))
    (AccountView.keyPtr (b.slotPtr j.val)) = true) : i = j :=
  Classical.byContradiction fun ne => b.key_ne ne (nd i) (nd j)
    ((p.keyOf nd pre i).symm.trans (((memEq32_iff_readPubkey p.sPrep _ _).mp h).trans (p.keyOf nd pre j)))
omit nd pre in
theorem MirrorTransferPrep.infoCases {w : CpiAccountInfo} (hw : w ∈ p.inv.infos) :
    ∃ (k : Fin count) (o : UInt64), o.toNat + 56 ≤ 344 ∧ w = tcInfo sA (p.buf + o) (b.slotPtr k.val) := by
  rw [p.hInvInfos] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  exact hw.elim (fun h => ⟨src, 104, by decide, h⟩) (fun h => h.elim (fun h => ⟨mint, 160, by decide, h⟩)
    (fun h => h.elim (fun h => ⟨dst, 216, by decide, h⟩) (fun h => ⟨auth, 272, by decide, h⟩)))
/-- A meta-writable staged slot is CPI-active: the first staged info carrying its key is an info of the same
    slot, so duplicate infos of one account never hide it from the callee's write windows. -/
theorem MirrorTransferPrep.activeOf {i : Fin count} {off : UInt64}
    (member : tcInfo sA (p.buf + off) (b.slotPtr i.val) ∈ p.inv.infos)
    (wr : cpiMetaAllowsWrite p.sPrep.mem p.inv (tcInfo sA (p.buf + off) (b.slotPtr i.val)) = true) :
    ∃ o' : UInt64, tcInfo sA (p.buf + o') (b.slotPtr i.val) ∈ cpiActiveInfos p.sPrep.mem p.inv := by
  have hSome : (p.inv.infos.find? fun j =>
      memEq32 p.sPrep.mem j.keyPtr (AccountView.keyPtr (b.slotPtr i.val))).isSome = true :=
    List.find?_isSome.mpr ⟨_, member, memEq32_self _ _⟩
  obtain ⟨first, hF⟩ := Option.isSome_iff_exists.mp hSome
  have hk := List.find?_some hF
  obtain ⟨k, o', -, rfl⟩ := p.infoCases (List.mem_of_find?_eq_some hF)
  obtain rfl : k = i := p.keyInj nd pre (i := k) (j := i) hk
  exact ⟨o', mem_cpiActiveInfos_of_writable_find? _ _ _ p.hPrivOk wr hF⟩
private theorem MirrorTransferPrep.wrtSlot {k : Fin count} {ip : Ptr}
    (hW : cpiMetaAllowsWrite p.sPrep.mem p.inv (tcInfo sA ip (b.slotPtr k.val)) = true) : k = src ∨ k = dst := by
  unfold cpiMetaAllowsWrite at hW
  rw [p.hMetas] at hW
  split at hW
  · cases hW
  · simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.true_and, Bool.false_and, Bool.false_or,
      Bool.or_eq_true] at hW
    exact hW.imp (p.keyInj nd pre) (p.keyInj nd pre)
theorem MirrorTransferPrep.keep (hAbvA : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sA.mem x = s0.mem x)
    (hPol : CpiPolicyAgave pid hCpi) (hNe22 : pid ≠ splToken2022ProgId) {x : Ptr} (hx : ACC_MEM_LO.toNat ≤ x.toNat)
    (hN : ∀ k : Fin count, k = src ∨ k = dst →
      (∃ o, tcInfo sA (p.buf + o) (b.slotPtr k.val) ∈ p.inv.infos ∧
        cpiMetaAllowsWrite p.sPrep.mem p.inv (tcInfo sA (p.buf + o) (b.slotPtr k.val)) = true) →
      ¬ inSlotFull (b.slotPtr k.val) (b.acct k).data.size x ∨
      (memEq32 p.sPrep.mem (AccountView.ownerPtr (b.slotPtr k.val)) p.inv.progKeyPtr = false ∧
        ¬ inSpan (b.slotPtr k.val + ABI.accLamportsOffset) 8 x)) : sPost.mem x = s0.mem x := by
  obtain ⟨hFr, -, -⟩ := hPol.2 p.sPrep.mem p.proposedMem p.inv
    (fun h => absurd (p.hProgKey22.symm.trans ((isSplTokenV1Inv_iff_readPubkey p.sPrep p.inv).mp h)) (by decide))
    (fun h => absurd (p.hProgKey22.symm.trans ((isSystemProgInv_iff_readPubkey p.sPrep p.inv).mp h)) (by decide))
    (fun h => hNe22 (((isProgInv_iff_readPubkey pid p.sPrep p.inv).mp h).symm.trans p.hProgKey22)) p.hHandCall
  have hQ : ∀ w ∈ p.inv.infos, cpiMetaAllowsWrite p.sPrep.mem p.inv w = true →
      (memEq32 p.sPrep.mem w.ownerPtr p.inv.progKeyPtr = true →
        ¬ inSpanNat w.dataPtr (w.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat) x ∧
        ¬ inSpan (w.infoPtr + 16) 8 x ∧ ¬ inSpan (w.lamportsPtr + 8) 8 x ∧ ¬ inSpan w.ownerPtr 32 x) ∧
      ¬ inSpan w.lamportsPtr 8 x := fun w hw hW => by
    obtain ⟨k, o, ho, rfl⟩ := p.infoCases hw
    obtain ⟨hLo, hHi, _, hOwn, hLam, hLamE, hLenP, hData, -⟩ := SlotPtrFacts.of b (nd k)
    dsimp only [TxSlotBundle.dataPtr] at hData
    have hBuf := p.hBufNW
    have : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat ∧ (8 : UInt64).toNat = 8 ∧ (16 : UInt64).toNat = 16 ∧
        (32 : UInt64).toNat = 32 ∧ MAX_PERMITTED_DATA_INCREASE.toNat = 10240 ∧
        ABI.maxPermittedDataIncrease.toNat = 10240 := by decide
    have := u64_add_toNat_noWrap (a := p.buf) (b := o) (by omega)
    have := u64_add_toNat_noWrap (a := p.buf + o) (b := 16) (by omega)
    have hLen : (sA.readU64 (b.slotPtr k.val + ABI.accDataLenOffset)).toNat = (b.acct k).data.size := by
      rw [readU64_eq_of_memEqRange (by omega) fun y hy => hAbvA y (Nat.le_trans hLo (Nat.le_trans (by omega) hy.1)),
        (b.slot_hdr_info_of_unchanged (nd k) (b.hdr_unchanged_of_inDirtyDataSlots pre (nd k))).2.2.1,
        UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    rcases hN k (p.wrtSlot nd pre hW) ⟨o, hw, hW⟩ with nf | ⟨hO, hL⟩
    · refine ⟨fun _ => ⟨fun h => nf ?_, fun h => ?_, fun h => nf ?_, fun h => nf ?_⟩, fun h => nf ?_⟩
      all_goals
        simp only [inSlotFull, inSpanNat, inSpan] at h ⊢
        omega
    · exact ⟨fun h => absurd (hO.symm.trans h) Bool.false_ne_true, hL⟩
  rw [p.hMemPost x, hFr x (fun w hw hW hO => ((hQ w hw hW).1 hO).1) (fun w hw hW => (hQ w hw hW).2)
    (fun w hw hW hO => ⟨((hQ w hw hW).1 hO).2.1, ((hQ w hw hW).1 hO).2.2.1⟩)
    (fun w hw hW hO _ => ((hQ w hw hW).1 hO).2.2.2), ite_self]
  exact p.hPrepAbv x hx
private theorem MirrorTransferPrep.credit
    (hAbvA : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sA.mem x = s0.mem x)
    (hPol : CpiPolicyAgave pid hCpi) (hNe22 : pid ≠ splToken2022ProgId) {i : Fin count} {o : Ptr}
    (member : tcInfo sA (p.buf + o) (b.slotPtr i.val) ∈ p.inv.infos)
    (wr : cpiMetaAllowsWrite p.sPrep.mem p.inv (tcInfo sA (p.buf + o) (b.slotPtr i.val)) = true)
    (owner : memEq32 p.sPrep.mem (AccountView.ownerPtr (b.slotPtr i.val)) p.inv.progKeyPtr = false) :
    (memReadU64 p.sPrep.mem (b.slotPtr i.val + ABI.accLamportsOffset)).toNat ≤
      (memReadU64 p.proposedMem (b.slotPtr i.val + ABI.accLamportsOffset)).toNat := by
  obtain ⟨lo, hi, _, _, lam, -⟩ := SlotPtrFacts.of b (nd i)
  have : (8 : UInt64).toNat = 8 := rfl
  have guard := (hPol.2 p.sPrep.mem p.proposedMem p.inv
    (fun h => absurd (p.hProgKey22.symm.trans ((isSplTokenV1Inv_iff_readPubkey p.sPrep p.inv).mp h)) (by decide))
    (fun h => absurd (p.hProgKey22.symm.trans ((isSystemProgInv_iff_readPubkey p.sPrep p.inv).mp h)) (by decide))
    (fun h => hNe22 (((isProgInv_iff_readPubkey pid p.sPrep p.inv).mp h).symm.trans p.hProgKey22))
    p.hHandCall).2.1 _ member wr owner
  refine guard ?_ ?_ ?_
  · intro w hw _ owned k hk
    obtain ⟨j, joff, fit, rfl⟩ := p.infoCases hw
    have ne : i ≠ j := fun eq => Bool.false_ne_true (owner.symm.trans (eq ▸ owned))
    obtain ⟨jl, jh, _, jo, jlam, je, jlen, jd, -⟩ := SlotPtrFacts.of b (nd j)
    have len : (sA.readU64 (b.slotPtr j.val + ABI.accDataLenOffset)).toNat = (b.acct j).data.size := by
      rw [readU64_eq_of_memEqRange (by omega) fun y hy =>
        hAbvA y (Nat.le_trans jl (Nat.le_trans (by omega) hy.1)),
        (b.slot_hdr_info_of_unchanged (nd j) (b.hdr_unchanged_of_inDirtyDataSlots pre (nd j))).2.2.1,
        UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have above := p.hBufNW
    have tag : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat ∧ (16 : UInt64).toNat = 16 ∧ (32 : UInt64).toNat = 32 ∧
        MAX_PERMITTED_DATA_INCREASE.toNat = 10240 ∧ ABI.maxPermittedDataIncrease.toNat = 10240 := by decide
    have := u64_add_toNat_noWrap (a := p.buf) (b := joff) (by omega)
    have := u64_add_toNat_noWrap (a := p.buf + joff) (b := 16) (by omega)
    have := u64_add_ofNat_toNat_noWrap (a := b.slotPtr i.val + ABI.accLamportsOffset) (k := k) (by omega)
    refine ⟨?_, ?_, ?_, fun _ => ?_⟩
    all_goals dsimp only [tcInfo, inSpanNat, inSpan, TxSlotBundle.dataPtr] at jd ⊢
    all_goals rcases TxCommitFrame.slotDisjoint ne (nd i) (nd j) with sep | sep
    all_goals omega
  · intro w hw _ dif k hk
    obtain ⟨j, _, _, rfl⟩ := p.infoCases hw
    have ne : i ≠ j := fun eq => dif (eq ▸ rfl)
    have := (SlotPtrFacts.of b (nd j)).lamEq
    have := u64_add_ofNat_toNat_noWrap (a := b.slotPtr i.val + ABI.accLamportsOffset) (k := k) (by omega)
    dsimp only [tcInfo, inSpan]
    rcases TxCommitFrame.slotDisjoint ne (nd i) (nd j) with sep | sep
    all_goals omega
  · intro w hw _ eq
    obtain ⟨j, _, _, rfl⟩ := p.infoCases hw
    by_cases ne : i = j
    · subst j
      exact owner
    have := (SlotPtrFacts.of b (nd j)).lamEq
    have same := congrArg UInt64.toNat eq
    dsimp only [tcInfo] at same
    rcases TxCommitFrame.slotDisjoint ne (nd i) (nd j) with sep | sep
    all_goals omega

private theorem MirrorTransferPrep.balance
    (hAbvA : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sA.mem x = s0.mem x)
    (hPol : CpiPolicyAgave pid hCpi) (hNe22 : pid ≠ splToken2022ProgId) {i : Fin count} {o : Ptr}
    (member : tcInfo sA (p.buf + o) (b.slotPtr i.val) ∈ p.inv.infos)
    (wr : cpiMetaAllowsWrite p.sPrep.mem p.inv (tcInfo sA (p.buf + o) (b.slotPtr i.val)) = true)
    (owner : memEq32 p.sPrep.mem (AccountView.ownerPtr (b.slotPtr i.val)) p.inv.progKeyPtr = false)
    (below : (b.slotPtr i.val + ABI.accLamportsOffset).toNat + 8 < 2 ^ 64) :
    p.sPrep.readU64 (b.slotPtr i.val + ABI.accLamportsOffset) ≤
      sPost.readU64 (b.slotPtr i.val + ABI.accLamportsOffset) := by
  obtain ⟨idx, active⟩ := p.activeOf nd pre (i := i) (off := o) member wr
  have w := writable_info (mem := p.sPrep.mem) (inv := p.inv) (s := sA) (slot := b.slotPtr i.val)
    (u := p.buf + o) (v := p.buf + idx) wr
  have keep := p.credit nd pre hAbvA hPol hNe22 (i := i) (o := o) member wr owner
  have step := credit_word (s := p.sPrep) (t := sPost) (inv := p.inv) (m := p.proposedMem)
    (w := tcInfo sA (p.buf + idx) (b.slotPtr i.val)) p.hMemPost active w
  dsimp only [tcInfo] at step
  exact step below keep

include p in
theorem MirrorTransferPrep.foreign
    (hAbvA : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sA.mem x = s0.mem x)
    (hPol : CpiPolicyAgave pid hCpi) (hNe22 : pid ≠ splToken2022ProgId) :
    ForeignFunds b sPost := by
  intro i foreign live
  let addr := b.slotPtr i.val + ABI.accLamportsOffset
  obtain ⟨lo, hi, _, own, lam, -⟩ := SlotPtrFacts.of b (nd i)
  have : (8 : UInt64).toNat = 8 ∧ (88 : UInt64).toNat = 88 := ⟨rfl, rfl⟩
  have addrNat : addr.toNat = (b.slotPtr i.val).toNat + 72 := lam
  have below : addr.toNat + 8 < 2 ^ 64 := by
    unfold addr
    omega
  have hdr := b.hdr_unchanged_of_inDirtyDataSlots pre (nd i)
  have keep : s0.readU64 addr = (b.acct i).lamports := by
    refine Eq.trans (readU64_eq_of_memEqRange (by omega) ?_) (b.slot_info (nd i)).2.2.2.2.2.1
    rintro x ⟨xl, xh⟩
    exact (hdr x ⟨by omega, by omega⟩).symm
  by_cases writable : ∃ o, tcInfo sA (p.buf + o) (b.slotPtr i.val) ∈ p.inv.infos ∧
      cpiMetaAllowsWrite p.sPrep.mem p.inv (tcInfo sA (p.buf + o) (b.slotPtr i.val)) = true
  case neg =>
    suffices eq : sPost.readU64 (b.slotPtr i.val + ABI.accLamportsOffset) = (b.acct i).lamports from
      fun zero => live (eq.symm.trans zero)
    refine Eq.trans (readU64_eq_of_memEqRange (by omega) ?_) keep
    rintro x ⟨xl, xh⟩
    refine p.keep nd pre hAbvA hPol hNe22 (by omega) fun k _ wr => ?_
    by_cases same : i = k
    · exact (writable (same ▸ wr)).elim
    · refine .inl fun ⟨kl, kh⟩ => ?_
      rcases TxCommitFrame.slotDisjoint same (nd i) (nd k) with sep | sep
      all_goals omega
  obtain ⟨o, member, wr⟩ := writable
  have owner : memEq32 p.sPrep.mem (AccountView.ownerPtr (b.slotPtr i.val)) p.inv.progKeyPtr = false := by
    have same := readPubkey_of_accMem (p := AccountView.ownerPtr (b.slotPtr i.val)) (by omega) (by omega) p.hPrepAbv
    rw [Bool.eq_false_iff, Ne, memEq32_iff_readPubkey p.sPrep, same, p.hProgKey22]
    exact fun eq => foreign ((b.slot_hdr_info_of_unchanged (nd i) hdr).2.1.symm.trans eq)
  have preLam : p.sPrep.readU64 addr = (b.acct i).lamports :=
    Eq.trans (readU64_eq_of_memEqRange (by omega) fun x hx => p.hPrepAbv x
      (Nat.le_trans (by omega) hx.1)) keep
  refine Ne.symm (UInt64.ne_of_lt ?_)
  have pos : 0 < (b.acct i).lamports := UInt64.lt_of_le_of_ne UInt64.zero_le (Ne.symm live)
  refine UInt64.lt_of_lt_of_le (show 0 < p.sPrep.readU64 addr from preLam ▸ pos)
    (p.balance nd pre hAbvA hPol hNe22 member wr owner below)

end


end LeanSVM.Verify.Token2022Transfer
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.Token2022Transfer."
