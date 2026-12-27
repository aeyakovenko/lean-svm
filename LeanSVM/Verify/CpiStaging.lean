import LeanSVM.Verify.CpiInvokeAuto
import LeanSVM.Verify.Hygiene

/-! General straight-line CPI staging lemmas: configuration preservation of the marshalling primitives, the
    PDA signer buffer writer, and the one-opcode-plus-`u64` instruction-data marshalling stage. -/

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem)

namespace LeanSVM.Verify.CpiStaging

/-- Marshalling never touches the baseline snapshot or linked-callee table. -/
def CfgKept (s t : SvmState) : Prop :=
  t.cpiBaselineMem = s.cpiBaselineMem ∧ t.cpiBaselineSlots = s.cpiBaselineSlots ∧
    t.linkedCalleeProgs = s.linkedCalleeProgs

theorem CfgKept.refl (s : SvmState) : CfgKept s s := ⟨rfl, rfl, rfl⟩

theorem CfgKept.trans {s u t : SvmState} (h : CfgKept u t) (g : CfgKept s u) : CfgKept s t :=
  ⟨h.1.trans g.1, h.2.1.trans g.2.1, h.2.2.trans g.2.2⟩

theorem CfgKept.storeU8 {p : Ptr} {off : Ptr} {v : UInt8} {s t : SvmState}
    (run : storeU8 p off v s = .ok () t) : CfgKept s t := by
  cases run
  exact ⟨rfl, rfl, rfl⟩

theorem CfgKept.storeU64 {p : Ptr} {off : Ptr} {v : UInt64} {s t : SvmState}
    (run : storeU64 p off v s = .ok () t) : CfgKept s t := by
  cases run
  exact ⟨rfl, rfl, rfl⟩

theorem CfgKept.writeMetasList (p : Ptr) (es : List MetaEntry) {s t : SvmState}
    (run : writeMetasList p es s = .ok () t) : CfgKept s t := by
  induction es generalizing p s with
  | nil =>
    cases run
    exact ⟨rfl, rfl, rfl⟩
  | cons e es ih =>
    obtain ⟨_, u, head, tail⟩ := (bind_ok_iff ..).mp run
    have hu : CfgKept s u := by
      cases (writeMeta_ok head).2
      exact ⟨rfl, rfl, rfl⟩
    exact (ih _ tail).trans hu

theorem CfgKept.writeInfosList (p : Ptr) (vs : List AccountView) {s t : SvmState}
    (run : writeInfosList p vs s = .ok () t) : CfgKept s t := by
  induction vs generalizing p s with
  | nil =>
    cases run
    exact ⟨rfl, rfl, rfl⟩
  | cons a vs ih =>
    obtain ⟨_, u, head, tail⟩ := (bind_ok_iff ..).mp run
    have hu : CfgKept s u := by
      cases head
      exact ⟨rfl, rfl, rfl⟩
    exact (ih _ tail).trans hu

theorem CfgKept.writeInstruction {ixPtr pk mp nm dp dl : UInt64} {s t : SvmState}
    (run : CPI.writeInstruction ixPtr pk mp nm dp dl s = .ok () t) : CfgKept s t := by
  cases run
  exact ⟨rfl, rfl, rfl⟩

theorem CfgKept.writePdaSigner3 {sbuf : Ptr} {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8}
    {s t : SvmState} {ret : Ptr}
    (run : CPI.writePdaSigner3 sbuf tagU32 keySeedPtr bump s = .ok ret t) : CfgKept s t := by
  simp only [CPI.writePdaSigner3, storeU32, rawStoreU32, Bind.bind, SolanaM.bind, Pure.pure,
    SolanaM.pure] at run
  cases run
  exact ⟨rfl, rfl, rfl⟩

/-- The 3-seed PDA signer writer: return value, scalar frame, written buffer contents, outside-span
    preservation, and configuration preservation, bridged from `SplTokenSpecs.mirrorWritePdaSigner3`. -/
theorem writePdaSigner3_ok_spec (sbuf : Ptr) (tagU32 : UInt32) (keySeedPtr : Ptr) (bump : UInt8)
    (s s' : SvmState) (ret : Ptr) (hNW : sbuf.toNat + 72 ≤ 2 ^ 64)
    (hOk : CPI.writePdaSigner3 sbuf tagU32 keySeedPtr bump s = .ok ret s') :
    ret = sbuf + 56 ∧ s'.stackSp = s.stackSp ∧ s'.cpiHandler = s.cpiHandler ∧
    s'.callerProgramId = s.callerProgramId ∧ s'.txDataAllocated = s.txDataAllocated ∧ s'.slot = s.slot ∧
    SplTokenSpecs.Pda3BufAt s' sbuf tagU32 keySeedPtr bump ∧
    (∀ x : UInt64, ¬ inSpanNat sbuf 72 x → s'.mem x = s.mem x) ∧ CfgKept s s' := by
  have hm : SplTokenSpecs.mirrorWritePdaSigner3 sbuf tagU32 keySeedPtr bump s = .ok ret s' := hOk
  obtain ⟨r, sp, hd, cp, tx, sl, buf, out⟩ :=
    SplTokenSpecs.mirrorWritePdaSigner3_ok_spec sbuf tagU32 keySeedPtr bump s s' ret hNW hm
  exact ⟨r, sp, hd, cp, tx, sl, buf, out, CfgKept.writePdaSigner3 hOk⟩

/-- Stage `[op, amount_le]` instruction data, the metas, the infos and the instruction header into the scratch
    buffer `[buf, buf + reserve)`: the marshalled wire, scratch frame, readiness facts and write frame. -/
theorem stageWord
    {s : SvmState} {reserve buf km ki kd : Ptr} {L : CpiBufLayout}
    (program : AccountView) (op : UInt8) (amount : UInt64)
    (bg : CpiScratchBudget s reserve buf)
    (fit : L.Fits buf s.stackSp)
    (mems : ∀ a ∈ L.views, inAccMem a 88)
    (eWins : ∀ e ∈ L.entries, AccWindow e.1) (plain : PlainWrites s L.entries)
    (ixEq : L.ixPtr = buf) (me : L.metasPtr = buf + km) (ie : L.infosPtr = buf + ki)
    (hx : 40 ≤ kd.toNat)
    (hm : km.toNat + 16 * L.entries.length ≤ kd.toNat)
    (hi : ki.toNat + 56 * L.views.length ≤ kd.toNat)
    (hd : kd.toNat + 9 ≤ reserve.toNat) :
    ∃ s2 sM sI u,
      (storeU8 (buf + kd) 0 op >>= fun _ => storeU64 (buf + kd) 1 amount)
        { s with stackSp := buf } = .ok () s2 ∧
      writeMetasList L.metasPtr L.entries s2 = .ok () sM ∧
      writeInfosList L.infosPtr L.views sM = .ok () sI ∧
      CPI.writeInstruction buf program.keyPtr L.metasPtr
        (UInt64.ofNat L.entries.length) (buf + kd) 9 sI = .ok () u ∧
      CpiInvokeSpec s u L.call program ⟨buf + kd, 9⟩ L.entries L.views ∧
      CpiScratchFrame buf s.stackSp s u ∧
      CfgKept s u ∧
      MetasReady u L.metasPtr L.entries ∧
      InfosReady s u L.infosPtr L.views ∧
      IxHdrReady u buf program.keyPtr L.metasPtr (UInt64.ofNat L.entries.length) (buf + kd) 9 ∧
      BytesReady u (buf + kd) ([op] ++ u64ToLeBytes amount) ∧
      (∀ x, ¬ inSpanNat buf kd.toNat x → u.mem x = s2.mem x) ∧
      ((∀ e ∈ L.entries, e.2.1 ≤ 1 ∧ e.2.2 ≤ 1) → cpiMetaFlagsValid u.mem L.metasPtr L.entries.length = true) := by
  subst ixEq
  have sc0 : CpiScratchFrame L.ixPtr s.stackSp s { s with stackSp := L.ixPtr } :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, rfl⟩
  have wins : ∀ a ∈ L.views, AccWindow a := fun a ha => AccWindow.of_inAccMem88 (mems a ha)
  obtain ⟨s2, hOp, sc2, brIx2, -⟩ := bg.op_u64_seq sc0 kd op amount hd
  have top := fit.stackLimit
  have ends := fit.metasBounds.2
  obtain ⟨sM, hM⟩ := writeMetasList_ok L.entries L.metasPtr s2 (by omega) eWins
    (plain.of_agree eWins fun x hx => sc2.outside x (Or.inr (by omega)))
  obtain ⟨sI, hI⟩ := writeInfosList_ok L.views L.infosPtr sM
  obtain ⟨u, hX⟩ := writeInstruction_ok L.ixPtr program.keyPtr L.metasPtr
    (UInt64.ofNat L.entries.length) (L.ixPtr + kd) 9 sI
  obtain ⟨wire, -, scX, wMem⟩ := bg.marshal_metasFirst_within (L := L) (wAll := kd.toNat) (kM := km)
    (kI := ki) (wM := 16 * L.entries.length) (wI := 56 * L.views.length) program ⟨L.ixPtr + kd, 9⟩ fit
    sc2 wins rfl me ie rfl rfl (by omega) hx hm hi hM hI hX
  have hIx := bg.hi0 (w := 40) (by omega)
  have hdr := IxHdrReady.of_write hIx hX
  have wMem' : ∀ x, ¬ inSpanNat L.ixPtr kd.toNat x → u.mem x = s2.mem x := by
    simpa only [u64_add_0] using wMem
  have metasU := wire.metas
  change decodeCpiMetas u.mem (u.readU64 (L.ixPtr + 8)) (u.readU64 (L.ixPtr + 16)).toNat = _ at metasU
  rw [hdr.2.2.1, hdr.2.2.2.1] at metasU
  have cnt : (UInt64.ofNat L.entries.length).toNat = L.entries.length := by
    have := fit.metasCount
    exact UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt this (by decide))
  have cntV : (UInt64.ofNat L.views.length).toNat = L.views.length := by
    have := fit.viewsCount
    exact UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt this (by decide))
  rw [cnt] at metasU
  have infosU := wire.infos
  change decodeCpiInfos u.mem L.infosPtr (UInt64.ofNat L.views.length).toNat = _ at infosU
  rw [cntV] at infosU
  have hOpCfg : CfgKept { s with stackSp := L.ixPtr } s2 := by
    obtain ⟨_, s1, h1, h2⟩ := (bind_ok_iff ..).mp hOp
    exact (CfgKept.storeU64 h2).trans (CfgKept.storeU8 h1)
  have hXCfg : CfgKept sI u := CfgKept.writeInstruction hX
  have cfg : CfgKept s u :=
    hXCfg.trans ((CfgKept.writeInfosList _ _ hI).trans ((CfgKept.writeMetasList _ _ hM).trans hOpCfg))
  have lim := fit.stackLimit
  have mb := fit.metasBounds.2
  have valid := CpiMarshalForward.marshalLayout_metaFlags (u := u) .metasFirst L program
    ⟨L.ixPtr + kd, 9⟩ fit wins sc2
  have stage : marshalLayout .metasFirst L program ⟨L.ixPtr + kd, 9⟩ s2 = .ok () u := by
    unfold marshalLayout
    simp only [bind_ok_iff]
    exact ⟨(), sM, hM, (), sI, hI, hX⟩
  refine ⟨s2, sM, sI, u, hOp, hM, hI, hX, wire, scX, cfg, ⟨by omega, metasU⟩,
    ⟨wire.infosEnd, infosU⟩, hdr, ?_, wMem', fun flags => valid flags stage⟩
  have off := bg.off_toNat (k := kd) (by omega)
  refine brIx2.preserve (W := inSpanNat L.ixPtr kd.toNat) wMem' fun x hx' => ?_
  unfold inSpanNat at hx' ⊢
  simp only [List.length_append, List.length_singleton] at hx'
  have l8 : (u64ToLeBytes amount).length = 8 := rfl
  omega

/-- A seed writer beyond the staged packet preserves all four slices and the CPI flag checks. -/
theorem afterSeeds {s u t : SvmState} {L : CpiBufLayout} {program : AccountView}
    {p seeds : Ptr} {width : Nat} {payload : List UInt8}
    (before : L.Fits L.ixPtr p) (endData : p.toNat + payload.length ≤ seeds.toNat)
    (frame : memEqOutside t.mem u.mem (inSpanNat seeds width))
    (metas : MetasReady u L.metasPtr L.entries)
    (infos : InfosReady s u L.infosPtr L.views)
    (hdr : IxHdrReady u L.ixPtr program.keyPtr L.metasPtr (UInt64.ofNat L.entries.length) p 9)
    (bytes : BytesReady u p payload)
    (ok : cpiMetaFlagsValid u.mem L.metasPtr L.entries.length = true) :
    MetasReady t L.metasPtr L.entries ∧ InfosReady s t L.infosPtr L.views ∧
      IxHdrReady t L.ixPtr program.keyPtr L.metasPtr (UInt64.ofNat L.entries.length) p 9 ∧
      BytesReady t p payload ∧
      cpiMetaFlagsValid t.mem (L.call.inv t).metasPtr (L.call.inv t).metasLen.toNat = true := by
  have clean {q : Ptr} {n : Nat} (bound : q.toNat + n ≤ seeds.toNat) :
      ∀ x, inSpanNat q n x → ¬inSpanNat seeds width x :=
    fun _ inside overlap => Nat.not_lt.mpr (Nat.le_trans bound overlap.1) inside.2
  have sep : p.toNat ≤ seeds.toNat := by omega
  have outside := clean (Nat.le_trans before.metasBounds.2 sep)
  have final := hdr.preserve frame (clean (Nat.le_trans before.ixBounds.2 sep))
  refine ⟨metas.preserve frame outside, infos.preserve frame (clean (Nat.le_trans before.infosBounds.2 sep)),
    final, bytes.preserve frame (clean endData), ?_⟩
  change cpiMetaFlagsValid t.mem (t.readU64 (L.ixPtr + 8)) (t.readU64 (L.ixPtr + 16)).toNat = true
  have cnt := UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt before.metasCount (by decide))
  rw [final.2.2.1, final.2.2.2.1, cnt]
  exact (ConstructiveAuto.cpiMetaFlagsValid_congr _ _ (Nat.lt_of_le_of_lt metas.1 (by decide))
    (fun x hx => frame x (outside x hx))).trans ok

/-- Forward a signed call with one PDA signer and the accounts in meta order. The packet
    may have arbitrary read-only trailing accounts. The signer seeds and payload are local
    to the calling program. -/
theorem signed_one {s u : SvmState} {buf reserve : Ptr} {L : CpiBufLayout} {program auth : AccountView}
    {ix : ByteSlice} (bg : CpiScratchBudget s reserve buf) (fit : L.Fits buf s.stackSp)
    (sc : CpiScratchFrame buf s.stackSp s u) (wire : CpiInvokeSpec s u L.call program ix L.entries L.views)
    (ptr : (L.call.inv u).metasPtr = L.metasPtr) (count : L.count = 1)
    (signed : cpiSignedBySeeds u.mem u.callerProgramId auth.keyPtr L.groups L.count = true)
    (flags : cpiMetaFlagsValid u.mem (L.call.inv u).metasPtr (L.call.inv u).metasLen.toNat = true)
    (order : L.entries.map Prod.fst = L.views) (mems : ∀ a ∈ L.views, inAccMem a 88)
    (caller : ∀ a ∈ L.views, CallerAccount s a) (distinct : (L.views.map (accKey s)).Nodup)
    (slots : ∀ e ∈ L.entries, AgaveAuto.CallerSlotConsistent s e.1 (e.2.1 != 0))
    (rights : ∀ e ∈ L.entries, (e.2.1 ≠ 0 → SplTokenSpecs.accCallerWritable s e.1 = true) ∧
      (e.2.2 ≠ 0 → e.1 = auth))
    (base : u.cpiBaselineMem = none) (callee : Admitted s u L.call) :
    ∃ t, (do
      let rc ← sysInvokeSignedC L.call.ixPtr L.call.infosPtr L.call.infosLen L.call.seedsPtr L.call.seedsLen
      SolanaM.require (rc == 0) rc) u = .ok () t ∧
      CpiForwardSpec s u t L.call program ix L.entries L.views reserve.toNat := by
  have nz {p : Ptr} (le : buf.toNat ≤ p.toNat) : p ≠ 0 :=
    UInt64.pos_iff_ne_zero.mp (UInt64.lt_iff_toNat_lt.mpr
      (Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mp (UInt64.pos_iff_ne_zero.mpr bg.nz0)) le))
  have member (e : MetaEntry) (he : e ∈ L.entries) : e.1 ∈ L.views :=
    order ▸ List.mem_map_of_mem (f := Prod.fst) he
  have win : ∀ a ∈ L.views, AccWindow a := fun a ha => AccWindow.of_inAccMem88 (mems a ha)
  refine CpiMarshalForward.of_wire_forward (err := id) wire bg.room.2 sc.sp sc.slot sc.txAlloc bg.spBounds
    (nz fit.ixBounds.1) (fun _ => ptr.symm ▸ nz fit.metasBounds.1) (fun _ => nz fit.infosBounds.1)
    (cpiSignerSeedsValid_of_signedOne u.mem _ auth.keyPtr count signed) flags fit.metasCount fit.viewsCount
    (fun e he => win _ (member e he)) win distinct ?_ (fun h => absurd h (by simp [base])) callee caller
  intro e he
  obtain ⟨wr, key⟩ := rights e he
  exact ⟨e.1, member e he, rfl, slots e he, wr, fun h => .inr ((key h).symm ▸ signed)⟩

end LeanSVM.Verify.CpiStaging

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.CpiStaging."
