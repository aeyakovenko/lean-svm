import LeanSVM.Verify.CpiInvokeAuto
import LeanSVM.Verify.Hygiene

/-! General committed-mode CPI readback and preservation lemmas for downstream protocol proofs:
    writable-address, resolution, `u64` readback, frame preservation outside account spans (including
    read-only metas), the standard CPI write footprint, and exact lamport conservation. -/

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem)

namespace LeanSVM.Verify.CpiCommitted

/-- Committed mode copies every byte of a writable account's original data window, whatever its owner. -/
theorem committed_addr_writable {mem prop : Ptr → UInt8} {inv : CpiInvocation} {info : CpiAccountInfo}
    {x : Ptr} (hMem : info ∈ inv.infos) (hWrt : cpiMetaAllowsWrite mem inv info = true)
    (hLenMax : info.dataLen ≤ MAX_ACCOUNT_DATA_LEN) (hIn : x - info.dataPtr < info.dataLen) :
    cpiAddrWritable mem prop inv x .committed = true := by
  have nw : info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_right (UInt64.le_iff_toNat_le.mp hLenMax) _) (by decide)
  unfold cpiAddrWritable
  refine List.any_eq_true.mpr ⟨info, hMem, ?_⟩
  have hCapGe : info.dataLen ≤ cpiCappedDataLen info.dataLen (memReadU64 prop (info.infoPtr + 16)) := by
    unfold cpiCappedDataLen
    split
    · rename_i hgt
      split
      · exact UInt64.le_of_lt hgt
      · refine UInt64.le_iff_toNat_le.mpr ?_
        rw [u64_add_toNat_noWrap nw]
        omega
    · exact UInt64.le_refl _
  have hLe : info.dataLen ≤ cpiWritebackDataLen info.dataLen (memReadU64 prop (info.infoPtr + 16)) := by
    unfold cpiWritebackDataLen
    split
    · exact hCapGe
    · exact hLenMax
  unfold cpiAccountWritable cpiWriteWindowOf
  have hc : (CpiWritebackMode.committed == CpiWritebackMode.committed) = true := rfl
  simp [hWrt, CpiWriteWindow.contains, hc, UInt64.lt_of_lt_of_le hIn hLe]

/-- Every `CpiAccountInfo` in the marshalled info list is the expected info of one of the views. -/
theorem infoMember {s : SvmState} {info : CpiAccountInfo} (p : Ptr) (views : List AccountView)
    (bound : p.toNat + 56 * views.length ≤ STACK_MEM_HI.toNat)
    (member : info ∈ expectedCpiInfosList s p views) :
    ∃ a ∈ views, info = expectedCpiInfo s info.infoPtr a ∧ info.infoPtr.toNat + 24 ≤ STACK_MEM_HI.toNat := by
  induction views generalizing p with
  | nil => contradiction
  | cons a rest ih =>
    simp only [List.length_cons, Nat.mul_succ] at bound
    have limit : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    have h56 : (56 : UInt64).toNat = 56 := rfl
    rcases List.mem_cons.mp member with rfl | tail
    · exact ⟨a, List.mem_cons_self, rfl, by
        dsimp only [expectedCpiInfo]
        omega⟩
    · have addr : (p + 56).toNat = p.toNat + 56 := u64_add_toNat_noWrap (by omega)
      obtain ⟨b, hb, fields⟩ := ih (p + 56) (by omega) tail
      exact ⟨b, List.mem_cons_of_mem _ hb, fields⟩

/-- Every view of a key-distinct slot list resolves to its own `expectedCpiInfo`. -/
theorem resolve_mem {s : SvmState} (views : List AccountView) (p : Ptr)
    (nodup : (views.map (accKey s)).Nodup) {a : AccountView} (ha : a ∈ views) :
    ∃ q, resolveKey (cpiInfoKey s.mem) (expectedCpiInfosList s p views) (accKey s a) =
      some (expectedCpiInfo s q a) := by
  induction views generalizing p with
  | nil => cases ha
  | cons b rest ih =>
    rw [List.map_cons, List.nodup_cons] at nodup
    rcases List.mem_cons.mp ha with rfl | tl
    · refine ⟨p, ?_⟩
      have hb : @BEq.beq Pubkey instBEqOfDecidableEq (cpiInfoKey s.mem (expectedCpiInfo s p a))
          (accKey s a) = true := @beq_self_eq_true Pubkey instBEqOfDecidableEq _ _
      unfold resolveKey expectedCpiInfosList List.find?
      rw [hb]
    · obtain ⟨q, hq⟩ := ih (p + 56) nodup.2 tl
      refine ⟨q, ?_⟩
      have hb : @BEq.beq Pubkey instBEqOfDecidableEq (cpiInfoKey s.mem (expectedCpiInfo s p b))
          (accKey s a) = false := @beq_false_of_ne Pubkey instBEqOfDecidableEq _ _ _
        (fun h => nodup.1 (List.mem_map.mpr ⟨a, tl, h.symm⟩))
      unfold resolveKey at hq ⊢
      unfold expectedCpiInfosList List.find?
      rw [hb]
      exact hq

/-- Committed post-call `UInt64` on a resolved writable view (any owner) equals the callee's proposal. -/
theorem committed_view_u64 {s u t : SvmState} {call : CpiCallArgs} {program b : AccountView}
    {ix : LeanSVM.ByteSlice} {entries : List MetaEntry} {views : List AccountView} {reserve i : Nat}
    {w sg : UInt8} {infoPtr off : Ptr}
    (spec : CpiForwardSpec s u t call program ix entries views reserve)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (wb : AccWindow b) (windows : ∀ v ∈ views, AccWindow v)
    (idx : (expectedCpiMetasList entries)[i]? = some (expectedCpiMeta b w sg))
    (found : resolveKey (cpiInfoKey s.mem) (expectedCpiInfosList s call.infosPtr views) (accKey s b) =
      some (expectedCpiInfo s infoPtr b))
    (wnz : w ≠ 0) (com : cpiModeOf u (call.inv u) = .committed)
    (lenMax : s.readU64 (b + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN)
    (fit : off.toNat + 8 ≤ (s.readU64 (b + ABI.accDataLenOffset)).toNat) :
    t.readU64 (b.dataPtr + off) = memReadU64 (proposal call u) (b.dataPtr + off) := by
  have idxDec : (decodeCpiMetas u.mem (call.inv u).metasPtr (call.inv u).metasLen.toNat)[i]? =
      some (expectedCpiMeta b w sg) := by rw [spec.wire.metas, idx]
  obtain ⟨info, hFound, rights⟩ := resolveMeta spec.ok.privileges idxDec
  have lk := spec.wire.lookup_window hi wb windows idx
  rw [found, hFound] at lk
  obtain rfl := Option.some.inj lk
  have byteEq : ∀ k : UInt64, k.toNat < 8 →
      t.mem (b.dataPtr + off + k) = proposal call u (b.dataPtr + off + k) := fun k hk => by
    rw [spec.ok.writeback (b.dataPtr + off + k)]
    have hAdd : cpiAddrWritable u.mem (proposal call u) (call.inv u) (b.dataPtr + off + k)
        (cpiModeOf u (call.inv u)) = true := by
      rw [com]
      have hl : (expectedCpiInfo s infoPtr b).dataLen = s.readU64 (b + ABI.accDataLenOffset) := rfl
      have hd : (expectedCpiInfo s infoPtr b).dataPtr = b.dataPtr := rfl
      have lm : (expectedCpiInfo s infoPtr b).dataLen ≤ MAX_ACCOUNT_DATA_LEN := by
        rw [hl]
        exact lenMax
      refine committed_addr_writable rights.member (rights.writeAllowed (bne_iff_ne.mpr wnz)) lm ?_
      have hSub : b.dataPtr + off + k - b.dataPtr = off + k := by
        apply UInt64.toBitVec_inj.mp
        rw [UInt64.toBitVec_sub, UInt64.toBitVec_add, UInt64.toBitVec_add,
          BitVec.add_assoc, BitVec.add_comm b.dataPtr.toBitVec, BitVec.add_sub_cancel]
        exact UInt64.toBitVec_add.symm
      have hOk : off.toNat + k.toNat < (s.readU64 (b + ABI.accDataLenOffset)).toNat := by omega
      have hNW : off.toNat + k.toNat < 2 ^ 64 :=
        Nat.lt_trans hOk (UInt64.toNat_lt _)
      rw [hd, hSub, hl, UInt64.lt_iff_toNat_lt, u64_add_toNat_noWrap hNW]
      exact hOk
    simp only [hAdd, ite_true]
  have b0 := byteEq 0 (by decide)
  rw [UInt64.add_zero] at b0
  have b1 := byteEq 1 (by decide)
  have b2 := byteEq 2 (by decide)
  have b3 := byteEq 3 (by decide)
  have b4 := byteEq 4 (by decide)
  have b5 : t.mem (b.dataPtr + off + 4 + 1) = proposal call u (b.dataPtr + off + 4 + 1) := by
    rw [UInt64.add_assoc]
    exact byteEq 5 (by decide)
  have b6 : t.mem (b.dataPtr + off + 4 + 2) = proposal call u (b.dataPtr + off + 4 + 2) := by
    rw [UInt64.add_assoc]
    exact byteEq 6 (by decide)
  have b7 : t.mem (b.dataPtr + off + 4 + 3) = proposal call u (b.dataPtr + off + 4 + 3) := by
    rw [UInt64.add_assoc]
    exact byteEq 7 (by decide)
  simp only [SvmState.readU64, memReadU64, SvmState.readU32, memReadU32,
    b0, b1, b2, b3, b4, b5, b6, b7]

/-- Committed post-call `UInt64` of a writable meta's account data equals the callee proposal, resolving the
    marshalled `CpiAccountInfo` from the views (`Nodup` keys) and discharging the header windows. -/
theorem read64
    {s u t : SvmState} {L : CpiBufLayout} {program b : AccountView}
    {ix : LeanSVM.ByteSlice} {reserve i : Nat} {w sg : UInt8} {off : Ptr}
    (spec : CpiForwardSpec s u t L.call program ix L.entries L.views reserve)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (mems : ∀ a ∈ L.views, inAccMem a 88)
    (nd : (L.views.map (accKey s)).Nodup)
    (hb : b ∈ L.views)
    (idx : (expectedCpiMetasList L.entries)[i]? = some (expectedCpiMeta b w sg))
    (wnz : w ≠ 0)
    (com : cpiModeOf u (L.call.inv u) = .committed)
    (lenMax : s.readU64 (b + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN)
    (fit : off.toNat + 8 ≤ (s.readU64 (b + ABI.accDataLenOffset)).toNat) :
    t.readU64 (b.dataPtr + off) = memReadU64 (proposal L.call u) (b.dataPtr + off) := by
  obtain ⟨q, found⟩ := resolve_mem L.views L.call.infosPtr nd hb
  exact committed_view_u64 spec hi (AccWindow.of_inAccMem88 (mems b hb))
    (fun v hv => AccWindow.of_inAccMem88 (mems v hv)) idx found wnz com lenMax fit

/-- `CpiInvokeSpec.preserve_account_span` where a view may also be excluded because its CPI meta is
    read-only. -/
theorem preserve_span_meta {s u t : SvmState} {call : CpiCallArgs} {program : AccountView}
    {ix : LeanSVM.ByteSlice} {entries : List MetaEntry} {views : List AccountView} {k : Nat} {p len : Ptr}
    (wire : CpiInvokeSpec s u call program ix entries views)
    (frame : AccountFrameAuto.StepFrame (writableByte call u) k s t)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (pHi : STACK_MEM_HI.toNat ≤ p.toNat) (mems : ∀ a ∈ views, inAccMem a 88)
    (disj : ∀ a ∈ views,
      (∀ ip, cpiMetaAllowsWrite u.mem (call.inv u) (expectedCpiInfo s ip a) = false) ∨
      SplTokenSpecs.accCallerWritable s a = false ∨
      (a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat +
          MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 ∧
        (p.toNat + len.toNat ≤ a.toNat ∨
          a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat +
            MAX_PERMITTED_DATA_INCREASE.toNat ≤ p.toNat))) :
    AccMemUnchanged s t p len := by
  apply wire.preserve frame (Nat.le_trans hi pHi)
  intro info hmem x hx
  obtain ⟨a, ha, hEq, hip⟩ := infoMember call.infosPtr views wire.infosEnd hmem
  rw [hEq]
  have hxHi : STACK_MEM_HI.toNat ≤ x.toNat := by
    unfold inSpan at hx
    omega
  have wa := AccWindow.of_inAccMem (mems a ha)
  rcases disj a ha with mro | ro | ⟨bLim, side⟩
  · unfold cpiAccountWritable cpiWriteWindowOf
    simp [mro]
  · refine cpiAccountWritable_false_of_disjoint hip hxHi wa (cpiModeOf u (call.inv u)) (Or.inl ?_)
    have hCpiPriv := SplTokenSpecs.cpiCallerPrivileges_eq_accCaller_hi (s0 := s) (sPrep := u)
      (acc := a) (info := expectedCpiInfo s info.infoPtr a) rfl rfl wa.1
      (by omega) fun y hy => wire.above y (Nat.le_trans hi hy)
    change (cpiCallerPrivileges u.callerSlotPrivileges u.mem (expectedCpiInfo s info.infoPtr a)).2 = false
    rw [wire.privileges, hCpiPriv, ro]
  · refine cpiAccountWritable_false_of_disjoint hip hxHi wa (cpiModeOf u (call.inv u)) (Or.inr ?_)
    rcases side with hBelow | hAbove
    · unfold inSpan at hx
      exact AccWindow.disjoint_below (mems a ha) (Nat.lt_of_lt_of_le (by omega) hBelow) bLim _
    · unfold inSpan at hx
      exact AccWindow.disjoint_above (mems a ha) bLim (Nat.le_trans hAbove (by omega)) _

/-- A view whose key matches no writable meta entry is never granted write access by the decoded CPI metas.
    Generalizes the per-protocol read-only pool-PDA lemmas to an arbitrary metadata list. -/
theorem readonly_meta_preserved {s u : SvmState} {call : CpiCallArgs} {program : AccountView}
    {ix : LeanSVM.ByteSlice} {entries : List MetaEntry} {views : List AccountView}
    (wire : CpiInvokeSpec s u call program ix entries views)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (p : AccountView) (wp : AccWindow p)
    (entWin : ∀ e ∈ entries, e.2.1 ≠ 0 → AccWindow e.1)
    (ro : ∀ e ∈ entries, e.2.1 ≠ 0 → accKey s e.1 ≠ accKey s p) (ip : Ptr) :
    cpiMetaAllowsWrite u.mem (call.inv u) (expectedCpiInfo s ip p) = false := by
  have key : ∀ a, AccWindow a → accKey u a = accKey s a := fun a ⟨lo, nw⟩ => by
    have addr : a.keyPtr.toNat = a.toNat + 8 := u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
    exact readPubkey_eq_of_memEqRange (by omega) fun x hx =>
      wire.above x (Nat.le_trans hi (Nat.le_trans lo (Nat.le_trans (Nat.le_add_right _ 8) (addr ▸ hx.1))))
  unfold cpiMetaAllowsWrite
  split
  · rfl
  · rw [wire.metas]
    cases hany : (expectedCpiMetasList entries).any
        (fun m => m.isWritable && memEq32 u.mem (expectedCpiInfo s ip p).keyPtr m.pubkeyPtr)
    · rfl
    · obtain ⟨m, hm, hmw⟩ := List.any_eq_true.mp hany
      have exact_meta : ∀ es : List MetaEntry, m ∈ expectedCpiMetasList es →
          ∃ e ∈ es, m = expectedCpiMeta e.1 e.2.1 e.2.2 := by
        intro es
        induction es with
        | nil =>
          intro h
          cases h
        | cons e rest ih =>
          intro h
          rcases List.mem_cons.mp h with rfl | tl
          · exact ⟨e, List.mem_cons_self, rfl⟩
          · obtain ⟨e', he', eq⟩ := ih tl
            exact ⟨e', List.mem_cons_of_mem _ he', eq⟩
      obtain ⟨e, he, rfl⟩ := exact_meta entries hm
      obtain ⟨hw, hk⟩ := Bool.and_eq_true_iff.mp hmw
      have wnz : e.2.1 ≠ 0 := by
        intro z
        simp [expectedCpiMeta, z] at hw
      have eq := (memEq32_iff_memReadPubkey ..).mp hk
      exact absurd (by
        rw [← key p wp, ← key e.1 (entWin e he wnz)]
        exact eq.symm) (ro e he wnz)

/-- Standard CPI account write footprint: header, data window, and the `MAX_PERMITTED_DATA_INCREASE` tail. -/
def CpiFoot (s : SvmState) (accs : List AccountView) (x : Ptr) : Prop :=
  ∃ a ∈ accs, a.toNat ≤ x.toNat ∧
    x.toNat < a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat +
      MAX_PERMITTED_DATA_INCREASE.toNat

/-- A CPI leaves every address above the stack outside the account footprints untouched. -/
theorem preserve_outside_cpiFoot {s u t : SvmState} {call : CpiCallArgs} {program : AccountView}
    {ix : LeanSVM.ByteSlice} {entries : List MetaEntry} {views : List AccountView} {k : Nat} {x : Ptr}
    (wire : CpiInvokeSpec s u call program ix entries views)
    (frame : AccountFrameAuto.StepFrame (writableByte call u) k s t)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (xHi : STACK_MEM_HI.toNat ≤ x.toNat)
    (mems : ∀ a ∈ views, inAccMem a 88)
    (nowrap : ∀ a ∈ views, a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat +
      MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64)
    (out : ¬ CpiFoot s views x) : t.mem x = s.mem x := by
  have un : AccMemUnchanged s t x 1 := by
    refine preserve_span_meta wire frame hi xHi mems fun a ha => ?_
    refine Or.inr (Or.inr ⟨nowrap a ha, ?_⟩)
    have h1 : (1 : UInt64).toNat = 1 := rfl
    by_cases lt : x.toNat < a.toNat
    · exact Or.inl (by omega)
    · refine Or.inr (Nat.le_of_not_lt fun h => out ⟨a, ha, by omega, by omega⟩)
  exact (un x ⟨Nat.le_refl _, by
    have : (1 : UInt64).toNat = 1 := rfl
    omega⟩).symm

/-- Exact `Nat` conservation of a wrapping `UInt64` debit/credit pair with sufficient funds and room. -/
theorem transferNat {src dst src' dst' amount : UInt64}
    (debit : src' = src - amount) (credit : dst' = dst + amount)
    (funds : amount.toNat ≤ src.toNat) (room : dst.toNat + amount.toNat < 2 ^ 64) :
    src'.toNat + amount.toNat = src.toNat ∧
    dst'.toNat = dst.toNat + amount.toNat ∧
    src'.toNat + dst'.toNat = src.toNat + dst.toNat := by
  have d : src'.toNat = src.toNat - amount.toNat := by
    rw [debit]
    exact u64_sub_toNat_noWrap funds
  have c : dst'.toNat = dst.toNat + amount.toNat := by
    rw [credit]
    exact u64_add_toNat_noWrap room
  omega

end LeanSVM.Verify.CpiCommitted

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.CpiCommitted."
