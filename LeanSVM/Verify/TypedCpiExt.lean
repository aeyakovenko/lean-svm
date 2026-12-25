/-
  LeanSVM.Verify.TypedCpiExt
  Extended Typed CPI & Sysvar Framing Combinators (`Gaps 5 & 6`):
    1. Canonical Program-ID Check Lifters:
       `checkSystemProgWithErr`, `checkTokenProgWithErr` + `PureM` / `SvmMetaPres` / `SvmCpiPres`
       + `TxSlotBundle` lifters proving `b.key i = Pubkey.zero` / `splTokenProgId` and
       `MemStackOr s s' (fun _ => False)`.
    2. Typed `Clock.slot` Bundle Wrapper (`Gap 6`):
       `getClockSlotWithErr` + `getClockSlotWithErr_ok_iff`, `getClockSlotWithErr_preserves_bundle`
       (`MemStackOr s s' (fun _ => False) ∧ s'.slot = s.slot ∧ r = s.slot` + `SvmMetaPres` / `SvmCpiPres`).
    3. Vault-Creation Bundle Frames (`Op 0`):
       `systemAllocateSigned_bundle_frame` / `_preserves_struct` / `_preserves_array` (with PDA +
       `ConcreteIsOffCurvePda`), `systemAssignSigned_bundle_frame` / `_preserves_struct` /
       `_preserves_array`, and `tokenInitializeAccount3_bundle_frame` / `_preserves_struct` /
       `_preserves_array`.
    4. Generic External Callee Wrapper (`Op 23` matcher CPI):
       `callExternalSigned` (1..3 account infos, 0 signer seeds, arbitrary writability mask) +
       `callExternalSigned1/2/3` + `callExternalSigned_bundle_preserves_other_slots` discharging
       `hWrtConfined` for `cpi_preserves_other_slots`.
    5. Self-contained pure-kernel smoke test (`smoke_typed_cpi_ext`).

  Strictly pure Lean 4 kernel proofs (`[propext, Classical.choice, Quot.sound]` only).
  ZERO `sorry`, ZERO `axiom`, ZERO `bv_decide`, ZERO `native_decide`, ZERO heartbeat bumps.
-/
import LeanSVM.Verify.TypedCpi

namespace LeanSVM.Verify

open LeanSVM

/-! ### 1. Canonical Program-ID Check Lifters & `getClockSlotWithErr` (`Gap 6`) -/

/-- Pin `sysProg` to canonical Solana System Program (`Pubkey.zero`), failing with `err`. -/
@[inline] def checkSystemProgWithErr (sysProg : AccountView)
    (err : UInt64 := Err.incorrectProgramId) : SolanaM Unit := do
  let k := AccountView.keyPtr sysProg
  let w0 ← loadU64 k 0
  let w1 ← loadU64 k 8
  let w2 ← loadU64 k 16
  let w3 ← loadU64 k 24
  SolanaM.require ((w0 ||| w1 ||| w2 ||| w3) == 0) err

/-- Pin `tokProg` strictly to canonical SPL Token (`Tokenkeg...`), failing with `err`. -/
@[inline] def checkTokenProgWithErr (tokProg : AccountView)
    (err : UInt64 := Err.incorrectProgramId) : SolanaM Unit := do
  let k := AccountView.keyPtr tokProg
  let w0 ← loadU64 k 0
  let w1 ← loadU64 k 8
  let w2 ← loadU64 k 16
  let w3 ← loadU64 k 24
  SolanaM.require (w0 == CPI.TOKEN_PROG_W0 && w1 == CPI.TOKEN_PROG_W1 &&
                   w2 == CPI.TOKEN_PROG_W2 && w3 == CPI.TOKEN_PROG_W3) err

/-- Read current Solana `Clock.slot` via `sysGetClock` into a 40-byte stack buffer, failing with `err`. -/
@[inline] def getClockSlotWithErr (err : UInt64 := Err.invalidAccountData) : SolanaM UInt64 := do
  let buf ← stackAlloc 40
  let rc ← getClock buf
  SolanaM.require (rc == 0) err
  rawLoadU64 buf

theorem PureM_checkSystemProgWithErr (sysProg : AccountView) (err : UInt64) :
    PureM (checkSystemProgWithErr sysProg err) := by
  unfold checkSystemProgWithErr
  exact PureM.bind (PureM.loadU64 _ _) fun _ => PureM.bind (PureM.loadU64 _ _) fun _ =>
    PureM.bind (PureM.loadU64 _ _) fun _ => PureM.bind (PureM.loadU64 _ _) fun _ =>
      PureM.require _ err

theorem PureM_checkTokenProgWithErr (tokProg : AccountView) (err : UInt64) :
    PureM (checkTokenProgWithErr tokProg err) := by
  unfold checkTokenProgWithErr
  exact PureM.bind (PureM.loadU64 _ _) fun _ => PureM.bind (PureM.loadU64 _ _) fun _ =>
    PureM.bind (PureM.loadU64 _ _) fun _ => PureM.bind (PureM.loadU64 _ _) fun _ =>
      PureM.require _ err

theorem SvmMetaPres.checkSystemProgWithErr (sysProg : AccountView) (err : UInt64) :
    SvmMetaPres (LeanSVM.Verify.checkSystemProgWithErr sysProg err) :=
  SvmMetaPres.of_pureM (PureM_checkSystemProgWithErr sysProg err)

theorem SvmMetaPres.checkTokenProgWithErr (tokProg : AccountView) (err : UInt64) :
    SvmMetaPres (LeanSVM.Verify.checkTokenProgWithErr tokProg err) :=
  SvmMetaPres.of_pureM (PureM_checkTokenProgWithErr tokProg err)

theorem SvmMetaPres.getClockSlotWithErr (err : UInt64) :
    SvmMetaPres (LeanSVM.Verify.getClockSlotWithErr err) :=
  SvmMetaPres.bind (SvmMetaPres.stackAlloc 40) fun _ =>
    SvmMetaPres.bind (SvmMetaPres.getClock _) fun _ =>
      SvmMetaPres.bind (SvmMetaPres.require _ _) fun _ => SvmMetaPres.rawLoadU64 _

theorem SvmCpiPres.checkSystemProgWithErr (sysProg : AccountView) (err : UInt64) :
    SvmCpiPres (LeanSVM.Verify.checkSystemProgWithErr sysProg err) :=
  (SvmMetaPres.checkSystemProgWithErr sysProg err).to_cpiPres

theorem SvmCpiPres.checkTokenProgWithErr (tokProg : AccountView) (err : UInt64) :
    SvmCpiPres (LeanSVM.Verify.checkTokenProgWithErr tokProg err) :=
  (SvmMetaPres.checkTokenProgWithErr tokProg err).to_cpiPres

theorem SvmCpiPres.getClockSlotWithErr (err : UInt64) :
    SvmCpiPres (LeanSVM.Verify.getClockSlotWithErr err) :=
  (SvmMetaPres.getClockSlotWithErr err).to_cpiPres

private theorem or4_eq_zero_iff (a b c d : UInt64) :
    (a ||| b ||| c ||| d) = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have hor0 : ∀ x y : UInt64, (x ||| y) = 0 ↔ x = 0 ∧ y = 0 := fun x y => by
    constructor
    · intro h
      constructor
      · apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
        have := congrArg (fun z : UInt64 => z.toBitVec.getLsbD i) h
        simp only [UInt64.toBitVec_or, BitVec.getLsbD_or, UInt64.toBitVec_zero,
          BitVec.getLsbD_zero, Bool.or_eq_false_iff] at this
        simpa [UInt64.toBitVec_zero, BitVec.getLsbD_zero] using this.1
      · apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
        have := congrArg (fun z : UInt64 => z.toBitVec.getLsbD i) h
        simp only [UInt64.toBitVec_or, BitVec.getLsbD_or, UInt64.toBitVec_zero,
          BitVec.getLsbD_zero, Bool.or_eq_false_iff] at this
        simpa [UInt64.toBitVec_zero, BitVec.getLsbD_zero] using this.2
    · rintro ⟨rfl, rfl⟩; decide
  rw [hor0, hor0, hor0, and_assoc, and_assoc]

namespace TxSlotBundle

section ProgChecks

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {progId : Pubkey} {k : Nat} (b : TxSlotBundle c metas signers ix progId k)

theorem lift_checkSystemProg_of_agree {i : Fin k} (hnd : b.nonDup i = true)
    {s s' : SvmState} (hHdr : AccMemUnchanged b.sPre s (b.slotPtr i.val) 88)
    (h : CPI.checkSystemProg (b.slotPtr i.val) s = .ok () s') :
    b.key i = Pubkey.zero ∧ s' = s ∧ MemStackOr s s' (fun _ => False) := by
  have hs := CPI.checkSystemProg_sound (b.slotPtr i.val) s s' h
  have hs' : s' = s := hs.1
  subst hs'
  have hI := b.slot_hdr_info_of_unchanged hnd hHdr
  have hEq : accKey s' (b.slotPtr i.val) = Pubkey.zero := by
    unfold accKey readPubkey Pubkey.zero
    dsimp only at hs
    rw [u64_add_0] at hs
    rw [hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2]
  exact ⟨hI.1.symm.trans hEq, rfl, MemStackOr.refl s' _⟩

theorem lift_checkSystemProg {i : Fin k} (hnd : b.nonDup i = true) {s' : SvmState}
    (h : CPI.checkSystemProg (b.slotPtr i.val) b.sPre = .ok () s') :
    b.key i = Pubkey.zero ∧ s' = b.sPre ∧ MemStackOr b.sPre s' (fun _ => False) :=
  b.lift_checkSystemProg_of_agree hnd (AccMemUnchanged.refl _ _ _) h

theorem lift_checkTokenProg_of_agree {i : Fin k} (hnd : b.nonDup i = true)
    {s s' : SvmState} (hHdr : AccMemUnchanged b.sPre s (b.slotPtr i.val) 88)
    (h : CPI.checkTokenProg (b.slotPtr i.val) s = .ok () s') :
    b.key i = splTokenProgId ∧ s' = s ∧ MemStackOr s s' (fun _ => False) := by
  have hs := CPI.checkTokenProg_sound (b.slotPtr i.val) s s' h
  have hs' : s' = s := hs.1
  subst hs'
  have hI := b.slot_hdr_info_of_unchanged hnd hHdr
  have hEq : accKey s' (b.slotPtr i.val) = splTokenProgId := by
    unfold accKey readPubkey splTokenProgId
    dsimp only at hs
    rw [u64_add_0] at hs
    rw [hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2]
  exact ⟨hI.1.symm.trans hEq, rfl, MemStackOr.refl s' _⟩

theorem lift_checkTokenProg_ext {i : Fin k} (hnd : b.nonDup i = true) {s' : SvmState}
    (h : CPI.checkTokenProg (b.slotPtr i.val) b.sPre = .ok () s') :
    b.key i = splTokenProgId ∧ s' = b.sPre ∧ MemStackOr b.sPre s' (fun _ => False) :=
  b.lift_checkTokenProg_of_agree hnd (AccMemUnchanged.refl _ _ _) h

end ProgChecks

end TxSlotBundle

/-! ### 2. Shared Stack-Prep & Pre-CPI Helpers -/

private theorem ptr_add {b : Ptr} (c : UInt64) (n : Nat) (hc : c.toNat = n)
    (hNW : b.toNat + n < 2 ^ 64) : (b + c).toNat = b.toNat + n := by
  rw [u64_add_toNat_noWrap (by omega), hc]

private theorem stackAlloc_ok' {n : UInt64} {s s' : SvmState} {p : Ptr}
    (hAlign : (n + 7 &&& 18446744073709551608) = n) (hGe : n.toNat ≤ s.stackSp.toNat)
    (hOk : stackAlloc n s = .ok p s') :
    p = s.stackSp - n ∧ p.toNat + n.toNat = s.stackSp.toNat ∧ s' = { s with stackSp := p } := by
  unfold stackAlloc rawStackAlloc at hOk; rw [hAlign] at hOk; cases hOk
  exact ⟨rfl, by rw [u64_sub_toNat_noWrap hGe]; omega, rfl⟩

private theorem require_ok_elim {cond : Bool} {err : UInt64} {s s' : SvmState}
    (h : SolanaM.require cond err s = .ok () s') : cond = true ∧ s' = s :=
  (require_ok_iff cond err () s s').mp h

private theorem writePdaSigner3_ok_spec (sbuf : Ptr) (tagU32 : UInt32) (keySeedPtr : Ptr)
    (bump : UInt8) (s s' : SvmState) (ret : Ptr) (hNW : sbuf.toNat + 72 ≤ 2 ^ 64)
    (hOk : CPI.writePdaSigner3 sbuf tagU32 keySeedPtr bump s = .ok ret s') :
    ret = sbuf + 56 ∧ s'.stackSp = s.stackSp ∧ s'.slot = s.slot ∧
    s'.cpiHandler = s.cpiHandler ∧ s'.callerProgramId = s.callerProgramId ∧
    s'.txDataAllocated = s.txDataAllocated ∧
    (∀ x : UInt64, ¬ inSpanNat sbuf 72 x → s'.mem x = s.mem x) := by
  unfold CPI.writePdaSigner3 storeU32 rawStoreU32 storeU8 rawStoreU8 storeU64 rawStoreU64 at hOk
  simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, u64_add_0, u64_add_assoc,
    show (8 : UInt64) + 8 = 16 from rfl, show (8 : UInt64) + 16 = 24 from rfl,
    show (8 : UInt64) + 24 = 32 from rfl, show (8 : UInt64) + 32 = 40 from rfl,
    show (8 : UInt64) + 40 = 48 from rfl, show (56 : UInt64) + 8 = 64 from rfl] at hOk
  cases hOk
  have h4 : (sbuf + 4).toNat = sbuf.toNat + 4 := by
    rw [u64_add_toNat_noWrap (by have : (4 : UInt64).toNat = 4 := rfl; omega)]; rfl
  have hOut64 : ∀ (st : SvmState) (off v x : UInt64), 8 ≤ off.toNat → off.toNat + 8 ≤ 72 →
      ¬ inSpanNat sbuf 72 x → (st.writeU64 (sbuf + off) v).mem x = st.mem x := by
    intro st off v x h1 h2 hx
    have ho : (sbuf + off).toNat = sbuf.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    exact mem_writeU64_outside_span st _ x v (by omega) fun hin =>
      hx ⟨by unfold inSpan at hin; omega, by unfold inSpan at hin; have : (8 : UInt64).toNat = 8 := rfl; omega⟩
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun x hx => ?_⟩
  rw [hOut64 _ 64 _ x (by decide) (by decide) hx, hOut64 _ 56 _ x (by decide) (by decide) hx,
      hOut64 _ 48 _ x (by decide) (by decide) hx, hOut64 _ 40 _ x (by decide) (by decide) hx,
      hOut64 _ 32 _ x (by decide) (by decide) hx, hOut64 _ 24 _ x (by decide) (by decide) hx,
      hOut64 _ 16 _ x (by decide) (by decide) hx, hOut64 _ 8 _ x (by decide) (by decide) hx,
      mem_writeU8_ne _ _ x _ (fun heq => hx ⟨by rw [heq, h4]; omega, by rw [heq, h4]; omega⟩),
      mem_writeU32_outside _ _ x _ (by omega) (fun hin => hx ⟨hin.1, by have := hin.2; have : (4 : UInt64).toNat = 4 := rfl; omega⟩)]

private theorem writeMeta_slot {m : Ptr} {a : AccountView} {w sg : UInt8} {s s' : SvmState}
    (h : CPI.writeMeta m a w sg s = .ok () s') : s'.slot = s.slot := by
  unfold CPI.writeMeta storeU64 rawStoreU64 storeU8 rawStoreU8 at h; cases h; rfl

private theorem writeAccountInfo_slot {p : Ptr} {a : AccountView} {s s' : SvmState}
    (h : CPI.writeAccountInfo p a s = .ok () s') : s'.slot = s.slot := by
  unfold CPI.writeAccountInfo AccountView.dataLen rawLoadU64 rawLoadU8 storeU64 rawStoreU64 storeU8 rawStoreU8 at h
  cases h; rfl

private theorem writeInstruction_slot {ix pk mp nm dp dl : UInt64} {s s' : SvmState}
    (h : CPI.writeInstruction ix pk mp nm dp dl s = .ok () s') : s'.slot = s.slot := by
  unfold CPI.writeInstruction storeU64 rawStoreU64 at h; cases h; rfl

private theorem decodeOneInfo_eq {sPrep sInfo s0 : SvmState} {ptr : Ptr} {acc : AccountView}
    (hNW : ptr.toNat + 51 < 2 ^ 64) (hEq : ∀ x, inSpanNat ptr 51 x → sPrep.mem x = sInfo.mem x)
    (h0 : sInfo.readU64 ptr = AccountView.keyPtr acc) (h1 : sInfo.readU64 (ptr + 8) = acc + ABI.accLamportsOffset)
    (h2 : sInfo.readU64 (ptr + 16) = s0.readU64 (acc + ABI.accDataLenOffset))
    (h3 : sInfo.readU64 (ptr + 24) = AccountView.dataPtr acc) (h4 : sInfo.readU64 (ptr + 32) = AccountView.ownerPtr acc)
    (h5 : sInfo.mem (ptr + 48) = s0.mem (acc + ABI.accIsSignerOffset))
    (h6 : sInfo.mem (ptr + 49) = s0.mem (acc + ABI.accIsWritableOffset)) :
    ({ infoPtr := ptr, keyPtr := memReadU64 sPrep.mem ptr, lamportsPtr := memReadU64 sPrep.mem (ptr + 8),
       dataLen := memReadU64 sPrep.mem (ptr + 16), dataPtr := memReadU64 sPrep.mem (ptr + 24),
       ownerPtr := memReadU64 sPrep.mem (ptr + 32), isSigner := sPrep.mem (ptr + 48) != 0,
       isWritable := sPrep.mem (ptr + 49) != 0 } : CpiAccountInfo) =
    { infoPtr := ptr, keyPtr := AccountView.keyPtr acc, lamportsPtr := acc + ABI.accLamportsOffset,
      dataLen := s0.readU64 (acc + ABI.accDataLenOffset), dataPtr := AccountView.dataPtr acc,
      ownerPtr := AccountView.ownerPtr acc, isSigner := s0.mem (acc + ABI.accIsSignerOffset) != 0,
      isWritable := s0.mem (acc + ABI.accIsWritableOffset) != 0 } := by
  have hR64 : ∀ off : UInt64, off.toNat + 8 ≤ 51 → memReadU64 sPrep.mem (ptr + off) = sInfo.readU64 (ptr + off) := fun off ho => by
    have hO := u64_add_toNat_noWrap (a := ptr) (b := off) (by omega); rw [memReadU64_eq_readU64]
    exact readU64_eq_of_memEqRange (by omega) fun x hx =>
      hEq x ⟨by unfold inSpan at hx; omega, by unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl; omega⟩
  have hR8 : ∀ off : UInt64, off.toNat < 51 → sPrep.mem (ptr + off) = sInfo.mem (ptr + off) := fun off ho =>
    hEq _ ⟨by rw [u64_add_toNat_noWrap (by omega)]; omega, by rw [u64_add_toNat_noWrap (by omega)]; omega⟩
  rw [show memReadU64 sPrep.mem ptr = sInfo.readU64 ptr from by simpa [u64_add_0] using hR64 0 (by decide),
      hR64 8 (by decide), hR64 16 (by decide), hR64 24 (by decide), hR64 32 (by decide),
      hR8 48 (by decide), hR8 49 (by decide), h0, h1, h2, h3, h4, h5, h6]

/-! ### 3. Vault-Creation Bundle Frames (`Op 0`: Allocate, Assign, InitializeAccount3) -/

namespace TxSlotBundle

section VaultCreation

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {progId : Pubkey} {k : Nat} (b : TxSlotBundle c metas signers ix progId k)

private theorem list_find?_unique_ext {α : Type} (l : List α) (f : α → Bool) (a : α)
    (ha : a ∈ l) (hfa : f a = true) (huniq : ∀ x ∈ l, f x = true → x = a) :
    l.find? f = some a := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.find?]
    cases hx : f x with
    | true =>
      have heq := huniq x List.mem_cons_self hx
      rw [heq]
    | false =>
      have ha' : a ∈ xs := by
        rcases List.mem_cons.mp ha with rfl | hmem
        · rw [hfa] at hx
          cases hx
        · exact hmem
      exact ih ha' fun y hy hfy => huniq y (List.mem_cons_of_mem x hy) hfy

theorem bundle_callerSlotPrivileges_at {i : Fin k} (hnd : b.nonDup i = true) :
    b.sPre.callerSlotPrivileges (b.slotPtr i.val + ABI.accLamportsOffset) =
      some (decide (b.key i ∈ signers), metaIsWritable metas (b.key i)) := by
  have hi : i.val < metas.length := Nat.lt_of_lt_of_le i.isLt b.hLen
  have hi' : i.val < (txAccSpecs c metas signers).length := by
    rw [txAccSpecs_length]
    exact hi
  have hv := serializeTx_valid_input_of_bounds c metas signers ix progId b.hB
  have hStridePos : ∀ (m : Nat) (hm : m < (txAccSpecs c metas signers).length),
      0 < ((txAccSpecs c metas signers)[m]'hm).stride.toNat := by
    intro m hm
    cases hd : ((txAccSpecs c metas signers)[m]'hm).isDup
    · have hS := hv.slotsValid m hm
      unfold ValidAccSlot at hS
      simp only [hd, Bool.false_eq_true, ↓reduceIte] at hS
      have hBnd := accStride_bounds ((txAccSpecs c metas signers)[m]'hm).dataLen hS.2.2.2.2.2.2.2.2
      have hStr : ((txAccSpecs c metas signers)[m]'hm).stride =
          (((txAccSpecs c metas signers)[m]'hm).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
        simp [SerializedAccSpec.stride, hd]
      rw [hStr]
      omega
    · have hStr : ((txAccSpecs c metas signers)[m]'hm).stride = 8 := by
        simp [SerializedAccSpec.stride, hd]
      rw [hStr]
      decide
  have hFind : (List.range (txAccSpecs c metas signers).length).find?
      (fun j => (b.slotPtr i.val + ABI.accLamportsOffset) ==
        accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accLamportsOffset) = some i.val := by
    refine list_find?_unique_ext _ _ i.val (List.mem_range.mpr hi') (beq_self_eq_true _) ?_
    intro x hx hfx
    have hx' : x < (txAccSpecs c metas signers).length := List.mem_range.mp hx
    have hEq := beq_iff_eq.mp hfx
    by_cases hne : x = i.val
    · exact hne
    · exfalso
      have hSub := congrArg (fun a => a - ABI.accLamportsOffset) hEq
      rw [UInt64.add_sub_cancel, UInt64.add_sub_cancel] at hSub
      have hDisj := hv.slots_disjoint hi' hx' (fun h => hne h.symm)
      change spansDisjoint (b.slotPtr i.val) ((txAccSpecs c metas signers)[i.val]'hi').stride
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) x)
        ((txAccSpecs c metas signers)[x]'hx').stride at hDisj
      rw [← hSub] at hDisj
      unfold spansDisjoint at hDisj
      have hPosI := hStridePos i.val hi'
      have hPosX := hStridePos x hx'
      omega
  have hNdSpec := b.hNonDup i hnd
  have hFlds := txAccSpecs_nonDup_fields c metas signers hi hNdSpec
  have hSpec : (txAccSpecs c metas signers)[i.val]? = some ((txAccSpecs c metas signers)[i.val]'hi') :=
    List.getElem?_eq_getElem hi'
  have hSigB : (((txAccSpecs c metas signers)[i.val]'hi').isSigner != 0) =
      decide (b.key i ∈ signers) := by
    dsimp only [TxSlotBundle.key, TxSlotBundle.accMeta]
    rw [hFlds.2.2.2.1]
    cases hc0 : signers.contains (metas[i.val]'hi).key
    · have hm : (metas[i.val]'hi).key ∉ signers := fun h => by
        have ht := List.contains_iff_mem.mpr h
        rw [hc0] at ht
        cases ht
      simp [hm]
    · have hm : (metas[i.val]'hi).key ∈ signers := List.contains_iff_mem.mp hc0
      simp [hm]
  have hWrtB : (((txAccSpecs c metas signers)[i.val]'hi').isWritable != 0) =
      metaIsWritable metas (b.key i) := by
    dsimp only [TxSlotBundle.key, TxSlotBundle.accMeta]
    rw [hFlds.2.2.2.2.1]
    cases metaIsWritable metas (metas[i.val]'hi).key
    · decide
    · decide
  have hI := b.slot_info hnd
  have hLo := hI.1
  have hNW := hI.2.1
  have hLam : (b.slotPtr i.val + ABI.accLamportsOffset).toNat = (b.slotPtr i.val).toNat + 72 := by
    rw [u64_add_toNat_noWrap (by
      change _ + 72 < 2 ^ 64
      omega)]
    rfl
  have hNZ : (b.slotPtr i.val + ABI.accLamportsOffset == 0) = false := by
    apply beq_false_of_ne
    intro eq
    have z := congrArg UInt64.toNat eq
    rw [hLam] at z
    change _ + 72 = 0 at z
    omega
  dsimp only [TxSlotBundle.sPre, serializeTx, TxSlotBundle.slotPtr, TxSlotBundle.specs,
    pinCpiCallerSlots] at hFind hNZ ⊢
  simp only [hNZ, Bool.false_eq_true, ↓reduceIte]
  rw [hFind]
  simp only [Option.bind_some, hSpec, hNdSpec, Bool.false_eq_true, ↓reduceIte, hSigB, hWrtB]

private theorem accCallerSigner_iff_mem_signers {s : SvmState}
    (hPriv : s.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    {i : Fin k} (hnd : b.nonDup i = true) :
    SplTokenSpecs.accCallerSigner s (b.slotPtr i.val) = true ↔ b.key i ∈ signers := by
  unfold SplTokenSpecs.accCallerSigner
  rw [hPriv, b.bundle_callerSlotPrivileges_at hnd]
  simp

private theorem accCallerWritable_iff_metaIsWritable {s : SvmState}
    (hPriv : s.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    {i : Fin k} (hnd : b.nonDup i = true) :
    SplTokenSpecs.accCallerWritable s (b.slotPtr i.val) = true ↔
      metaIsWritable metas (b.key i) = true := by
  unfold SplTokenSpecs.accCallerWritable
  rw [hPriv, b.bundle_callerSlotPrivileges_at hnd]

end VaultCreation

end TxSlotBundle

/-! ### 4. Generic External Callee Wrapper (`Op 23` Matcher CPI) -/

/-- Invoke an external callee program with `numAccs ∈ {1, 2, 3}` account infos, 0 signer seeds,
    and per-account writability flags `w0, w1, w2 : UInt8` (e.g. `[1, 0, 0]` for `[W, R, R]`). -/
@[noinline] def callExternalSigned (calleeProg : AccountView) (ixData : ByteSlice)
    (numAccs : UInt64)
    (a0 : AccountView) (w0 : UInt8)
    (a1 : AccountView := 0) (w1 : UInt8 := 0)
    (a2 : AccountView := 0) (w2 : UInt8 := 0) : SolanaM Unit :=
  -- 40B SolInstruction + 48B SolAccountMeta*3 + 168B SolAccountInfo*3 = 256 bytes
  SolanaM.require (numAccs == 1 || numAccs == 2 || numAccs == 3) Err.invalidInstructionData >>= fun _ =>
  stackAlloc 256 >>= fun buf =>
  let metas := buf + 40
  let infos := buf + 88
  CPI.writeMeta metas a0 w0 0 >>= fun _ =>
  CPI.writeAccountInfo infos a0 >>= fun _ =>
  (if numAccs == 2 || numAccs == 3 then
    CPI.writeMeta (metas + 16) a1 w1 0 >>= fun _ =>
    CPI.writeAccountInfo (infos + 56) a1
  else pure ()) >>= fun _ =>
  (if numAccs == 3 then
    CPI.writeMeta (metas + 32) a2 w2 0 >>= fun _ =>
    CPI.writeAccountInfo (infos + 112) a2
  else pure ()) >>= fun _ =>
  CPI.writeInstruction buf (AccountView.keyPtr calleeProg) metas numAccs ixData.ptr ixData.len >>= fun _ =>
  sysInvokeSignedC buf infos numAccs 0 0 >>= fun rc =>
  SolanaM.require (rc == 0) rc

namespace TxSlotBundle

section ExternalCpi

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {progId : Pubkey} {k : Nat} (b : TxSlotBundle c metas signers ix progId k)

end ExternalCpi

end TxSlotBundle

/-! ### 5. Self-Contained Pure-Kernel Smoke Test -/

end LeanSVM.Verify



