import LeanSVM.Verify.DslCloseStep
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.DslCloseStepTest

Concrete non-vacuous execution & `commitTx` witnesses for `#141` (`DslCloseStep`):
1. Distinct close (`dest ≠ owner`): `Writes.closeTo` writes `MAGIC_CLOSED` at offset 0 of `target`,
   transfers `target.lamports` to `dest`, zeroes `target.lamports`, preserves `owner`, and
   `commitTx` reaps `target` while crediting `dest` (`700 + 2000 = 2700`).
2. Aliased close (`dest = .dupOf owner`, real serialized dup slot `metas = [owner, target, owner]`):
   `parsePrefixWithDup` resolves `dest` to `owner`'s single non-dup `AccountView`, `closeTo`
   credits `owner` ONCE (`500 + 2000 = 2500`, no double-crediting and no dropped lamports),
   and `commitTx` reaps `target` while committing `owner` with `2500`.
3. Self-close guard (`target == dest`): `closeTo` rejects with `Err.invalidAccountData`.
4. Conditional Vault Op 3 step (`closeToAfter`): closes when `remShares == 0`, no-op when `> 0`.
-/

set_option autoImplicit false

namespace LeanSVM.Verify.DslCloseStepTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.DslCloseSilent LeanSVM.Verify.DslTrailAndMatcher
open LeanSVM.Verify.DslCloseStep

/-! ### Fixtures -/

private def magicClosed : UInt32 := 0x434c4f53
private def progKey : Pubkey := ⟨0x4142, 0x4344, 0x4546, 0x4748⟩
private def ownerKey : Pubkey := ⟨0x1111, 0x2222, 0x3333, 0x4444⟩
private def targetKey : Pubkey := ⟨0x5555, 0x6666, 0x7777, 0x8888⟩
private def destKey : Pubkey := ⟨0x9999, 0xaaaa, 0xbbbb, 0xcccc⟩

private theorem owner_ne_target : ownerKey ≠ targetKey := by decide
private theorem owner_ne_dest : ownerKey ≠ destKey := by decide
private theorem target_ne_dest : targetKey ≠ destKey := by decide

private def demoChain : Chain where
  accts := fun k =>
    if k = ownerKey then some ⟨ownerKey, Pubkey.zero, 500, ByteArray.empty, false⟩
    else if k = targetKey then some ⟨targetKey, progKey, 2000, ByteArray.mk (Array.replicate 16 0), false⟩
    else if k = destKey then some ⟨destKey, Pubkey.zero, 700, ByteArray.empty, false⟩
    else none
  keysConsistent := fun k a h => by
    split at h
    · rename_i h1
      cases h
      exact h1.symm
    · split at h
      · rename_i h2
        cases h
        exact h2.symm
      · split at h
        · rename_i h3
          cases h
          exact h3.symm
        · cases h

private def distinctMetas : List TxAccMeta :=
  [⟨ownerKey, true⟩, ⟨targetKey, true⟩, ⟨destKey, true⟩]

private def dupMetas : List TxAccMeta :=
  [⟨ownerKey, true⟩, ⟨targetKey, true⟩, ⟨ownerKey, true⟩]

private def demoIx : ByteArray := ByteArray.mk #[0x03, 0, 0, 0, 0, 0, 0, 0]

/-! ### Helper: `CloseToGeom` for two distinct non-dup slots on a `ValidSerializedInput` -/

private theorem geom_of_distinct_slots {s : SvmState} {specs : List SerializedAccSpec}
    (hv : ValidSerializedInput s ACC_MEM_LO specs (UInt64.ofNat demoIx.size))
    (iT iD : Nat) (hNe : iT ≠ iD) (hT : iT < specs.length) (hD : iD < specs.length)
    (hStrT : 96 ≤ (specs[iT]'hT).stride.toNat) (hStrD : 96 ≤ (specs[iD]'hD).stride.toNat) :
    CloseToGeom (accPtr ACC_MEM_LO specs iT) (accPtr ACC_MEM_LO specs iD) := by
  have hNW := hv.noWrap
  have hPT := hv.accPtr_toNat (Nat.le_of_lt hT)
  have hPD := hv.accPtr_toNat (Nat.le_of_lt hD)
  have hEndT := accOffsetNat_add_stride_le_total hT
  have hEndD := accOffsetNat_add_stride_le_total hD
  have hDataPtrT : (AccountView.dataPtr (accPtr ACC_MEM_LO specs iT)).toNat =
      (accPtr ACC_MEM_LO specs iT).toNat + 88 := by
    change (accPtr ACC_MEM_LO specs iT + 88).toNat = _
    have h88 : (88 : UInt64).toNat = 88 := rfl
    rw [u64_add_toNat_noWrap (by omega), h88]
  have hLamT : (accPtr ACC_MEM_LO specs iT + ABI.accLamportsOffset).toNat =
      (accPtr ACC_MEM_LO specs iT).toNat + 72 := by
    have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
    rw [u64_add_toNat_noWrap (by omega), h72]
  have hLamD : (accPtr ACC_MEM_LO specs iD + ABI.accLamportsOffset).toNat =
      (accPtr ACC_MEM_LO specs iD).toNat + 72 := by
    have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
    rw [u64_add_toNat_noWrap (by omega), h72]
  have hDisjSlots : accOffsetNat specs iT + (specs[iT]'hT).stride.toNat ≤ accOffsetNat specs iD ∨
      accOffsetNat specs iD + (specs[iD]'hD).stride.toNat ≤ accOffsetNat specs iT := by
    rcases Nat.lt_or_gt_of_ne hNe with hLt | hGt
    · left
      have h1 := accOffsetNat_succ hT
      have h2 := accOffsetNat_mono (accs := specs) (i := iT + 1) (j := iD) (by omega) (Nat.le_of_lt hD)
      omega
    · right
      have h1 := accOffsetNat_succ hD
      have h2 := accOffsetNat_mono (accs := specs) (i := iD + 1) (j := iT) (by omega) (Nat.le_of_lt hT)
      omega
  refine ⟨by omega, by omega, by omega, ?_, by omega, ?_⟩
  · rcases hDisjSlots with hL | hR
    · left
      omega
    · right
      omega
  · rcases hDisjSlots with hL | hR
    · right
      omega
    · left
      omega

private theorem valid_readKey_at {s : SvmState} {specs : List SerializedAccSpec}
    (hv : ValidSerializedInput s ACC_MEM_LO specs (UInt64.ofNat demoIx.size))
    (i : Nat) (hi : i < specs.length) (hNd : (specs[i]'hi).isDup = false) :
    readPubkey s (AccountView.keyPtr (accPtr ACC_MEM_LO specs i)) = (specs[i]'hi).key ∧
    s.readU64 (accPtr ACC_MEM_LO specs i + ABI.accLamportsOffset) = (specs[i]'hi).lamports ∧
    s.readU64 (accPtr ACC_MEM_LO specs i + ABI.accDataLenOffset) = (specs[i]'hi).dataLen := by
  have hS := hv.slotsValid i hi
  simp only [ValidAccSlot, hNd, Bool.false_eq_true, ↓reduceIte] at hS
  exact ⟨hS.2.2.2.2.1, hS.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.1⟩

private theorem dupSpecs_shape :
    let specs := txAccSpecs demoChain dupMetas []
    specs.length = 3 ∧
    (specs[0]'(by decide)).isDup = false ∧
    (specs[0]'(by decide)).key = ownerKey ∧
    (specs[0]'(by decide)).lamports = 500 ∧
    (specs[1]'(by decide)).isDup = false ∧
    (specs[1]'(by decide)).key = targetKey ∧
    (specs[1]'(by decide)).lamports = 2000 ∧
    (specs[1]'(by decide)).dataLen = 16 ∧
    (specs[2]'(by decide)).isDup = true ∧
    (specs[2]'(by decide)).dupIdx = 0 ∧
    96 ≤ (specs[0]'(by decide)).stride.toNat ∧
    96 ≤ (specs[1]'(by decide)).stride.toNat := by
  decide

private theorem distinctSpecs_shape :
    let specs := txAccSpecs demoChain distinctMetas []
    specs.length = 3 ∧
    (specs[0]'(by decide)).isDup = false ∧
    (specs[0]'(by decide)).key = ownerKey ∧
    (specs[0]'(by decide)).lamports = 500 ∧
    (specs[1]'(by decide)).isDup = false ∧
    (specs[1]'(by decide)).key = targetKey ∧
    (specs[1]'(by decide)).lamports = 2000 ∧
    (specs[1]'(by decide)).dataLen = 16 ∧
    (specs[2]'(by decide)).isDup = false ∧
    (specs[2]'(by decide)).key = destKey ∧
    (specs[2]'(by decide)).lamports = 700 ∧
    96 ≤ (specs[0]'(by decide)).stride.toNat ∧
    96 ≤ (specs[1]'(by decide)).stride.toNat ∧
    96 ≤ (specs[2]'(by decide)).stride.toNat := by
  decide

/-! ### 1. Distinct Close Witness (`dest ≠ owner`): `Writes.closeTo` + `commitTx` -/

theorem closeTo_distinct_witness (s : SvmState)
    (hv : ValidSerializedInput s ACC_MEM_LO (txAccSpecs demoChain distinctMetas []) (UInt64.ofNat demoIx.size)) :
    let specs := txAccSpecs demoChain distinctMetas []
    let cur : Query.Cursor (Fin 3) :=
      ⟨fun i => accPtr ACC_MEM_LO specs i.val, ⟨0, 8⟩, 0⟩
    ∃ s', Writes.closeTo (1 : Fin 3) (2 : Fin 3) magicClosed Err.invalidAccountData cur s = .ok () s' ∧
      s'.readU32 (AccountView.dataPtr (cur.slot 1)) = magicClosed ∧
      s'.readU64 (cur.slot 2 + ABI.accLamportsOffset) = 2700 ∧
      s'.readU64 (cur.slot 1 + ABI.accLamportsOffset) = 0 ∧
      s'.readU64 (cur.slot 0 + ABI.accLamportsOffset) = 500 ∧
      s'.logs = s.logs ∧
      (commitTx demoChain distinctMetas [] s').accts targetKey = none ∧
      (∃ aDest, (commitTx demoChain distinctMetas [] s').accts destKey = some aDest ∧
        aDest.lamports = 2700) := by
  intro specs cur
  have hSh := distinctSpecs_shape
  have hLen : specs.length = 3 := hSh.1
  have hGeom := geom_of_distinct_slots hv 1 2 (by decide) (by omega) (by omega)
    hSh.2.2.2.2.2.2.2.2.2.2.2.2.1 hSh.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hR0 := valid_readKey_at hv 0 (by omega) hSh.2.1
  have hR1 := valid_readKey_at hv 1 (by omega) hSh.2.2.2.2.1
  have hR2 := valid_readKey_at hv 2 (by omega) hSh.2.2.2.2.2.2.2.2.1
  have hEn : closeToEnabled s (cur.slot 1) (cur.slot 2) := by
    refine ⟨?_, ?_, ?_⟩
    · change readPubkey s (AccountView.keyPtr (accPtr ACC_MEM_LO specs 1)) ≠
        readPubkey s (AccountView.keyPtr (accPtr ACC_MEM_LO specs 2))
      rw [hR1.1, hR2.1, hSh.2.2.2.2.2.1, hSh.2.2.2.2.2.2.2.2.2.1]
      exact target_ne_dest
    · change 4 ≤ (s.readU64 (accPtr ACC_MEM_LO specs 1 + ABI.accDataLenOffset)).toNat
      rw [hR1.2.2, hSh.2.2.2.2.2.2.2.1]
      decide
    · change (s.readU64 (accPtr ACC_MEM_LO specs 2 + ABI.accLamportsOffset)).toNat +
        (s.readU64 (accPtr ACC_MEM_LO specs 1 + ABI.accLamportsOffset)).toNat < 2 ^ 64
      rw [hR2.2.1, hR1.2.1, hSh.2.2.2.2.2.2.2.2.2.2.1, hSh.2.2.2.2.2.2.1]
      have h700 : (700 : UInt64).toNat = 700 := rfl
      have h2000 : (2000 : UInt64).toNat = 2000 := rfl
      omega
  let s' := closeToState s (cur.slot 1) (cur.slot 2) magicClosed
    (s.readU64 (cur.slot 2 + ABI.accLamportsOffset) + s.readU64 (cur.slot 1 + ABI.accLamportsOffset))
  have hOk : Writes.closeTo (1 : Fin 3) (2 : Fin 3) magicClosed Err.invalidAccountData cur s = .ok () s' :=
    (closeTo_ok_iff 1 2 magicClosed Err.invalidAccountData cur s s').mpr ⟨hEn, rfl⟩
  have hEff := closeTo_effect hGeom hOk
  have hSum2700 : s.readU64 (cur.slot 2 + ABI.accLamportsOffset) +
      s.readU64 (cur.slot 1 + ABI.accLamportsOffset) = 2700 := by
    change s.readU64 (accPtr ACC_MEM_LO specs 2 + ABI.accLamportsOffset) +
      s.readU64 (accPtr ACC_MEM_LO specs 1 + ABI.accLamportsOffset) = 2700
    rw [hR2.2.1, hR1.2.1, hSh.2.2.2.2.2.2.2.2.2.2.1, hSh.2.2.2.2.2.2.1]
    rfl
  have hDst2700 : s'.readU64 (cur.slot 2 + ABI.accLamportsOffset) = 2700 := by
    rw [hEff.2.2.2.2.1, hSum2700]
  have hTgt0 : s'.readU64 (cur.slot 1 + ABI.accLamportsOffset) = 0 := hEff.2.2.2.2.2.2.1
  have hOwn500 : s'.readU64 (cur.slot 0 + ABI.accLamportsOffset) = 500 := by
    have hG01 := geom_of_distinct_slots hv 1 0 (by decide) (by omega) (by omega)
      hSh.2.2.2.2.2.2.2.2.2.2.2.2.1 hSh.2.2.2.2.2.2.2.2.2.2.2.1
    have hG20 := geom_of_distinct_slots hv 2 0 (by decide) (by omega) (by omega)
      hSh.2.2.2.2.2.2.2.2.2.2.2.2.2 hSh.2.2.2.2.2.2.2.2.2.2.2.1
    have hEq0 : s'.readU64 (cur.slot 0 + ABI.accLamportsOffset) =
        s.readU64 (cur.slot 0 + ABI.accLamportsOffset) := by
      refine readU64_eq_of_memEqRange hG01.dstNoWrap fun a ha => ?_
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have h4 : (4 : UInt64).toNat = 4 := rfl
      refine hEff.2.2.2.2.2.2.2.1 a (fun hIn => ?_) (fun hIn => ?_) (fun hIn => ?_)
      · unfold inSpan at ha hIn
        have hHa : (accPtr ACC_MEM_LO (txAccSpecs demoChain distinctMetas []) 0 +
            ABI.accLamportsOffset).toNat ≤ a.toNat ∧
          a.toNat < (accPtr ACC_MEM_LO (txAccSpecs demoChain distinctMetas []) 0 +
            ABI.accLamportsOffset).toNat + 8 := ha
        have hIn' : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs demoChain distinctMetas []) 1)).toNat ≤
            a.toNat ∧
          a.toNat < (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs demoChain distinctMetas []) 1)).toNat + 4 := hIn
        have := hG01.dataDisjDst
        omega
      · unfold inSpan at ha hIn
        have hHa : (accPtr ACC_MEM_LO (txAccSpecs demoChain distinctMetas []) 0 +
            ABI.accLamportsOffset).toNat ≤ a.toNat ∧
          a.toNat < (accPtr ACC_MEM_LO (txAccSpecs demoChain distinctMetas []) 0 +
            ABI.accLamportsOffset).toNat + 8 := ha
        have hIn' : (accPtr ACC_MEM_LO (txAccSpecs demoChain distinctMetas []) 2 +
            ABI.accLamportsOffset).toNat ≤ a.toNat ∧
          a.toNat < (accPtr ACC_MEM_LO (txAccSpecs demoChain distinctMetas []) 2 +
            ABI.accLamportsOffset).toNat + 8 := hIn
        have := hG20.dstDisjTgt
        omega
      · unfold inSpan at ha hIn
        have hHa : (accPtr ACC_MEM_LO (txAccSpecs demoChain distinctMetas []) 0 +
            ABI.accLamportsOffset).toNat ≤ a.toNat ∧
          a.toNat < (accPtr ACC_MEM_LO (txAccSpecs demoChain distinctMetas []) 0 +
            ABI.accLamportsOffset).toNat + 8 := ha
        have hIn' : (accPtr ACC_MEM_LO (txAccSpecs demoChain distinctMetas []) 1 +
            ABI.accLamportsOffset).toNat ≤ a.toNat ∧
          a.toNat < (accPtr ACC_MEM_LO (txAccSpecs demoChain distinctMetas []) 1 +
            ABI.accLamportsOffset).toNat + 8 := hIn
        have := hG01.dstDisjTgt
        omega
    rw [hEq0]
    change s.readU64 (accPtr ACC_MEM_LO specs 0 + ABI.accLamportsOffset) = 500
    rw [hR0.2.1, hSh.2.2.2.1]
  have hReap : (commitTx demoChain distinctMetas [] s').accts targetKey = none := by
    refine commitTx_reaped_of_zero_slot demoChain distinctMetas [] s' 1 targetKey
      (by decide) (by omega) (by decide) rfl hSh.2.2.2.2.1 ?_ hTgt0
    intro j hjM hjS hGt hK
    have hj2 : j = 2 := by
      have : distinctMetas.length = 3 := rfl
      omega
    subst hj2
    exact absurd hK (Ne.symm target_ne_dest)
  have hLive := commitTx_live_of_nonzero_slot demoChain distinctMetas [] s' 2 destKey 2700
    (by decide) (by decide) (by omega) (by decide) rfl hSh.2.2.2.2.2.2.2.2.1
    (fun j hjM _ hGt _ => by
      have : distinctMetas.length = 3 := rfl
      omega) hDst2700
  exact ⟨s', hOk, hEff.2.2.2.1, hDst2700, hTgt0, hOwn500, hEff.2.2.2.2.2.2.2.2.2.1,
    hReap, ⟨_, hLive.1, hLive.2⟩⟩

/-! ### 2. Dup-Aliased Close Witness (`dest = .dupOf owner`, `metas = [owner, target, owner]`) -/

theorem closeTo_dupOf_owner_witness (s : SvmState)
    (hv : ValidSerializedInput s ACC_MEM_LO (txAccSpecs demoChain dupMetas []) (UInt64.ofNat demoIx.size)) :
    let specs := txAccSpecs demoChain dupMetas []
    let roles := (DestRole.dupOf (0 : Fin 3)).toDupRoles (2 : Fin 3)
    DupRole.WellFormed roles ∧
    (∀ accs ts tc ix pid,
      parsePrefixWithDup 3 roles ACC_MEM_LO Err.invalidAccountData s =
        .ok (accs, ts, tc, ix, pid) s →
      accs 0 = accPtr ACC_MEM_LO specs 0 ∧
      accs 1 = accPtr ACC_MEM_LO specs 1 ∧
      accs 2 = accPtr ACC_MEM_LO specs 0 ∧
      ∃ s', Writes.closeTo (1 : Fin 3) (2 : Fin 3) magicClosed Err.invalidAccountData ⟨accs, ix, pid⟩ s =
          .ok () s' ∧
        s'.readU32 (AccountView.dataPtr (accs 1)) = magicClosed ∧
        s'.readU64 (accs 0 + ABI.accLamportsOffset) = 2500 ∧
        s'.readU64 (accs 1 + ABI.accLamportsOffset) = 0 ∧
        (commitTx demoChain dupMetas [] s').accts targetKey = none ∧
        (∃ aOwn, (commitTx demoChain dupMetas [] s').accts ownerKey = some aOwn ∧
          aOwn.lamports = 2500)) := by
  intro specs roles
  have hWf : DupRole.WellFormed roles :=
    DestRole.toDupRoles_wellFormed (2 : Fin 3) (DestRole.dupOf (0 : Fin 3)) (by decide)
  refine ⟨hWf, fun accs ts tc ix pid hParse => ?_⟩
  have hSh := dupSpecs_shape
  have hLen : specs.length = 3 := hSh.1
  unfold parsePrefixWithDup at hParse
  obtain ⟨hk, accs', hRes, _, hPure⟩ := withPrefixWithDup_ok (by decide) hWf hv hParse
  obtain ⟨hEqTup, _⟩ := (pure_ok_iff ..).mp hPure
  injection hEqTup with hAccsEq _
  subst hAccsEq
  have hA0 : accs 0 = accPtr ACC_MEM_LO specs 0 := by
    have h0 := hRes 0
    simpa [roles, DestRole.toDupRoles] using h0.1
  have hA1 : accs 1 = accPtr ACC_MEM_LO specs 1 := by
    have h1 := hRes 1
    simpa [roles, DestRole.toDupRoles] using h1.1
  have hA2 : accs 2 = accPtr ACC_MEM_LO specs 0 := by
    have h2 := hRes 2
    simp only [ResolvedSlotOk, roles, DestRole.toDupRoles, ↓reduceIte] at h2
    rcases h2 with ⟨_, hNd2⟩ | ⟨_, hEq, _, _, _⟩
    · change (txAccSpecs demoChain dupMetas [])[2].isDup = false at hNd2
      rw [hSh.2.2.2.2.2.2.2.2.1] at hNd2
      exact absurd hNd2 (by decide)
    · exact hEq
  have hGeom : CloseToGeom (accs 1) (accs 2) := by
    rw [hA1, hA2]
    exact geom_of_distinct_slots hv 1 0 (by decide) (by omega) (by omega)
      hSh.2.2.2.2.2.2.2.2.2.2.2 hSh.2.2.2.2.2.2.2.2.2.2.1
  have hR0 := valid_readKey_at hv 0 (by omega) hSh.2.1
  have hR1 := valid_readKey_at hv 1 (by omega) hSh.2.2.2.2.1
  let cur : Query.Cursor (Fin 3) := ⟨accs, ix, pid⟩
  have hEn : closeToEnabled s (cur.slot 1) (cur.slot 2) := by
    change readPubkey s (AccountView.keyPtr (accs 1)) ≠ readPubkey s (AccountView.keyPtr (accs 2)) ∧
      4 ≤ (s.readU64 (accs 1 + ABI.accDataLenOffset)).toNat ∧
      (s.readU64 (accs 2 + ABI.accLamportsOffset)).toNat +
        (s.readU64 (accs 1 + ABI.accLamportsOffset)).toNat < 2 ^ 64
    rw [hA1, hA2, hR1.1, hR0.1, hR1.2.2, hR0.2.1, hR1.2.1,
      hSh.2.2.2.2.2.1, hSh.2.2.1, hSh.2.2.2.2.2.2.2.1, hSh.2.2.2.1, hSh.2.2.2.2.2.2.1]
    refine ⟨Ne.symm owner_ne_target, by decide, ?_⟩
    have h500 : (500 : UInt64).toNat = 500 := rfl
    have h2000 : (2000 : UInt64).toNat = 2000 := rfl
    omega
  let s' := closeToState s (cur.slot 1) (cur.slot 2) magicClosed
    (s.readU64 (cur.slot 2 + ABI.accLamportsOffset) + s.readU64 (cur.slot 1 + ABI.accLamportsOffset))
  have hOk : Writes.closeTo (1 : Fin 3) (2 : Fin 3) magicClosed Err.invalidAccountData cur s = .ok () s' :=
    (closeTo_ok_iff 1 2 magicClosed Err.invalidAccountData cur s s').mpr ⟨hEn, rfl⟩
  have hEff := closeTo_effect hGeom hOk
  have hSum2500 : s.readU64 (cur.slot 2 + ABI.accLamportsOffset) +
      s.readU64 (cur.slot 1 + ABI.accLamportsOffset) = 2500 := by
    change s.readU64 (accs 2 + ABI.accLamportsOffset) +
      s.readU64 (accs 1 + ABI.accLamportsOffset) = 2500
    rw [hA1, hA2, hR0.2.1, hR1.2.1, hSh.2.2.2.1, hSh.2.2.2.2.2.2.1]
    rfl
  have hOwn2500 : s'.readU64 (accs 0 + ABI.accLamportsOffset) = 2500 := by
    have hD := hEff.2.2.2.2.1
    change s'.readU64 (accs 2 + ABI.accLamportsOffset) = _ at hD
    rw [hA2, ← hA0] at hD
    rw [hD, hSum2500]
  have hTgt0 : s'.readU64 (accs 1 + ABI.accLamportsOffset) = 0 := hEff.2.2.2.2.2.2.1
  have hReap : (commitTx demoChain dupMetas [] s').accts targetKey = none := by
    refine commitTx_reaped_of_zero_slot demoChain dupMetas [] s' 1 targetKey
      (by decide) (by omega) (by decide) rfl hSh.2.2.2.2.1 ?_ ?_
    · intro j hjM _ hGt hK
      have hj2 : j = 2 := by
        have : dupMetas.length = 3 := rfl
        omega
      subst hj2
      exact absurd hK owner_ne_target
    · rw [← hA1]
      exact hTgt0
  have hLive := commitTx_live_of_nonzero_slot demoChain dupMetas [] s' 0 ownerKey 2500
    (by decide) (by decide) (by omega) (by decide) rfl hSh.2.1
    (fun j hjM hjS hGt hK => by
      have : dupMetas.length = 3 := rfl
      have hj12 : j = 1 ∨ j = 2 := by omega
      rcases hj12 with rfl | rfl
      · exact absurd hK (Ne.symm owner_ne_target)
      · exact hSh.2.2.2.2.2.2.2.2.1) (by
      rw [← hA0]
      exact hOwn2500)
  exact ⟨hA0, hA1, hA2, s', hOk, hEff.2.2.2.1, hOwn2500, hTgt0, hReap, ⟨_, hLive.1, hLive.2⟩⟩

/-! ### 3. Self-Close Guard Witness (`target == dest` ALWAYS Rejected) -/

theorem closeTo_rejects_self_close (cur : Query.Cursor (Fin 3)) (s : SvmState) :
    Writes.closeTo (1 : Fin 3) (1 : Fin 3) magicClosed Err.invalidAccountData cur s =
      .err Err.invalidAccountData s := by
  have hE := closeTo_exec (1 : Fin 3) (1 : Fin 3) magicClosed Err.invalidAccountData cur s
  dsimp only at hE
  simp only [↓reduceIte] at hE
  exact hE

/-! ### 4. Conditional Vault Op 3 Step (`closeToAfter`) Witness -/

theorem closeToAfter_noop_when_shares_remain (cur : Query.Cursor (Fin 3)) (s : SvmState) :
    closeToAfter (fun _ _ (rem : UInt64) => rem == 0) (1 : Fin 3) (0 : Fin 3) magicClosed
      Err.invalidAccountData () 0 42 cur s = .ok () s :=
  (closeToAfter_ok_iff (fun _ _ (rem : UInt64) => rem == 0) 1 0 magicClosed
    Err.invalidAccountData () 0 42 cur s s).mpr (Or.inr ⟨by decide, rfl⟩)

/-! ### 5. Hygiene & Axiom Audit -/

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslCloseStep."
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslCloseStepTest."

end LeanSVM.Verify.DslCloseStepTest
