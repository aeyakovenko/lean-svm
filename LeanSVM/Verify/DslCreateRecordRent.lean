import LeanSVM.Verify.DslCreateRecordCore
import LeanSVM.Verify.ConstructivePdaTransferAuto
import LeanSVM.Verify.SvmPeel
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.DslCreateRecordRent

`rentMinimum_ok`: the integer computation in `rentMinimum` gives exactly the runtime's rent-exempt minimum.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslCreateRecord

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SvmPeel LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.ConstructivePdaTransferAuto

private theorem base_toNat {space rate : UInt64} (hSpace : space ≤ 10240) (hRate : rate - 1 < 0x8000000000) :
    ((128 + space) * rate).toNat = (128 + space.toNat) * rate.toNat ∧
      0 < (128 + space.toNat) * rate.toNat ∧ (128 + space.toNat) * rate.toNat < 9007199254740992 := by
  have hS : space.toNat ≤ 10240 := UInt64.le_iff_toNat_le.mp hSpace
  have hR := UInt64.lt_iff_toNat_lt.mp hRate
  have hC : (0x8000000000 : UInt64).toNat = 549755813888 := rfl
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have h128 : (128 : UInt64).toNat = 128 := rfl
  have hLt := rate.toNat_lt
  rw [UInt64.toNat_sub, h1, hC] at hR
  have hPos : 0 < rate.toNat := by omega
  have hLe : rate.toNat ≤ 549755813888 := by omega
  have hMul : (128 + space.toNat) * rate.toNat ≤ 10368 * 549755813888 := Nat.mul_le_mul (by omega) hLe
  refine ⟨?_, Nat.mul_pos (by omega) hPos, by omega⟩
  rw [UInt64.toNat_mul, UInt64.toNat_add, h128, Nat.mod_eq_of_lt (a := 128 + space.toNat) (by omega),
    Nat.mod_eq_of_lt (by omega)]

private def OnlyMem (s t : SvmState) : Prop := ∃ mem, t = { s with mem := mem }

private theorem getRent_onlyMem (p : Ptr) : Keeps OnlyMem (LeanSVM.getRent p) := fun _ _ _ h => by
  unfold LeanSVM.getRent sysGetRent at h
  repeat' split at h
  all_goals
    cases h
    try exact ⟨_, rfl⟩

/-- A successful `rentMinimum` returns exactly the rent-exempt minimum, and that is not 0. -/
theorem rentMinimum_ok {space v : UInt64} {s t : SvmState} (hSpace : space ≤ 10240)
    (hRoom : 32 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hAlign : s.stackSp.toNat % 8 = 0)
    (hOk : rentMinimum space hSpace s = .ok v t) :
    v.toNat = rentExemptMinBalance s.rent space.toNat ∧ 0 < v.toNat ∧
      t.stackSp.toNat = s.stackSp.toNat - 24 ∧ t.cpiHandler = s.cpiHandler ∧ MemStackOr s t (fun _ => False) := by
  have h24 : (24 : UInt64).toNat = 24 := rfl
  have hHi : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hSp : (s.stackSp - 24).toNat = s.stackSp.toNat - 24 := by
    rw [u64_sub_toNat_noWrap (by omega), h24]
  unfold rentMinimum at hOk
  obtain ⟨_, _, hAlloc, hOk⟩ := (bind_ok_iff ..).mp hOk
  change SvmStep.ok (s.stackSp - 24) { s with stackSp := s.stackSp - 24 } = _ at hAlloc
  cases hAlloc
  obtain ⟨rc, u, hRent, hOk⟩ := (bind_ok_iff ..).mp hOk
  have hNe : s.stackSp - 24 ≠ 0 := fun h => by
    rw [h] at hSp
    change 0 = _ at hSp
    omega
  obtain ⟨u', hRun, -, hRate, hThr, -, -, hMem⟩ :=
    (sysGetRent_spec (s.stackSp - 24) { s with stackSp := s.stackSp - 24 }).2 hNe (by omega) (by omega)
  obtain ⟨mem, hU⟩ := getRent_onlyMem _ _ _ _ hRent
  obtain ⟨-, rfl⟩ := SvmStep.ok.inj (hRun.symm.trans hRent)
  obtain ⟨-, hOk⟩ := bind_require_ok hOk
  obtain ⟨_, _, hL1, hOk⟩ := (bind_ok_iff ..).mp hOk
  change SvmStep.ok (u'.readU64 (s.stackSp - 24 + 0)) u' = _ at hL1
  cases hL1
  obtain ⟨_, _, hL2, hOk⟩ := (bind_ok_iff ..).mp hOk
  change SvmStep.ok (u'.readU64 (s.stackSp - 24 + 8)) u' = _ at hL2
  cases hL2
  rw [UInt64.add_zero, hRate, hThr] at hOk
  obtain ⟨hBound, hOk⟩ := bind_require_ok hOk
  have hBase : ((128 + space) * s.rent.lamportsPerByteYear).toNat =
      (128 + space.toNat) * s.rent.lamportsPerByteYear.toNat := (base_toNat hSpace (of_decide_eq_true hBound)).1
  have hPos : 0 < (128 + space.toNat) * s.rent.lamportsPerByteYear.toNat :=
    (base_toNat hSpace (of_decide_eq_true hBound)).2.1
  have hLt : (128 + space.toNat) * s.rent.lamportsPerByteYear.toNat < 9007199254740992 :=
    (base_toNat hSpace (of_decide_eq_true hBound)).2.2
  have hEnd : t = u' ∧ v.toNat = rentExemptMinBalance s.rent space.toNat ∧ 0 < v.toNat := by
    dsimp only at hOk
    by_cases hOne : s.rent.exemptionThresholdBits = 0x3ff0000000000000
    · rw [hOne] at hOk
      obtain ⟨hv, ht⟩ := SvmStep.ok.inj hOk
      refine ⟨ht.symm, ?_, ?_⟩
      · rw [← hv, hBase, rentExemptMinBalance_threshold_one _ _ hOne hLt]
      · rw [← hv, hBase]
        exact hPos
    · rw [ite_eq_right (by simpa using hOne)] at hOk
      obtain ⟨hTwo, hOk⟩ := bind_require_ok hOk
      obtain ⟨hv, ht⟩ := SvmStep.ok.inj hOk
      have hSum : v.toNat = (128 + space.toNat) * s.rent.lamportsPerByteYear.toNat * 2 := by
        rw [← hv, UInt64.toNat_add, hBase, Nat.mod_eq_of_lt (by omega)]
        omega
      refine ⟨ht.symm, ?_, by omega⟩
      unfold rentExemptMinBalance
      dsimp only
      rw [ite_eq_left (by simp [eq_of_beq hTwo, hLt]), hSum]
      exact (Nat.min_eq_left (by omega)).symm
  obtain ⟨rfl, hv, hv0⟩ := hEnd
  refine ⟨hv, hv0, by rw [hU, hSp], by rw [hU], fun x hx => hMem x (Or.inr ?_)⟩
  have hx' : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_of_not_lt fun h => hx (Or.inl h)
  omega

end LeanSVM.Verify.DslCreateRecord

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslCreateRecord."
