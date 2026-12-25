import Real

set_option autoImplicit false

/-! The load facts for the fixture with two joins, per block. By hand; the generator would print
them. -/

open LeanSVM LeanSVM.Compiler.Meaning Spike
open LeanSVM.Compiler.LowerReachEndToEnd LeanSVM.Compiler.SourceSimExec

theorem safe_K5 (x3 x7 : UInt64) :
    Safe (K5 gops ACC_MEM_LO x3 (ACC_MEM_LO + 24) x7) (K5 realOps ACC_MEM_LO x3 (ACC_MEM_LO + 24) x7) := by
  unfold K5
  dsimp only [gops, realOps]
  refine safe_bind (safe_gstore _ _) fun _ => ?_
  refine safe_bind (safe_gbump (by decide)) fun _ => ?_
  refine safe_bind (safe_gbump (show BytesInAccountMem (ACC_MEM_LO + 32) 8 by decide)) fun _ => ?_
  refine safe_bind (safe_gsum _ _ _ ?_) fun _ => safe_gstore _ _
  have h : (x3 &&& 7).toNat < 8 := by
    rw [UInt64.toNat_and]
    exact Nat.lt_succ_of_le Nat.and_le_right
  have hp : (ACC_MEM_LO + 64).toNat = 17179869248 := rfl
  have hlo : ACC_MEM_LO.toNat = 17179869184 := rfl
  show ACC_MEM_LO.toNat ≤ (ACC_MEM_LO + 64).toNat ∧ (ACC_MEM_LO + 64).toNat + 8 * (x3 &&& 7).toNat ≤ 2 ^ 64
  omega

theorem safe_K10 (x3 x11 : UInt64) : Safe (K10 gops ACC_MEM_LO x3 x11) (K10 realOps ACC_MEM_LO x3 x11) := by
  unfold K10
  dsimp only [gops, realOps]
  refine safe_bind (safe_gstore _ _) fun _ => ?_
  change Safe (if decide (x3 = 6) = true then _ else _) (if decide (x3 = 6) = true then _ else _)
  split
  · exact safe_bind (safe_gload (show BytesInAccountMem (ACC_MEM_LO + 32) 8 by decide)) fun _ => safe_K5 _ _
  · exact safe_K5 _ _

theorem safe_KEntry : Safe (KEntry gops ACC_MEM_LO) (KEntry realOps ACC_MEM_LO) := by
  unfold KEntry
  dsimp only [gops, realOps]
  refine safe_bind (safe_gload (by decide)) fun x3 => ?_
  change Safe (if decide (x3 = 5) = true then _ else _) (if decide (x3 = 5) = true then _ else _)
  split
  · exact safe_bind (safe_gload (show BytesInAccountMem (ACC_MEM_LO + 16) 8 by decide)) fun _ => safe_K10 _ _
  · exact safe_K10 _ _

theorem source_safeEntry : SafeEntry prog [] 0 d0.body (fun _ => True) entry :=
  source_safe safe_KEntry
#print axioms source_safeEntry
