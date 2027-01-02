import LeanSVM.Verify.MappedSourceTest
import LeanSVM.Svm.ElfStepBridge
import LeanSVM.SBPF.V3Machine

/-! A mapped source run is not sufficient for the image-independent certificate. -/
set_option autoImplicit false
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Harness LeanSVM.Svm
namespace Issue304.Source

private def succeeded : SvmStep Unit → Bool
  | .ok _ _ => true
  | .err _ _ => false

private theorem agrees {a b : SvmStep Unit} (h : SameResult a b) : succeeded a = succeeded b := by
  cases a <;> cases b <;> first | rfl | contradiction

set_option maxHeartbeats 2000000 in
theorem logged_not_independent : ¬ StartIndependent 8 "hello".toUTF8 withLog := by
  intro independent
  have bounds : AgaveTxBounds tx.toChain tx.toMetas tx.toSigners tx.ixData := by
    refine ⟨by decide +kernel, fun m member => ?_, by decide +kernel⟩
    change m ∈ [⟨testPubkey 1, true⟩] at member
    rw [List.mem_singleton] at member
    subst m
    decide +kernel
  have facts : SolanaFacts tx.programId defaultCpiHandler [] (fun _ _ => none)
      tx.toChain tx.toMetas tx.toSigners tx.ixData :=
    ⟨defaultCpiHandler_satisfies_cpiPolicyNested _, unlinked_nil,
     defaultCpiHandler_sees_only_the_call, bounds⟩
  have eq := agrees (independent _ _ _ _ _ _ _ _ facts)
  let s := instrStart tx.toChain tx.toMetas tx.toSigners tx.ixData tx.programId
    defaultCpiHandler [] (fun _ _ => none)
  have no : succeeded (withLog ACC_MEM_LO s) = false := by decide +kernel
  have yes : succeeded (withLog ACC_MEM_LO (elfStart 8 "hello".toUTF8 s)) = true := by decide +kernel
  exact Bool.false_ne_true (no.symm.trans (eq.trans yes))

open LeanSVM.SBPF.V3Machine

/-- At zero the region predicate of the v3 machine agrees with the source bound.
    The list following the optional segment contains only high memory. -/
theorem inputFits_null (s : SvmState) (rs : List MemoryRegion)
    (hi : ∀ r ∈ rs, 0 < r.base.toNat) (small : s.roMapped < 2^32) (n : Nat) :
    (n == 0 || checkMemoryAccess
      (if s.roMapped == 0 then rs else ⟨0, s.roMapped, false⟩ :: rs) .load 0 n) =
      decide (n ≤ s.roMapped) := by
  have miss : checkMemoryAccess rs .load 0 n = false := by
    simp only [checkMemoryAccess, List.any_eq_false]
    intro r hr
    have low : ¬ (0 : UInt64).toNat ≥ r.base.toNat := Nat.not_le.mpr (hi r hr)
    simp only [MemoryRegion.contains, low, decide_false, Bool.false_and, Bool.false_eq_true, not_false_eq_true]
  split
  · rename_i h
    rw [miss, eq_of_beq h]
    apply Bool.eq_iff_iff.mpr
    simp
  · unfold checkMemoryAccess at *
    simp only [List.any_cons, miss, Bool.or_false]
    apply Bool.eq_iff_iff.mpr
    simp [MemoryRegion.contains]
    omega

end Issue304.Source
