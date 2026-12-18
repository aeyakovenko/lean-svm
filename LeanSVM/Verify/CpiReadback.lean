import LeanSVM.Verify.LinkedCpiAuto
import LeanSVM.Verify.CpiCommitAuto
import LeanSVM.Verify.Hygiene

/-! Restore a marshalled invocation after reasoning about its serialized account view. -/
namespace LeanSVM.Verify.CpiReadback
open LeanSVM LeanSVM.Verify LinkedCpiAuto
/-- Retain the nested invocation's allocation, writeback and return-data state during a token CPI. -/
def withFrame (ctx base : SvmState) : SvmState :=
  { base with
    txDataAllocated := ctx.txDataAllocated, cpiBaselineMem := ctx.cpiBaselineMem,
    cpiBaselineSlots := ctx.cpiBaselineSlots, cpiReturnDataHandler := ctx.cpiReturnDataHandler,
    linkedCalleeProgs := ctx.linkedCalleeProgs }

theorem restore (ctx : SvmState) : withFrame ctx (eraseCpiFrame ctx) = ctx := rfl
theorem frameKey (ctx s : SvmState) (p : Ptr) : readPubkey (withFrame ctx s) p = readPubkey s p := rfl
theorem frameWord (ctx s : SvmState) (p : Ptr) : (withFrame ctx s).readU64 p = s.readU64 p := rfl

theorem word_of_bytes {m1 m2 : UInt64 → UInt8} {p1 p2 off : UInt64}
    (h : ∀ k : Nat, k < 8 → m1 (p1 + UInt64.ofNat (off.toNat + k)) = m2 (p2 + UInt64.ofNat (off.toNat + k))) :
    memReadU64 m1 (p1 + off) = memReadU64 m2 (p2 + off) :=
  CpiCommitAuto.memReadU64_eq_of_8bytes_ptrs fun k hk => by
    have hb := h k hk
    rwa [UInt64.ofNat_add, UInt64.ofNat_toNat, ← u64_add_assoc, ← u64_add_assoc] at hb

variable {mem : UInt64 → UInt8} {inv : CpiInvocation}
theorem resolvedSpec {resolved : List CpiAccountInfo} (hRes : resolveCpiInfos mem inv = some resolved)
    {i : Nat} (hi : i < resolved.length) :
    (cpiCalleeAccSpecs mem inv)[i]? = some ((cpiCalleeAccSpecsOf mem inv resolved)[i]'(by
      rw [cpiCalleeAccSpecsOf_length]
      exact hi)) := by
    simp only [cpiCalleeAccSpecs, hRes]
    exact List.getElem?_eq_getElem _

end LeanSVM.Verify.CpiReadback
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.CpiReadback."
