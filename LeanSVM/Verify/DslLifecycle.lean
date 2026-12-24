import LeanSVM.Verify.VerifiedCpiHandler
import LeanSVM.Verify.CpiInvokeAuto
/-! The data of an account after the words of a contract are written into it, one after another. -/
set_option autoImplicit false
namespace LeanSVM.Verify.DslLifecycle
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
  LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.CpiInvokeAuto
  LeanSVM.Verify.SvmPeel LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.AccountView (dataPtr)
def applyWordsBytes (data : ByteArray) : Contract.Words → ByteArray
  | [] => data | (off, val) :: rest => applyWordsBytes (patch data off.toNat (u64ToLeBytes val)) rest
@[simp] theorem applyWordsBytes_size (data : ByteArray) (fs : Contract.Words) :
    (applyWordsBytes data fs).size = data.size := by
  induction fs generalizing data with
  | nil => rfl | cons p _ ih => simpa [applyWordsBytes, patch_size] using ih (patch data p.1.toNat (u64ToLeBytes p.2))
theorem applyWordsBytes_append (data : ByteArray) (fs₁ fs₂ : Contract.Words) :
    applyWordsBytes data (fs₁ ++ fs₂) = applyWordsBytes (applyWordsBytes data fs₁) fs₂ := by
  induction fs₁ generalizing data with
  | nil => rfl
  | cons p _ ih => exact ih (patch data p.1.toNat (u64ToLeBytes p.2))

theorem contract_words_apply_data (k : Pubkey) (fs : Contract.Words) (db : AccountDb) :
    ((Contract.words k fs).apply db k).data = applyWordsBytes (db k).data fs := by
  induction fs generalizing db with
  | nil => rfl
  | cons p _ ih =>
    simpa [Contract.words, Contract.apply, applyWordsBytes] using
      ih ((Contract.store k p.1.toNat (u64ToLeBytes p.2)).apply db)

end LeanSVM.Verify.DslLifecycle
