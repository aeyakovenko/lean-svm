import LeanSVM.Verify.DslCpiPostCheck

/-!
# LeanSVM.Verify.DslCpiPostCheckTest

Concrete positive and adversarial tests for `LeanSVM.Verify.DslCpiPostCheck` (`lean-svm#128` `#33`):
1. Post-CPI `requirePostCpiAccount` & `postCpiFits_of_check` succeed and re-establish `PostCpiFits`
   when a post-CPI matcher context has valid owner and `dataLen ≥ minLen`.
2. Adversarial callee truncation (pre-CPI `dataLen = 64`, post-CPI `dataLen = 12 < 24`) is
   explicitly rejected by `requirePostCpiAccount_reject_len`!
3. Adversarial post-CPI owner mismatch (`matcherCtx.owner ≠ matcherProg.key`) is explicitly
   rejected by `requirePostCpiAccount_reject_owner`!
4. Constructed post-CPI state tests for `requirePostCpiAccount`, `postCpiFits_of_check`, and
   `readPostCpiMatcherQuote` (positive and negative truncation / owner-mismatch checks).
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslCpiPostCheckTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslEvent LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.DslTrailAndMatcher LeanSVM.Verify.DslTrailAndMatcherExt
open LeanSVM.Verify.DslCpiPostCheck

private def kProg : Pubkey := ⟨0x1111, 0, 0, 1⟩
private def kMatcherProg : Pubkey := ⟨0x2222, 0, 0, 2⟩
private def kAttacker : Pubkey := ⟨0x9999, 0, 0, 9⟩

private def pMatcherProg : AccountView := ACC_MEM_LO + 0x1000
private def pMatcherCtx : AccountView := ACC_MEM_LO + 0x2000
private def pTarget : AccountView := ACC_MEM_LO + 0x3000

private def mkPostState (ctxOwner : Pubkey) (ctxLen price size : UInt64) : SvmState :=
  let s0 := SvmState.empty
  let s1 := writePubkey s0 (AccountView.keyPtr pMatcherProg) kMatcherProg
  let s2 := writePubkey s1 (AccountView.ownerPtr pMatcherCtx) ctxOwner
  let s3 := s2.writeU64 (pMatcherCtx + ABI.accDataLenOffset) ctxLen
  let s4 := s3.writeU64 (AccountView.dataPtr pMatcherCtx + 8) price
  s4.writeU64 (AccountView.dataPtr pMatcherCtx + 16) size

private theorem postState_fields_ok :
    let st := mkPostState kMatcherProg 32 1050 40
    readPubkey st (AccountView.keyPtr pMatcherProg) = kMatcherProg ∧
    readPubkey st (AccountView.ownerPtr pMatcherCtx) = kMatcherProg ∧
    st.readU64 (pMatcherCtx + ABI.accDataLenOffset) = 32 ∧
    memReadU64 st.mem (AccountView.dataPtr pMatcherCtx + 8) = 1050 ∧
    memReadU64 st.mem (AccountView.dataPtr pMatcherCtx + 16) = 40 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

private theorem postState_fields_trunc :
    let st := mkPostState kMatcherProg 12 1050 40
    readPubkey st (AccountView.keyPtr pMatcherProg) = kMatcherProg ∧
    readPubkey st (AccountView.ownerPtr pMatcherCtx) = kMatcherProg ∧
    st.readU64 (pMatcherCtx + ABI.accDataLenOffset) = 12 := by
  refine ⟨by decide, by decide, by decide⟩

private theorem postState_fields_badOwn :
    let st := mkPostState kAttacker 32 1050 40
    readPubkey st (AccountView.keyPtr pMatcherProg) = kMatcherProg ∧
    readPubkey st (AccountView.ownerPtr pMatcherCtx) = kAttacker := by
  refine ⟨by decide, by decide⟩

/-- Positive: post-CPI check succeeds and re-establishes `PostCpiFits` for offsets 8 and 16. -/
theorem postCheck_succeeds_and_fits :
    let mid := mkPostState kMatcherProg 32 1050 40
    ∃ retLen,
      requirePostCpiAccount pMatcherCtx (AccountView.keyPtr pMatcherProg) 24 Err.invalidAccountData mid =
        .ok retLen mid ∧
      retLen = 32 ∧
      PostCpiFits mid pMatcherCtx 8 8 ∧
      PostCpiFits mid pMatcherCtx 16 8 := by
  let mid := mkPostState kMatcherProg 32 1050 40
  have hF := postState_fields_ok
  have hChk : requirePostCpiAccount pMatcherCtx (AccountView.keyPtr pMatcherProg) 24
      Err.invalidAccountData mid = .ok 32 mid :=
    (requirePostCpiAccount_ok_iff ..).mpr ⟨rfl, hF.2.1.trans hF.1.symm, by
      rw [hF.2.2.1]
      decide, hF.2.2.1.symm⟩
  have hFit8 := (postCpiFits_of_check hChk (off := 8) (width := 8) (by decide)).1
  have hFit16 := (postCpiFits_of_check hChk (off := 16) (width := 8) (by decide)).1
  exact ⟨32, hChk, rfl, hFit8, hFit16⟩

/-- Adversarial truncation: even if pre-CPI `dataLen` was 64, post-CPI `dataLen = 12 < 24`
    is immediately rejected by `requirePostCpiAccount`. -/
theorem postCheck_rejects_truncated :
    let mid := mkPostState kMatcherProg 12 1050 40
    requirePostCpiAccount pMatcherCtx (AccountView.keyPtr pMatcherProg) 24 Err.invalidAccountData mid =
      .err Err.invalidAccountData mid := by
  have hF := postState_fields_trunc
  exact requirePostCpiAccount_reject_len pMatcherCtx (AccountView.keyPtr pMatcherProg) 24
    Err.invalidAccountData _ (hF.2.1.trans hF.1.symm) (by
      rw [hF.2.2]
      decide)

/-- Adversarial post-CPI owner swap: `matcherCtx.owner = kAttacker ≠ kMatcherProg` is rejected. -/
theorem postCheck_rejects_owner_mismatch :
    let mid := mkPostState kAttacker 32 1050 40
    requirePostCpiAccount pMatcherCtx (AccountView.keyPtr pMatcherProg) 24 Err.invalidAccountData mid =
      .err Err.invalidAccountData mid := by
  have hF := postState_fields_badOwn
  exact requirePostCpiAccount_reject_owner pMatcherCtx (AccountView.keyPtr pMatcherProg) 24
    Err.invalidAccountData _ (by
      rw [hF.2, hF.1]
      decide)

/-- Positive `readPostCpiMatcherQuote` returns exact `(price, size)` after re-checking owner + len. -/
theorem readPostCpiQuote_concrete :
    let mid := mkPostState kMatcherProg 32 1050 40
    readPostCpiMatcherQuote pMatcherProg pMatcherCtx 24 8 16 Err.invalidAccountData mid =
      .ok ⟨1050, 40⟩ mid := by
  have hF := postState_fields_ok
  exact (readPostCpiMatcherQuote_ok_iff ..).mpr ⟨rfl, hF.2.1.trans hF.1.symm, by
    rw [hF.2.2.1]
    decide, by simp [readQuoteMem, hF.2.2.2.1, hF.2.2.2.2]⟩

end LeanSVM.Verify.DslCpiPostCheckTest
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslCpiPostCheckTest."
