import LeanSVM.Verify.DslCpiPostCheck
import LeanSVM.Verify.DslCpiEffect
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.DslCpiWithDelta

Deliverable for `lean-svm#147` (`#128` Item `#12` refinement) — `CpiUpdate2.withDelta` &
`VerifiedCpiHandler2.withDelta`: balance read BEFORE and AFTER the CPI with mandatory post-CPI
owner/length re-check (`requirePostCpiAccount`, `#33`), underflow guard (`post >= pre`), and
post-CPI writeback parameterized by the measured `delta = post - pre` (fee-on-transfer safety).

Covers Percolator call sites:
- Reward Op 2 (`preBal` / `tokenTransferChecked` / `postBal` / `received := postBal - preBal`)
- Reward Op 1 (`preQ` / `cpiClaimReward` / `postQ` / `pulled := postQ - preQ`)
- Vault Op 4 (`pvCheckTakeoverFee`: `postFee - preFee` around Core Op 12)
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslCpiWithDelta

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslCpiPostCheck

/-! ### 1. Post-Local-Write Pre/Post Delta Continuation (`deltaAfter`) -/

/-- Wrap an existing CPI continuation `cpi` with:
    1. Pre-CPI `UInt64` read at `(acct, off)`,
    2. Execution of `cpi`,
    3. Post-CPI owner + `minLen` re-check via `requirePostCpiAccount` (`#33`),
    4. Post-CPI `UInt64` read at `(acct, off)`,
    5. Monotonicity check `post >= pre` (`errUnderflow`),
    6. Post-CPI writeback `(k (post - pre)).emit (dataPtr outAcc) (pure ())`. -/
@[inline] def deltaAfter (acct : AccountView) (off : UInt64) (expectedOwner : Ptr)
    (minLen : UInt64) (outAcc : AccountView) (cpi : SolanaM Unit)
    (k : UInt64 → LeanSVM.Writes)
    (errPost : UInt64 := Err.invalidAccountData)
    (errUnderflow : UInt64 := Err.insufficientFunds) : SolanaM Unit := do
  let pre ← loadU64 (AccountView.dataPtr acct) off
  cpi
  let _ ← requirePostCpiAccount acct expectedOwner minLen errPost
  let post ← loadU64 (AccountView.dataPtr acct) off
  SolanaM.require (post >= pre) errUnderflow
  (k (post - pre)).emit (AccountView.dataPtr outAcc) (pure ())

private theorem wordStores_eq_fold (p : Ptr) (fs : Contract.Words) (tail : SolanaM Unit)
    (w : SvmState) :
    wordStores p fs tail w = tail (Contract.writeWords p w fs) := by
  induction fs generalizing w with
  | nil => rfl
  | cons _ _ ih => exact ih _

/-- Exact `iff` characterization of `deltaAfter`: succeeds iff `cpi` succeeds from `mid` to
    `postCpi`, `acct` passes post-CPI owner and `minLen` checks in `postCpi`, the post-CPI
    word at `(acct, off)` is `≥` the pre-CPI word in `mid`, and `final` equals applying
    `k (post - pre)` to `outAcc`'s data buffer in `postCpi`. -/
theorem deltaAfter_ok_iff (acct : AccountView) (off expectedOwner minLen : UInt64)
    (outAcc : AccountView) (cpi : SolanaM Unit) (k : UInt64 → LeanSVM.Writes)
    (errPost errUnderflow : UInt64) (mid final : SvmState) :
    deltaAfter acct off expectedOwner minLen outAcc cpi k errPost errUnderflow mid = .ok () final ↔
      ∃ postCpi,
        let pre := mid.readU64 (AccountView.dataPtr acct + off)
        let post := postCpi.readU64 (AccountView.dataPtr acct + off)
        let delta := post - pre
        cpi mid = .ok () postCpi ∧
        readPubkey postCpi (AccountView.ownerPtr acct) = readPubkey postCpi expectedOwner ∧
        postCpi.readU64 (acct + ABI.accDataLenOffset) ≥ minLen ∧
        pre ≤ post ∧
        delta.toNat + pre.toNat = post.toNat ∧
        final = Contract.writeWords (AccountView.dataPtr outAcc) postCpi (k delta).words := by
  unfold deltaAfter
  constructor
  · intro h
    simp only [Bind.bind, SolanaM.bind, loadU64, rawLoadU64] at h
    cases hCpi : cpi mid with
    | err _ _ => simp [hCpi] at h
    | ok u postCpi =>
      cases u
      simp only [hCpi] at h
      rcases (bind_ok_iff ..).mp h with ⟨retLen, s1, hPostChk, hRest1⟩
      obtain ⟨rfl, hOwn, hLen, _⟩ := (requirePostCpiAccount_ok_iff ..).mp hPostChk
      rcases (bind_ok_iff ..).mp hRest1 with ⟨_, s2, hReq, hEmit⟩
      obtain ⟨hGe, rfl⟩ := (require_ok_iff ..).mp hReq
      have hLe : mid.readU64 (AccountView.dataPtr acct + off) ≤
          s2.readU64 (AccountView.dataPtr acct + off) := of_decide_eq_true hGe
      rw [congrFun ((k _).valid (AccountView.dataPtr outAcc) (pure ())) s2,
        wordStores_eq_fold] at hEmit
      obtain ⟨_, hFin⟩ := (pure_ok_iff ..).mp hEmit
      refine ⟨s2, rfl, hOwn, hLen, hLe, ?_, hFin⟩
      rw [UInt64.toNat_sub_of_le _ _ hLe]
      exact Nat.sub_add_cancel (UInt64.le_iff_toNat_le.mp hLe)
  · rintro ⟨postCpi, hCpi, hOwn, hLen, hLe, _, hFin⟩
    have hChk := (requirePostCpiAccount_ok_iff acct expectedOwner minLen errPost
      (postCpi.readU64 (acct + ABI.accDataLenOffset)) postCpi postCpi).mpr
      ⟨rfl, hOwn, hLen, rfl⟩
    simp only [Bind.bind, SolanaM.bind, loadU64, rawLoadU64, hCpi, hChk, SolanaM.require,
      decide_eq_true hLe, ↓reduceIte, SolanaM.pure]
    rw [congrFun ((k _).valid (AccountView.dataPtr outAcc) (pure ())) postCpi,
      wordStores_eq_fold, hFin]
    rfl

/-- Rejection when post-CPI `owner` of `acct` does not match `expectedOwner`. -/
theorem deltaAfter_rejects_bad_owner (acct : AccountView) (off expectedOwner minLen : UInt64)
    (outAcc : AccountView) (cpi : SolanaM Unit) (k : UInt64 → LeanSVM.Writes)
    (errPost errUnderflow : UInt64) {mid postCpi : SvmState}
    (hCpi : cpi mid = .ok () postCpi)
    (hNe : readPubkey postCpi (AccountView.ownerPtr acct) ≠ readPubkey postCpi expectedOwner) :
    deltaAfter acct off expectedOwner minLen outAcc cpi k errPost errUnderflow mid =
      .err errPost postCpi := by
  unfold deltaAfter
  simp only [Bind.bind, SolanaM.bind, loadU64, rawLoadU64, hCpi,
    requirePostCpiAccount_reject_owner acct expectedOwner minLen errPost postCpi hNe]

/-- Rejection when post-CPI `dataLen` of `acct` was truncated below `minLen`. -/
theorem deltaAfter_rejects_truncated (acct : AccountView) (off expectedOwner minLen : UInt64)
    (outAcc : AccountView) (cpi : SolanaM Unit) (k : UInt64 → LeanSVM.Writes)
    (errPost errUnderflow : UInt64) {mid postCpi : SvmState}
    (hCpi : cpi mid = .ok () postCpi)
    (hOwn : readPubkey postCpi (AccountView.ownerPtr acct) = readPubkey postCpi expectedOwner)
    (hShort : ¬ (postCpi.readU64 (acct + ABI.accDataLenOffset) ≥ minLen)) :
    deltaAfter acct off expectedOwner minLen outAcc cpi k errPost errUnderflow mid =
      .err errPost postCpi := by
  unfold deltaAfter
  simp only [Bind.bind, SolanaM.bind, loadU64, rawLoadU64, hCpi,
    requirePostCpiAccount_reject_len acct expectedOwner minLen errPost postCpi hOwn hShort]

/-- Rejection when post-CPI balance decreased (`post < pre`), preventing unsigned wraparound. -/
theorem deltaAfter_rejects_underflow (acct : AccountView) (off expectedOwner minLen : UInt64)
    (outAcc : AccountView) (cpi : SolanaM Unit) (k : UInt64 → LeanSVM.Writes)
    (errPost errUnderflow : UInt64) {mid postCpi : SvmState}
    (hCpi : cpi mid = .ok () postCpi)
    (hOwn : readPubkey postCpi (AccountView.ownerPtr acct) = readPubkey postCpi expectedOwner)
    (hLen : postCpi.readU64 (acct + ABI.accDataLenOffset) ≥ minLen)
    (hLt : ¬ (postCpi.readU64 (AccountView.dataPtr acct + off) ≥
      mid.readU64 (AccountView.dataPtr acct + off))) :
    deltaAfter acct off expectedOwner minLen outAcc cpi k errPost errUnderflow mid =
      .err errUnderflow postCpi := by
  unfold deltaAfter
  have hChk := (requirePostCpiAccount_ok_iff acct expectedOwner minLen errPost
    (postCpi.readU64 (acct + ABI.accDataLenOffset)) postCpi postCpi).mpr
    ⟨rfl, hOwn, hLen, rfl⟩
  simp only [Bind.bind, SolanaM.bind, loadU64, rawLoadU64, hCpi, hChk, SolanaM.require,
    decide_eq_false hLt, Bool.false_eq_true, ↓reduceIte, SolanaM.fail]

/-! ### 2. `CpiUpdate2.withDelta` Combinator & Handler-Level Theorems -/

/-- Transform a `Query.CpiUpdate2` by wrapping its `after` CPI with a pre-CPI read at `(acct, off)`,
    a post-CPI `requirePostCpiAccount` (`#33`) check, a post-CPI read at `(acct, off)`, an
    underflow check `post >= pre`, and post-CPI writes `k a slot b (post - pre)` into `outSlot`. -/
@[inline] def _root_.LeanSVM.Verify.Query.CpiUpdate2.withDelta {ι α β : Type} {len : UInt64}
    (u : Query.CpiUpdate2 ι len α β) (acct : ι) (off : UInt64)
    (expectedOwner : Query.Key ι) (minLen : UInt64)
    (k : α → UInt64 → β → UInt64 → LeanSVM.Writes)
    (outSlot : ι := u.first)
    (errPost : UInt64 := Err.invalidAccountData)
    (errUnderflow : UInt64 := Err.insufficientFunds) :
    Query.CpiUpdate2 ι len α β :=
  { u with
    after := fun a slot b p =>
      deltaAfter (p.slot acct) off (expectedOwner.ptr p) minLen (p.slot outSlot)
        (u.after a slot b p) (k a slot b) errPost errUnderflow }

theorem CpiUpdate2.withDelta_eval {ι α β : Type} {len : UInt64}
    (u : Query.CpiUpdate2 ι len α β) (acct : ι) (off : UInt64)
    (expectedOwner : Query.Key ι) (minLen : UInt64)
    (k : α → UInt64 → β → UInt64 → LeanSVM.Writes)
    (outSlot : ι) (errPost errUnderflow : UInt64)
    (x : Query.Inputs ι) (slot : UInt64) :
    (u.withDelta acct off expectedOwner minLen k outSlot errPost errUnderflow).eval x slot =
      u.eval x slot := rfl

theorem CpiUpdate2.withDelta_bounded {ι α β : Type} {len : UInt64}
    (u : Query.CpiUpdate2 ι len α β) (acct : ι) (off : UInt64)
    (expectedOwner : Query.Key ι) (minLen : UInt64)
    (k : α → UInt64 → β → UInt64 → LeanSVM.Writes)
    (outSlot : ι) (errPost errUnderflow : UInt64) :
    (u.withDelta acct off expectedOwner minLen k outSlot errPost errUnderflow).Bounded ↔
      u.Bounded := Iff.rfl

theorem CpiUpdate2.withDelta_safe {ι α β : Type} {len : UInt64}
    (u : Query.CpiUpdate2 ι len α β) (acct : ι) (off : UInt64)
    (expectedOwner : Query.Key ι) (minLen : UInt64)
    (k : α → UInt64 → β → UInt64 → LeanSVM.Writes)
    (outSlot : ι) (errPost errUnderflow : UInt64) :
    (u.withDelta acct off expectedOwner minLen k outSlot errPost errUnderflow).Safe ↔
      u.Safe := Iff.rfl

/-- **Handler-Level Backward Soundness (`CpiUpdate2.withDelta_backward`)**:
    Whenever `(u.withDelta ...).run clock p s = .ok () final`, execution satisfies:
    1. `u.eval x slot = .ok (a, b, fs₁, fs₂)`,
    2. `mid` is the exact post-local-write state,
    3. `pre` is the exact `UInt64` at `(acct, off)` right before the CPI,
    4. `u.after a slot b p mid = .ok () postCpi`,
    5. `acct` passes post-CPI owner check and `PostCpiFits postCpi (p.slot acct) off.toNat 8`,
    6. `post` is the exact `UInt64` at `(acct, off)` right after the CPI with `pre ≤ post`,
    7. `delta = post - pre` with `delta.toNat + pre.toNat = post.toNat`, and
    8. `final` equals applying `(k a slot b delta).words` to `outSlot` in `postCpi`. -/
theorem CpiUpdate2.withDelta_backward {ι α β : Type} {len : UInt64}
    (u : Query.CpiUpdate2 ι len α β) (acct : ι) (off : UInt64)
    (expectedOwner : Query.Key ι) (minLen : UInt64)
    (k : α → UInt64 → β → UInt64 → LeanSVM.Writes)
    (outSlot : ι := u.first)
    (errPost : UInt64 := Err.invalidAccountData)
    (errUnderflow : UInt64 := Err.insufficientFunds)
    (bound : u.Bounded) (hOffFit : off.toNat + 8 ≤ minLen.toNat)
    {x : Query.Inputs ι} {p : Query.Cursor ι} {s w final : SvmState}
    {clock : SolanaM UInt64} {slot : UInt64}
    (packet : p.ix.len.toNat = x.ix.size)
    (reads : len.toNat ≤ x.ix.size → Query.Decodes len.toNat x p s)
    (time : clock s = .ok slot w)
    (hRun : (u.withDelta acct off expectedOwner minLen k outSlot errPost errUnderflow).run clock p s =
      .ok () final) :
    ∃ a b fs₁ fs₂ postCpi,
      let mid := Contract.writeWords (AccountView.dataPtr (p.slot u.second))
        (Contract.writeWords (AccountView.dataPtr (p.slot u.first)) w fs₁) fs₂
      let pre := mid.readU64 (AccountView.dataPtr (p.slot acct) + off)
      let post := postCpi.readU64 (AccountView.dataPtr (p.slot acct) + off)
      let delta := post - pre
      u.eval x slot = .ok (a, b, fs₁, fs₂) ∧
      u.after a slot b p mid = .ok () postCpi ∧
      readPubkey postCpi (AccountView.ownerPtr (p.slot acct)) =
        readPubkey postCpi (expectedOwner.ptr p) ∧
      PostCpiFits postCpi (p.slot acct) off.toNat 8 ∧
      pre ≤ post ∧
      delta.toNat + pre.toNat = post.toNat ∧
      final = Contract.writeWords (AccountView.dataPtr (p.slot outSlot)) postCpi
        (k a slot b delta).words := by
  let u' := u.withDelta acct off expectedOwner minLen k outSlot errPost errUnderflow
  have perf := u'.performs bound packet reads time
  cases hEv : u.eval x slot with
  | error e =>
    have hEv' : u'.eval x slot = .error e := hEv
    rw [hEv'] at perf
    obtain ⟨t', hErr⟩ := perf
    rw [hRun] at hErr
    cases hErr
  | ok r =>
    obtain ⟨a, b, fs₁, fs₂⟩ := r
    have hEv' : u'.eval x slot = .ok (a, b, fs₁, fs₂) := hEv
    rw [hEv'] at perf
    dsimp only [Query.CpiUpdate2.Performs] at perf
    rw [wordStores_eq_fold, wordStores_eq_fold, hRun] at perf
    have hDelta : deltaAfter (p.slot acct) off (expectedOwner.ptr p) minLen (p.slot outSlot)
        (u.after a slot b p) (k a slot b) errPost errUnderflow
        (Contract.writeWords (AccountView.dataPtr (p.slot u.second))
          (Contract.writeWords (AccountView.dataPtr (p.slot u.first)) w fs₁) fs₂) = .ok () final :=
      perf.symm
    obtain ⟨postCpi, hCpi, hOwn, hLen, hLe, hAdd, hFin⟩ := (deltaAfter_ok_iff ..).mp hDelta
    have hFits : PostCpiFits postCpi (p.slot acct) off.toNat 8 :=
      Nat.le_trans hOffFit (UInt64.le_iff_toNat_le.mp hLen)
    exact ⟨a, b, fs₁, fs₂, postCpi, rfl, hCpi, hOwn, hFits, hLe, hAdd, hFin⟩

/-- **Handler-Level Forward Execution (`CpiUpdate2.withDelta_forward`)**:
    Given `u.eval x slot = .ok (a, b, fs₁, fs₂)`, a CPI transition `u.after a slot b p mid = .ok () postCpi`,
    valid post-CPI owner and length on `acct`, and `pre ≤ post`, `(u.withDelta ...).run clock p s`
    succeeds with the exact post-CPI state `Contract.writeWords ... (k a slot b (post - pre)).words`. -/
theorem CpiUpdate2.withDelta_forward {ι α β : Type} {len : UInt64}
    (u : Query.CpiUpdate2 ι len α β) (acct : ι) (off : UInt64)
    (expectedOwner : Query.Key ι) (minLen : UInt64)
    (k : α → UInt64 → β → UInt64 → LeanSVM.Writes)
    (outSlot : ι := u.first)
    (errPost : UInt64 := Err.invalidAccountData)
    (errUnderflow : UInt64 := Err.insufficientFunds)
    (bound : u.Bounded)
    {x : Query.Inputs ι} {p : Query.Cursor ι} {s w postCpi : SvmState}
    {clock : SolanaM UInt64} {slot : UInt64} {a : α} {b : β} {fs₁ fs₂ : Contract.Words}
    (packet : p.ix.len.toNat = x.ix.size)
    (reads : len.toNat ≤ x.ix.size → Query.Decodes len.toNat x p s)
    (time : clock s = .ok slot w)
    (hEv : u.eval x slot = .ok (a, b, fs₁, fs₂))
    (hCpi : u.after a slot b p
      (Contract.writeWords (AccountView.dataPtr (p.slot u.second))
        (Contract.writeWords (AccountView.dataPtr (p.slot u.first)) w fs₁) fs₂) = .ok () postCpi)
    (hOwn : readPubkey postCpi (AccountView.ownerPtr (p.slot acct)) =
      readPubkey postCpi (expectedOwner.ptr p))
    (hLen : postCpi.readU64 (p.slot acct + ABI.accDataLenOffset) ≥ minLen)
    (hLe : (Contract.writeWords (AccountView.dataPtr (p.slot u.second))
        (Contract.writeWords (AccountView.dataPtr (p.slot u.first)) w fs₁) fs₂).readU64
        (AccountView.dataPtr (p.slot acct) + off) ≤
      postCpi.readU64 (AccountView.dataPtr (p.slot acct) + off)) :
    let mid := Contract.writeWords (AccountView.dataPtr (p.slot u.second))
      (Contract.writeWords (AccountView.dataPtr (p.slot u.first)) w fs₁) fs₂
    let delta := postCpi.readU64 (AccountView.dataPtr (p.slot acct) + off) -
      mid.readU64 (AccountView.dataPtr (p.slot acct) + off)
    (u.withDelta acct off expectedOwner minLen k outSlot errPost errUnderflow).run clock p s =
      .ok () (Contract.writeWords (AccountView.dataPtr (p.slot outSlot)) postCpi
        (k a slot b delta).words) := by
  let u' := u.withDelta acct off expectedOwner minLen k outSlot errPost errUnderflow
  have perf := u'.performs bound packet reads time
  have hEv' : u'.eval x slot = .ok (a, b, fs₁, fs₂) := hEv
  rw [hEv'] at perf
  dsimp only [Query.CpiUpdate2.Performs] at perf
  rw [wordStores_eq_fold, wordStores_eq_fold] at perf
  have hAdd :
      (postCpi.readU64 (AccountView.dataPtr (p.slot acct) + off) -
        (Contract.writeWords (AccountView.dataPtr (p.slot u.second))
          (Contract.writeWords (AccountView.dataPtr (p.slot u.first)) w fs₁) fs₂).readU64
          (AccountView.dataPtr (p.slot acct) + off)).toNat +
      ((Contract.writeWords (AccountView.dataPtr (p.slot u.second))
        (Contract.writeWords (AccountView.dataPtr (p.slot u.first)) w fs₁) fs₂).readU64
        (AccountView.dataPtr (p.slot acct) + off)).toNat =
      (postCpi.readU64 (AccountView.dataPtr (p.slot acct) + off)).toNat := by
    rw [UInt64.toNat_sub_of_le _ _ hLe]
    exact Nat.sub_add_cancel (UInt64.le_iff_toNat_le.mp hLe)
  have hDelta := (deltaAfter_ok_iff (p.slot acct) off (expectedOwner.ptr p) minLen
    (p.slot outSlot) (u.after a slot b p) (k a slot b) errPost errUnderflow
    (Contract.writeWords (AccountView.dataPtr (p.slot u.second))
      (Contract.writeWords (AccountView.dataPtr (p.slot u.first)) w fs₁) fs₂)
    (Contract.writeWords (AccountView.dataPtr (p.slot outSlot)) postCpi
      (k a slot b (postCpi.readU64 (AccountView.dataPtr (p.slot acct) + off) -
        (Contract.writeWords (AccountView.dataPtr (p.slot u.second))
          (Contract.writeWords (AccountView.dataPtr (p.slot u.first)) w fs₁) fs₂).readU64
          (AccountView.dataPtr (p.slot acct) + off))).words)).mpr
    ⟨postCpi, hCpi, hOwn, hLen, hLe, hAdd, rfl⟩
  exact perf.trans hDelta

/-- **Handler-Level Underflow Rejection (`CpiUpdate2.withDelta_rejects_underflow`)**:
    If `post < pre` after the CPI, `(u.withDelta ...).run` returns `.err errUnderflow postCpi`
    and never executes the writeback `k`. -/
theorem CpiUpdate2.withDelta_rejects_underflow {ι α β : Type} {len : UInt64}
    (u : Query.CpiUpdate2 ι len α β) (acct : ι) (off : UInt64)
    (expectedOwner : Query.Key ι) (minLen : UInt64)
    (k : α → UInt64 → β → UInt64 → LeanSVM.Writes)
    (outSlot : ι := u.first)
    (errPost : UInt64 := Err.invalidAccountData)
    (errUnderflow : UInt64 := Err.insufficientFunds)
    (bound : u.Bounded)
    {x : Query.Inputs ι} {p : Query.Cursor ι} {s w postCpi : SvmState}
    {clock : SolanaM UInt64} {slot : UInt64} {a : α} {b : β} {fs₁ fs₂ : Contract.Words}
    (packet : p.ix.len.toNat = x.ix.size)
    (reads : len.toNat ≤ x.ix.size → Query.Decodes len.toNat x p s)
    (time : clock s = .ok slot w)
    (hEv : u.eval x slot = .ok (a, b, fs₁, fs₂))
    (hCpi : u.after a slot b p
      (Contract.writeWords (AccountView.dataPtr (p.slot u.second))
        (Contract.writeWords (AccountView.dataPtr (p.slot u.first)) w fs₁) fs₂) = .ok () postCpi)
    (hOwn : readPubkey postCpi (AccountView.ownerPtr (p.slot acct)) =
      readPubkey postCpi (expectedOwner.ptr p))
    (hLen : postCpi.readU64 (p.slot acct + ABI.accDataLenOffset) ≥ minLen)
    (hLt : ¬ (postCpi.readU64 (AccountView.dataPtr (p.slot acct) + off) ≥
      (Contract.writeWords (AccountView.dataPtr (p.slot u.second))
        (Contract.writeWords (AccountView.dataPtr (p.slot u.first)) w fs₁) fs₂).readU64
        (AccountView.dataPtr (p.slot acct) + off))) :
    (u.withDelta acct off expectedOwner minLen k outSlot errPost errUnderflow).run clock p s =
      .err errUnderflow postCpi := by
  let u' := u.withDelta acct off expectedOwner minLen k outSlot errPost errUnderflow
  have perf := u'.performs bound packet reads time
  have hEv' : u'.eval x slot = .ok (a, b, fs₁, fs₂) := hEv
  rw [hEv'] at perf
  dsimp only [Query.CpiUpdate2.Performs] at perf
  rw [wordStores_eq_fold, wordStores_eq_fold] at perf
  exact perf.trans (deltaAfter_rejects_underflow _ _ _ _ _ _ _ _ _ hCpi hOwn hLen hLt)

/-- **Fee-on-Transfer Safety Theorem (`measured_delta_net_of_fee`)**:
    When a Token-2022 transfer withholds `fee ≤ requested` so that `post.toNat = pre.toNat +
    (requested.toNat - fee.toNat)` (no u64 overflow), the measured `delta = post - pre` equals
    the net amount `requested - fee` (strictly `< requested` whenever `fee > 0`) — never the
    gross requested amount! -/
theorem measured_delta_net_of_fee {pre post requested fee : UInt64}
    (hFeeLe : fee ≤ requested)
    (hNet : post.toNat = pre.toNat + (requested.toNat - fee.toNat)) :
    pre ≤ post ∧ post - pre = requested - fee ∧
    (0 < fee.toNat → (post - pre).toNat < requested.toNat) := by
  have hFeeNat : fee.toNat ≤ requested.toNat := UInt64.le_iff_toNat_le.mp hFeeLe
  have hPreLe : pre ≤ post := UInt64.le_iff_toNat_le.mpr (by omega)
  have hSub : (post - pre).toNat = (requested - fee).toNat := by
    rw [UInt64.toNat_sub_of_le _ _ hPreLe, UInt64.toNat_sub_of_le _ _ hFeeLe]
    omega
  refine ⟨hPreLe, UInt64.toNat_inj.mp hSub, fun hPos => ?_⟩
  rw [hSub, UInt64.toNat_sub_of_le _ _ hFeeLe]
  omega

/-! ### 3. `VerifiedCpiHandler2.withDelta` Wrapper -/

/-- Lift `CpiUpdate2.withDelta` directly onto `VerifiedCpiHandler2`. -/
@[inline] def _root_.LeanSVM.Verify.VerifiedCpiHandler.VerifiedCpiHandler2.withDelta
    {ι α β : Type} {len : UInt64}
    (h : VerifiedCpiHandler2 ι len α β) (acct : ι) (off : UInt64)
    (expectedOwner : Query.Key ι) (minLen : UInt64)
    (k : α → UInt64 → β → UInt64 → LeanSVM.Writes)
    (outSlot : ι := h.first)
    (errPost : UInt64 := Err.invalidAccountData)
    (errUnderflow : UInt64 := Err.insufficientFunds) :
    VerifiedCpiHandler2 ι len α β :=
  { h with
    after := fun a slot b p =>
      deltaAfter (p.slot acct) off (expectedOwner.ptr p) minLen (p.slot outSlot)
        (h.after a slot b p) (k a slot b) errPost errUnderflow }

theorem VerifiedCpiHandler2.withDelta_toCpiUpdate2 {ι α β : Type} {len : UInt64}
    (h : VerifiedCpiHandler2 ι len α β) (acct : ι) (off : UInt64)
    (expectedOwner : Query.Key ι) (minLen : UInt64)
    (k : α → UInt64 → β → UInt64 → LeanSVM.Writes)
    (outSlot : ι := h.first)
    (errPost : UInt64 := Err.invalidAccountData)
    (errUnderflow : UInt64 := Err.insufficientFunds) :
    (h.withDelta acct off expectedOwner minLen k outSlot errPost errUnderflow).toCpiUpdate2 =
      h.toCpiUpdate2.withDelta acct off expectedOwner minLen k outSlot errPost errUnderflow := rfl

theorem VerifiedCpiHandler2.withDelta_backward {ι α β : Type} {len : UInt64}
    (h : VerifiedCpiHandler2 ι len α β) (acct : ι) (off : UInt64)
    (expectedOwner : Query.Key ι) (minLen : UInt64)
    (k : α → UInt64 → β → UInt64 → LeanSVM.Writes)
    (outSlot : ι := h.first)
    (errPost : UInt64 := Err.invalidAccountData)
    (errUnderflow : UInt64 := Err.insufficientFunds)
    (bound : h.toCpiUpdate2.Bounded) (hOffFit : off.toNat + 8 ≤ minLen.toNat)
    {x : Query.Inputs ι} {p : Query.Cursor ι} {s w final : SvmState}
    {clock : SolanaM UInt64} {slot : UInt64}
    (packet : p.ix.len.toNat = x.ix.size)
    (reads : len.toNat ≤ x.ix.size → Query.Decodes len.toNat x p s)
    (time : clock s = .ok slot w)
    (hRun : (h.withDelta acct off expectedOwner minLen k outSlot errPost errUnderflow).run clock p s =
      .ok () final) :
    ∃ a b fs₁ fs₂ postCpi,
      let mid := Contract.writeWords (AccountView.dataPtr (p.slot h.second))
        (Contract.writeWords (AccountView.dataPtr (p.slot h.first)) w fs₁) fs₂
      let pre := mid.readU64 (AccountView.dataPtr (p.slot acct) + off)
      let post := postCpi.readU64 (AccountView.dataPtr (p.slot acct) + off)
      let delta := post - pre
      h.eval x slot = .ok (a, b, fs₁, fs₂) ∧
      h.after a slot b p mid = .ok () postCpi ∧
      readPubkey postCpi (AccountView.ownerPtr (p.slot acct)) =
        readPubkey postCpi (expectedOwner.ptr p) ∧
      PostCpiFits postCpi (p.slot acct) off.toNat 8 ∧
      pre ≤ post ∧
      delta.toNat + pre.toNat = post.toNat ∧
      final = Contract.writeWords (AccountView.dataPtr (p.slot outSlot)) postCpi
        (k a slot b delta).words :=
  CpiUpdate2.withDelta_backward h.toCpiUpdate2 acct off expectedOwner minLen k outSlot
    errPost errUnderflow bound hOffFit packet reads time hRun

theorem VerifiedCpiHandler2.withDelta_forward {ι α β : Type} {len : UInt64}
    (h : VerifiedCpiHandler2 ι len α β) (acct : ι) (off : UInt64)
    (expectedOwner : Query.Key ι) (minLen : UInt64)
    (k : α → UInt64 → β → UInt64 → LeanSVM.Writes)
    (outSlot : ι := h.first)
    (errPost : UInt64 := Err.invalidAccountData)
    (errUnderflow : UInt64 := Err.insufficientFunds)
    (bound : h.toCpiUpdate2.Bounded)
    {x : Query.Inputs ι} {p : Query.Cursor ι} {s w postCpi : SvmState}
    {clock : SolanaM UInt64} {slot : UInt64} {a : α} {b : β} {fs₁ fs₂ : Contract.Words}
    (packet : p.ix.len.toNat = x.ix.size)
    (reads : len.toNat ≤ x.ix.size → Query.Decodes len.toNat x p s)
    (time : clock s = .ok slot w)
    (hEv : h.eval x slot = .ok (a, b, fs₁, fs₂))
    (hCpi : h.after a slot b p
      (Contract.writeWords (AccountView.dataPtr (p.slot h.second))
        (Contract.writeWords (AccountView.dataPtr (p.slot h.first)) w fs₁) fs₂) = .ok () postCpi)
    (hOwn : readPubkey postCpi (AccountView.ownerPtr (p.slot acct)) =
      readPubkey postCpi (expectedOwner.ptr p))
    (hLen : postCpi.readU64 (p.slot acct + ABI.accDataLenOffset) ≥ minLen)
    (hLe : (Contract.writeWords (AccountView.dataPtr (p.slot h.second))
        (Contract.writeWords (AccountView.dataPtr (p.slot h.first)) w fs₁) fs₂).readU64
        (AccountView.dataPtr (p.slot acct) + off) ≤
      postCpi.readU64 (AccountView.dataPtr (p.slot acct) + off)) :
    let mid := Contract.writeWords (AccountView.dataPtr (p.slot h.second))
      (Contract.writeWords (AccountView.dataPtr (p.slot h.first)) w fs₁) fs₂
    let delta := postCpi.readU64 (AccountView.dataPtr (p.slot acct) + off) -
      mid.readU64 (AccountView.dataPtr (p.slot acct) + off)
    (h.withDelta acct off expectedOwner minLen k outSlot errPost errUnderflow).run clock p s =
      .ok () (Contract.writeWords (AccountView.dataPtr (p.slot outSlot)) postCpi
        (k a slot b delta).words) :=
  CpiUpdate2.withDelta_forward h.toCpiUpdate2 acct off expectedOwner minLen k outSlot
    errPost errUnderflow bound packet reads time hEv hCpi hOwn hLen hLe

/-- **Cross-Program Audit Promise + Measured Credit Bridge (`CpiUpdate2.withDelta_with_callee_promise`)**:
    Composes `CpiUpdate2.withDelta` with ANY callee CPI audit promise `calleePromise`
    (such as `BoundCpiSpecExt.toAfter_with_callee` instantiated with Core Audit's
    `ClaimRewardBooksAndAuth` for Reward `StartEpoch`): exports BOTH the callee promise AND
    the exact measured credit `delta = post - pre` written into `outSlot`! -/
theorem CpiUpdate2.withDelta_with_callee_promise {ι α β : Type} {len : UInt64}
    (u : Query.CpiUpdate2 ι len α β) (acct : ι) (off : UInt64)
    (expectedOwner : Query.Key ι) (minLen : UInt64)
    (k : α → UInt64 → β → UInt64 → LeanSVM.Writes)
    (calleePromise : α → UInt64 → β → SvmState → SvmState → Prop)
    (outSlot : ι := u.first)
    (errPost : UInt64 := Err.invalidAccountData)
    (errUnderflow : UInt64 := Err.insufficientFunds)
    (bound : u.Bounded) (hOffFit : off.toNat + 8 ≤ minLen.toNat)
    {x : Query.Inputs ι} {p : Query.Cursor ι} {s w final : SvmState}
    {clock : SolanaM UInt64} {slot : UInt64}
    (packet : p.ix.len.toNat = x.ix.size)
    (reads : len.toNat ≤ x.ix.size → Query.Decodes len.toNat x p s)
    (time : clock s = .ok slot w)
    (hProm : ∀ a b mid postCpi,
      u.after a slot b p mid = .ok () postCpi → calleePromise a slot b mid postCpi)
    (hRun : (u.withDelta acct off expectedOwner minLen k outSlot errPost errUnderflow).run clock p s =
      .ok () final) :
    ∃ a b fs₁ fs₂ postCpi,
      let mid := Contract.writeWords (AccountView.dataPtr (p.slot u.second))
        (Contract.writeWords (AccountView.dataPtr (p.slot u.first)) w fs₁) fs₂
      let pre := mid.readU64 (AccountView.dataPtr (p.slot acct) + off)
      let post := postCpi.readU64 (AccountView.dataPtr (p.slot acct) + off)
      let delta := post - pre
      u.eval x slot = .ok (a, b, fs₁, fs₂) ∧
      calleePromise a slot b mid postCpi ∧
      readPubkey postCpi (AccountView.ownerPtr (p.slot acct)) =
        readPubkey postCpi (expectedOwner.ptr p) ∧
      PostCpiFits postCpi (p.slot acct) off.toNat 8 ∧
      pre ≤ post ∧
      delta.toNat + pre.toNat = post.toNat ∧
      final = Contract.writeWords (AccountView.dataPtr (p.slot outSlot)) postCpi
        (k a slot b delta).words := by
  obtain ⟨a, b, fs₁, fs₂, postCpi, hEv, hCpi, hOwn, hFits, hLe, hAdd, hFin⟩ :=
    CpiUpdate2.withDelta_backward u acct off expectedOwner minLen k outSlot errPost errUnderflow
      bound hOffFit packet reads time hRun
  exact ⟨a, b, fs₁, fs₂, postCpi, hEv, hProm a b _ postCpi hCpi, hOwn, hFits, hLe, hAdd, hFin⟩

/-- Direct wrapper of `CpiUpdate2.withDelta_with_callee_promise` for `VerifiedCpiHandler2`. -/
theorem VerifiedCpiHandler2.withDelta_with_callee_promise {ι α β : Type} {len : UInt64}
    (h : VerifiedCpiHandler2 ι len α β) (acct : ι) (off : UInt64)
    (expectedOwner : Query.Key ι) (minLen : UInt64)
    (k : α → UInt64 → β → UInt64 → LeanSVM.Writes)
    (calleePromise : α → UInt64 → β → SvmState → SvmState → Prop)
    (outSlot : ι := h.first)
    (errPost : UInt64 := Err.invalidAccountData)
    (errUnderflow : UInt64 := Err.insufficientFunds)
    (bound : h.toCpiUpdate2.Bounded) (hOffFit : off.toNat + 8 ≤ minLen.toNat)
    {x : Query.Inputs ι} {p : Query.Cursor ι} {s w final : SvmState}
    {clock : SolanaM UInt64} {slot : UInt64}
    (packet : p.ix.len.toNat = x.ix.size)
    (reads : len.toNat ≤ x.ix.size → Query.Decodes len.toNat x p s)
    (time : clock s = .ok slot w)
    (hProm : ∀ a b mid postCpi,
      h.after a slot b p mid = .ok () postCpi → calleePromise a slot b mid postCpi)
    (hRun : (h.withDelta acct off expectedOwner minLen k outSlot errPost errUnderflow).run clock p s =
      .ok () final) :
    ∃ a b fs₁ fs₂ postCpi,
      let mid := Contract.writeWords (AccountView.dataPtr (p.slot h.second))
        (Contract.writeWords (AccountView.dataPtr (p.slot h.first)) w fs₁) fs₂
      let pre := mid.readU64 (AccountView.dataPtr (p.slot acct) + off)
      let post := postCpi.readU64 (AccountView.dataPtr (p.slot acct) + off)
      let delta := post - pre
      h.eval x slot = .ok (a, b, fs₁, fs₂) ∧
      calleePromise a slot b mid postCpi ∧
      readPubkey postCpi (AccountView.ownerPtr (p.slot acct)) =
        readPubkey postCpi (expectedOwner.ptr p) ∧
      PostCpiFits postCpi (p.slot acct) off.toNat 8 ∧
      pre ≤ post ∧
      delta.toNat + pre.toNat = post.toNat ∧
      final = Contract.writeWords (AccountView.dataPtr (p.slot outSlot)) postCpi
        (k a slot b delta).words :=
  CpiUpdate2.withDelta_with_callee_promise h.toCpiUpdate2 acct off expectedOwner minLen k
    calleePromise outSlot errPost errUnderflow bound hOffFit packet reads time hProm hRun

end LeanSVM.Verify.DslCpiWithDelta

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslCpiWithDelta."
