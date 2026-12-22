import LeanSVM.Verify.DslTrailAndMatcherExt

/-!
# LeanSVM.Verify.DslCpiPostCheck

Reusable post-CPI account `fits` & owner re-check combinators for CPI-then-read paths
(`lean-svm#128` Blocker `#33`, e.g. Core Op 23 `TradeWithMatcher` reading a matcher reply after CPI):
- Never relies on pre-CPI account length or pre-CPI owner: after an untrusted CPI (`hCpi`),
  `requirePostCpiAccount` re-reads BOTH `acc.owner` and `acc.dataLen` from the **post-CPI** state
  `mid` and verifies `acc.owner == expectedOwner` and `minLen ≤ acc.dataLen`.
- `postCpiFits_of_check` re-establishes boundedness (`off + width ≤ postLen.toNat`) and
  `Contract.Fits postLen.toNat ws` directly on the **post-CPI** `dataLen`, even under arbitrary
  `hCpi` that may resize or fail to preserve pre-CPI length.
- `readPostCpiU64` / `readPostCpiQuote` + `matcherCpi_postCheck_backward` and
  `matcherCpi_postCheck_forward` bridge post-CPI `owner` & `dataLen` re-checks with
  `MatcherAssumption` and bounded post-CPI reads under arbitrary `hCpi`.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslCpiPostCheck

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslEvent LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.DslTrailAndMatcher LeanSVM.Verify.DslTrailAndMatcherExt

/-! ### 1. Post-CPI Account Owner & Length Re-Check Combinator -/

private theorem pubkeyEq_eval_local (a b : Ptr) (s : SvmState) :
    pubkeyEq a b s = .ok (decide (readPubkey s a = readPubkey s b)) s := by
  have hBool :
      (if (s.readU64 a != s.readU64 b) = true then false
       else if (s.readU64 (a + 8) != s.readU64 (b + 8)) = true then false
       else if (s.readU64 (a + 16) != s.readU64 (b + 16)) = true then false
       else s.readU64 (a + 24) == s.readU64 (b + 24)) =
      decide (readPubkey s a = readPubkey s b) := by
    unfold readPubkey
    by_cases h0 : s.readU64 a = s.readU64 b
    · by_cases h1 : s.readU64 (a + 8) = s.readU64 (b + 8)
      · by_cases h2 : s.readU64 (a + 16) = s.readU64 (b + 16)
        · by_cases h3 : s.readU64 (a + 24) = s.readU64 (b + 24)
          · simp [h0, h1, h2, h3]
          · simp only [h0, h1, h2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
              beq_eq_false_iff_ne.mpr h3]
            exact (decide_eq_false fun h => h3 (congrArg Pubkey.w3 h)).symm
        · simp only [h0, h1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
            bne_iff_ne.mpr h2]
          exact (decide_eq_false fun h => h2 (congrArg Pubkey.w2 h)).symm
      · simp only [h0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bne_iff_ne.mpr h1]
        exact (decide_eq_false fun h => h1 (congrArg Pubkey.w1 h)).symm
    · simp only [bne_iff_ne.mpr h0, ↓reduceIte]
      exact (decide_eq_false fun h => h0 (congrArg Pubkey.w0 h)).symm
  rw [← hBool]
  unfold pubkeyEq
  simp only [rawLoadU64, Bind.bind, SolanaM.bind, Pure.pure]
  split
  · rfl
  · simp only [rawLoadU64, SolanaM.bind]
    split
    · rfl
    · simp only [rawLoadU64, SolanaM.bind]
      split
      · rfl
      · rfl

private theorem bind_ok_of_eq_local {α β : Type} {m : SolanaM α} {k : α → SolanaM β}
    {s s' : SvmState} {a : α} {b : β} (hm : m s = .ok a s) (h : (m >>= k) s = .ok b s') :
    k a s = .ok b s' := by
  simpa [Bind.bind, SolanaM.bind, hm] using h

private theorem require_bind_ok_local {β : Type} {cond : Bool} {err : UInt64}
    {k : Unit → SolanaM β} {s s' : SvmState} {b : β}
    (h : (SolanaM.require cond err >>= k) s = .ok b s') :
    cond = true ∧ k () s = .ok b s' := by
  cases cond with
  | false => simp [SolanaM.require, SolanaM.fail, Bind.bind, SolanaM.bind] at h
  | true => exact ⟨rfl, by simpa [SolanaM.require, SolanaM.pure, Bind.bind, SolanaM.bind] using h⟩

/-- Re-verify BOTH `acc.owner == expectedOwner` and `acc.dataLen ≥ minLen` on the **post-CPI**
    state, returning the verified post-CPI `dataLen`. Always reads live post-CPI header fields
    rather than trusting pre-CPI length or ownership.

    It does not check that the account still holds lamports. -/
@[inline] def requirePostCpiAccount (acc : AccountView) (expectedOwner : Ptr)
    (minLen : UInt64) (err : UInt64 := Err.invalidAccountData) : SolanaM UInt64 :=
  pubkeyEq (AccountView.ownerPtr acc) expectedOwner >>= fun ownOk =>
    SolanaM.require ownOk err >>= fun _ =>
      AccountView.dataLen acc >>= fun postLen =>
        SolanaM.require (postLen >= minLen) err >>= fun _ =>
          pure postLen

/-- Exact characterization of `requirePostCpiAccount`: succeeds iff the state is unchanged,
    post-CPI `acc.owner = expectedOwner`, post-CPI `acc.dataLen ≥ minLen`, and the returned
    length equals post-CPI `acc.dataLen`. -/
theorem requirePostCpiAccount_ok_iff (acc : AccountView) (expectedOwner minLen err retLen : UInt64)
    (mid mid' : SvmState) :
    requirePostCpiAccount acc expectedOwner minLen err mid = .ok retLen mid' ↔
      mid' = mid ∧
      readPubkey mid (AccountView.ownerPtr acc) = readPubkey mid expectedOwner ∧
      mid.readU64 (acc + ABI.accDataLenOffset) ≥ minLen ∧
      retLen = mid.readU64 (acc + ABI.accDataLenOffset) := by
  constructor
  · intro h
    unfold requirePostCpiAccount at h
    have h1 := bind_ok_of_eq_local (pubkeyEq_eval_local (AccountView.ownerPtr acc) expectedOwner mid) h
    obtain ⟨hOwnB, h2⟩ := require_bind_ok_local h1
    have h3 := bind_ok_of_eq_local (m := AccountView.dataLen acc) rfl h2
    obtain ⟨hLenB, h4⟩ := require_bind_ok_local h3
    obtain ⟨hRet, rfl⟩ := (pure_ok_iff ..).mp h4
    exact ⟨rfl, of_decide_eq_true hOwnB, of_decide_eq_true hLenB, hRet⟩
  · rintro ⟨rfl, hOwn, hLen, rfl⟩
    simp only [requirePostCpiAccount, AccountView.dataLen, rawLoadU64, Bind.bind, SolanaM.bind,
      Pure.pure, SolanaM.pure, SolanaM.require, pubkeyEq_eval_local, hOwn, hLen, decide_true, ↓reduceIte]

/-- Rejection when post-CPI `owner` does not match `expectedOwner`. -/
theorem requirePostCpiAccount_reject_owner (acc : AccountView) (expectedOwner minLen err : UInt64)
    (mid : SvmState)
    (hNe : readPubkey mid (AccountView.ownerPtr acc) ≠ readPubkey mid expectedOwner) :
    requirePostCpiAccount acc expectedOwner minLen err mid = .err err mid := by
  simp only [requirePostCpiAccount, Bind.bind, SolanaM.bind, pubkeyEq_eval_local, hNe, decide_false,
    SolanaM.require, SolanaM.fail, Bool.false_eq_true, ↓reduceIte]

/-- Rejection when post-CPI `dataLen < minLen` (e.g. an adversarial callee truncated the account!). -/
theorem requirePostCpiAccount_reject_len (acc : AccountView) (expectedOwner minLen err : UInt64)
    (mid : SvmState)
    (hOwn : readPubkey mid (AccountView.ownerPtr acc) = readPubkey mid expectedOwner)
    (hShort : ¬ (mid.readU64 (acc + ABI.accDataLenOffset) ≥ minLen)) :
    requirePostCpiAccount acc expectedOwner minLen err mid = .err err mid := by
  simp only [requirePostCpiAccount, AccountView.dataLen, rawLoadU64, Bind.bind, SolanaM.bind,
    pubkeyEq_eval_local, hOwn, decide_true, SolanaM.require, SolanaM.fail, SolanaM.pure,
    decide_eq_false hShort, Bool.false_eq_true, ↓reduceIte]

/-! ### 2. Post-CPI `fits` Re-Establishment (`postCpiFits_of_check`) -/

/-- Post-CPI read-bound predicate: offset `off` with byte width `width` fits inside the **post-CPI**
    `dataLen` of `acc` in state `mid`. -/
def PostCpiFits (mid : SvmState) (acc : AccountView) (off width : Nat) : Prop :=
  off + width ≤ (mid.readU64 (acc + ABI.accDataLenOffset)).toNat

/-- Re-establish `PostCpiFits` directly from a passing `requirePostCpiAccount` check on **post-CPI**
    state `mid`, independent of pre-CPI length or arbitrary callee behavior! -/
theorem postCpiFits_of_check {acc : AccountView} {expectedOwner minLen err retLen : UInt64}
    {mid mid' : SvmState} {off width : Nat}
    (hCheck : requirePostCpiAccount acc expectedOwner minLen err mid = .ok retLen mid')
    (hWithin : off + width ≤ minLen.toNat) :
    PostCpiFits mid acc off width ∧
    readPubkey mid (AccountView.ownerPtr acc) = readPubkey mid expectedOwner ∧
    mid' = mid := by
  obtain ⟨hEq, hOwn, hLen, _⟩ := (requirePostCpiAccount_ok_iff ..).mp hCheck
  have hLenNat : minLen.toNat ≤ (mid.readU64 (acc + ABI.accDataLenOffset)).toNat :=
    UInt64.le_iff_toNat_le.mp hLen
  exact ⟨Nat.le_trans hWithin hLenNat, hOwn, hEq⟩

/-- Re-establish `Contract.Fits` for any word-list write `ws` directly on the **post-CPI** `dataLen`
    from a passing `requirePostCpiAccount` check. -/
theorem postCpiContractFits_of_check {acc : AccountView} {expectedOwner minLen err retLen : UInt64}
    {mid mid' : SvmState} {ws : Contract.Words}
    (hCheck : requirePostCpiAccount acc expectedOwner minLen err mid = .ok retLen mid')
    (hMinFits : Contract.Fits minLen.toNat ws) :
    Contract.Fits (mid.readU64 (acc + ABI.accDataLenOffset)).toNat ws := by
  obtain ⟨_, _, hLen, _⟩ := (requirePostCpiAccount_ok_iff ..).mp hCheck
  have hLenNat : minLen.toNat ≤ (mid.readU64 (acc + ABI.accDataLenOffset)).toNat :=
    UInt64.le_iff_toNat_le.mp hLen
  intro w hw
  have hW := hMinFits w hw
  omega

/-- Re-establish `PostCpiFits` for any `off + 8 ≤ minLen` when reading a post-CPI `UInt64` word. -/
@[inline] def readPostCpiU64 (acc : AccountView) (expectedOwner minLen off : UInt64)
    (err : UInt64 := Err.invalidAccountData) : SolanaM UInt64 :=
  requirePostCpiAccount acc expectedOwner minLen err >>= fun _ =>
    loadU64 (AccountView.dataPtr acc) off

theorem readPostCpiU64_ok_iff (acc : AccountView) (expectedOwner minLen off err v : UInt64)
    (mid mid' : SvmState) :
    readPostCpiU64 acc expectedOwner minLen off err mid = .ok v mid' ↔
      mid' = mid ∧
      readPubkey mid (AccountView.ownerPtr acc) = readPubkey mid expectedOwner ∧
      mid.readU64 (acc + ABI.accDataLenOffset) ≥ minLen ∧
      v = memReadU64 mid.mem (AccountView.dataPtr acc + off) := by
  constructor
  · intro h
    unfold readPostCpiU64 at h
    obtain ⟨retLen, s1, hChk, hLoad⟩ := (bind_ok_iff ..).mp h
    obtain ⟨hS1Eq, hOwn, hLen, _⟩ := (requirePostCpiAccount_ok_iff ..).mp hChk
    rw [hS1Eq] at hLoad
    simp only [loadU64, rawLoadU64] at hLoad
    cases hLoad
    exact ⟨rfl, hOwn, hLen, (memReadU64_eq_readU64 mid _).symm⟩
  · rintro ⟨rfl, hOwn, hLen, rfl⟩
    have hChk := (requirePostCpiAccount_ok_iff acc expectedOwner minLen err
      (mid'.readU64 (acc + ABI.accDataLenOffset)) mid' mid').mpr ⟨rfl, hOwn, hLen, rfl⟩
    unfold readPostCpiU64
    rw [bind_ok_iff]
    refine ⟨mid'.readU64 (acc + ABI.accDataLenOffset), mid', hChk, ?_⟩
    simp only [loadU64, rawLoadU64, memReadU64_eq_readU64]

/-! ### 3. Post-CPI Owner + Length Re-Checked Matcher Quote Read & `MatcherAssumption` Bridge -/

/-- Post-CPI matcher quote read that re-checks BOTH `matcherCtx.owner == matcherProg.key` AND
    `matcherCtx.dataLen ≥ minLen` on the **post-CPI** state `mid` before reading `(price, size)`. -/
@[inline] def readPostCpiMatcherQuote (matcherProg matcherCtx : AccountView)
    (minLen priceOff sizeOff : UInt64) (err : UInt64 := Err.invalidAccountData) :
    SolanaM MatcherQuote :=
  requirePostCpiAccount matcherCtx (AccountView.keyPtr matcherProg) minLen err >>= fun _ =>
    loadU64 (AccountView.dataPtr matcherCtx) priceOff >>= fun p =>
      loadU64 (AccountView.dataPtr matcherCtx) sizeOff >>= fun q =>
        pure ⟨p, q⟩

theorem readPostCpiMatcherQuote_ok_iff (matcherProg matcherCtx : AccountView)
    (minLen priceOff sizeOff err : UInt64) (q : MatcherQuote) (mid mid' : SvmState) :
    readPostCpiMatcherQuote matcherProg matcherCtx minLen priceOff sizeOff err mid = .ok q mid' ↔
      mid' = mid ∧
      readPubkey mid (AccountView.ownerPtr matcherCtx) =
        readPubkey mid (AccountView.keyPtr matcherProg) ∧
      mid.readU64 (matcherCtx + ABI.accDataLenOffset) ≥ minLen ∧
      q = readQuoteMem mid.mem matcherCtx priceOff sizeOff := by
  constructor
  · intro h
    unfold readPostCpiMatcherQuote at h
    obtain ⟨retLen, s1, hChk, hRest⟩ := (bind_ok_iff ..).mp h
    obtain ⟨rfl, hOwn, hLen, _⟩ := (requirePostCpiAccount_ok_iff ..).mp hChk
    have h1 := bind_ok_of_eq_local (m := loadU64 (AccountView.dataPtr matcherCtx) priceOff) rfl hRest
    have h2 := bind_ok_of_eq_local (m := loadU64 (AccountView.dataPtr matcherCtx) sizeOff) rfl h1
    obtain ⟨hQ, rfl⟩ := (pure_ok_iff ..).mp h2
    exact ⟨rfl, hOwn, hLen, hQ ▸ by simp [readQuoteMem, memReadU64_eq_readU64]⟩
  · rintro ⟨rfl, hOwn, hLen, rfl⟩
    have hChk := (requirePostCpiAccount_ok_iff matcherCtx (AccountView.keyPtr matcherProg) minLen err
      (mid'.readU64 (matcherCtx + ABI.accDataLenOffset)) mid' mid').mpr ⟨rfl, hOwn, hLen, rfl⟩
    unfold readPostCpiMatcherQuote
    simp only [Bind.bind, SolanaM.bind, hChk, loadU64, rawLoadU64, Pure.pure, SolanaM.pure,
      readQuoteMem, memReadU64_eq_readU64]

/-- Post-CPI verified matcher CPI-then-read pipeline with explicit post-CPI `owner` & `minLen`
    re-check (re-establishing `PostCpiFits` for both `priceOff` and `sizeOff` on `mid` under
    arbitrary `hCpi`). -/
structure PostCpiMatcherStep (ι : Type) (k : Nat) (α β : Type) where
  base         : MatcherCpiRead ι k α β
  postMinLen   : UInt64
  priceWithin  : base.priceOff.toNat + 8 ≤ postMinLen.toNat
  sizeWithin   : base.sizeOff.toNat + 8 ≤ postMinLen.toNat

namespace PostCpiMatcherStep

variable {ι α β : Type} {k : Nat} (m : PostCpiMatcherStep ι k α β)

/-- Execute pre-CPI check -> untrusted matcher CPI -> post-CPI `owner` & `dataLen ≥ postMinLen`
    re-check -> bounded quote read -> validation -> multi-target writes -> event. -/
@[inline] def run (p : Query.Cursor ι) (pre : α) : SolanaM Unit :=
  checkMatcher (p.slot m.base.matcherProg) (p.slot m.base.matcherCtx) p.pid m.base.err >>= fun _ =>
    invokeMatcher m.base.reserve (p.slot m.base.matcherProg) (p.slot m.base.matcherCtx)
      (m.base.roSlots.map p.slot) p.ix >>= fun _ =>
      readPostCpiMatcherQuote (p.slot m.base.matcherProg) (p.slot m.base.matcherCtx)
        m.postMinLen m.base.priceOff m.base.sizeOff m.base.err >>= fun q =>
        (m.base.validate pre q).run >>= fun out =>
          emitTargets k m.base.targets (m.base.writes pre q out) p (m.base.event pre q out).emit

/-- **Backward Theorem with Post-CPI `fits` + Owner Re-Check + `MatcherAssumption`**:
    Under ANY arbitrary `hCpi`, whenever `m.run p pre s = .ok () post` succeeds:
    1. Pre-CPI matcher checks held on `s`.
    2. There exists a post-CPI state `mid` with `invokeMatcher ... s = .ok () mid` and
       `OutsideMatcherCtx` frame preservation.
    3. On the **post-CPI** state `mid`, BOTH `matcherCtx.owner = matcherProg.key` AND
       `PostCpiFits mid matcherCtx priceOff 8` AND `PostCpiFits mid matcherCtx sizeOff 8` hold
       (strictly re-established from post-CPI `dataLen`, never assumed from pre-CPI!).
    4. Combining with `MatcherAssumption` yields `spec.quoteRel`, `(m.base.validate pre q).eval = .ok out`,
       joint postcondition `R pre q out`, and exact committed post-state `post`! -/
theorem backward_with_assumption (spec : CounterpartySpec MatcherQuote)
    (R : α → MatcherQuote → β → Prop) (p : Query.Cursor ι) (pre : α) {s post : SvmState}
    (hSetup : MatcherCpiSetup s m.base.reserve (p.slot m.base.matcherCtx) (m.base.roSlots.map p.slot))
    (hAssume : ∀ mid,
      invokeMatcher m.base.reserve (p.slot m.base.matcherProg) (p.slot m.base.matcherCtx)
        (m.base.roSlots.map p.slot) p.ix s = .ok () mid →
      MatcherAssumption spec (matcherReadQuote m.base p) s.mem mid.mem)
    (hJoint : ∀ (mid : SvmState) q out,
      spec.quoteRel s.mem mid.mem q → (m.base.validate pre q).eval = .ok out → R pre q out)
    (hRun : m.run p pre s = .ok () post) :
    s.readU8 (p.slot m.base.matcherProg + ABI.accIsExecutableOffset) ≠ 0 ∧
    readPubkey s (AccountView.keyPtr (p.slot m.base.matcherProg)) ≠ readPubkey s p.pid ∧
    readPubkey s (AccountView.ownerPtr (p.slot m.base.matcherCtx)) =
      readPubkey s (AccountView.keyPtr (p.slot m.base.matcherProg)) ∧
    ∃ (mid : SvmState) (out : β),
      let q := matcherReadQuote m.base p mid.mem
      invokeMatcher m.base.reserve (p.slot m.base.matcherProg) (p.slot m.base.matcherCtx)
        (m.base.roSlots.map p.slot) p.ix s = .ok () mid ∧
      (∀ x : Ptr, OutsideMatcherCtx s (p.slot m.base.matcherCtx) x → mid.mem x = s.mem x) ∧
      readPubkey mid (AccountView.ownerPtr (p.slot m.base.matcherCtx)) =
        readPubkey mid (AccountView.keyPtr (p.slot m.base.matcherProg)) ∧
      PostCpiFits mid (p.slot m.base.matcherCtx) m.base.priceOff.toNat 8 ∧
      PostCpiFits mid (p.slot m.base.matcherCtx) m.base.sizeOff.toNat 8 ∧
      spec.quoteRel s.mem mid.mem q ∧
      (m.base.validate pre q).eval = .ok out ∧
      R pre q out ∧
      post = (m.base.event pre q out).nextState
        (writeWordsN k (fun i => AccountView.dataPtr (p.slot (m.base.targets i)))
          (fun i => (m.base.writes pre q out i).words) mid) := by
  unfold run at hRun
  obtain ⟨_, s1, hChk, hRest1⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨hS1Eq, hExec, hNePid, hOwnPre⟩ := (checkMatcher_ok_iff ..).mp hChk
  rw [hS1Eq] at hRest1
  obtain ⟨_, mid, hInv, hRest2⟩ := (bind_ok_iff ..).mp hRest1
  obtain ⟨q, s2, hRead, hFin⟩ := (bind_ok_iff ..).mp hRest2
  obtain ⟨hS2Eq, hOwnPost, hLenPost, rfl⟩ := (readPostCpiMatcherQuote_ok_iff ..).mp hRead
  rw [hS2Eq] at hFin
  have ⟨_, _, _, hFrame⟩ := matcherCpi_frame hSetup hInv
  have hLenNat : m.postMinLen.toNat ≤ (mid.readU64 (p.slot m.base.matcherCtx + ABI.accDataLenOffset)).toNat :=
    UInt64.le_iff_toNat_le.mp hLenPost
  have hFitP : PostCpiFits mid (p.slot m.base.matcherCtx) m.base.priceOff.toNat 8 :=
    Nat.le_trans m.priceWithin hLenNat
  have hFitS : PostCpiFits mid (p.slot m.base.matcherCtx) m.base.sizeOff.toNat 8 :=
    Nat.le_trans m.sizeWithin hLenNat
  obtain ⟨out, s3, hValRun, hEmit⟩ := (bind_ok_iff ..).mp hFin
  rw [(m.base.validate pre (readQuoteMem mid.mem (p.slot m.base.matcherCtx)
    m.base.priceOff m.base.sizeOff)).valid] at hValRun
  cases hVal : (m.base.validate pre (matcherReadQuote m.base p mid.mem)).eval with
  | error e =>
    change (m.base.validate pre (readQuoteMem mid.mem (p.slot m.base.matcherCtx)
      m.base.priceOff m.base.sizeOff)).eval = .error e at hVal
    rw [hVal] at hValRun
    cases hValRun
  | ok out' =>
    change (m.base.validate pre (readQuoteMem mid.mem (p.slot m.base.matcherCtx)
      m.base.priceOff m.base.sizeOff)).eval = .ok out' at hVal
    rw [hVal] at hValRun
    rcases SvmStep.ok.inj hValRun with ⟨hOutEq, hs3⟩
    subst hOutEq
    subst hs3
    have hWordTail : ∀ (n : Nat) (ps : Fin n → Ptr) (fs : Fin n → Contract.Words)
        (tail : SolanaM Unit) (st : SvmState), wordStoresN n ps fs tail st = tail (writeWordsN n ps fs st) := by
      intro n
      induction n with
      | zero =>
        intro _ _ _ _
        rfl
      | succ n ih =>
        intro ps fs tail st
        dsimp only [wordStoresN, writeWordsN]
        have hW : ∀ (ptr : Ptr) (ws : Contract.Words) (t : SolanaM Unit) (st0 : SvmState),
            wordStores ptr ws t st0 = t (Contract.writeWords ptr st0 ws) := by
          intro ptr ws
          induction ws with
          | nil =>
            intro _ _
            rfl
          | cons _ _ ihw =>
            intro t st0
            exact ihw t _
        rw [hW]
        exact ih (fun i => ps i.succ) (fun i => fs i.succ) tail _
    rw [emitTargets_valid, hWordTail] at hEmit
    have hPostEq := (DeclEvent.emit_ok_iff ..).mp hEmit
    have hRel : spec.quoteRel s.mem mid.mem (matcherReadQuote m.base p mid.mem) := hAssume mid hInv
    exact ⟨hExec, hNePid, hOwnPre, mid, out', hInv, hFrame, hOwnPost, hFitP, hFitS,
      hRel, hVal, hJoint mid _ out' hRel hVal, hPostEq⟩

/-- **Forward Theorem with Post-CPI `fits` + Owner Re-Check + `MatcherAssumption`**:
    Proves forward execution `m.run p pre s = .ok () post` from pre-CPI checks, post-CPI `owner`
    & `dataLen ≥ postMinLen`, `MatcherAssumption`, and spec-driven validation! -/
theorem forward_with_assumption (spec : CounterpartySpec MatcherQuote)
    (R : α → MatcherQuote → β → Prop) (p : Query.Cursor ι) (pre : α) {s mid : SvmState}
    (hExec : s.readU8 (p.slot m.base.matcherProg + ABI.accIsExecutableOffset) ≠ 0)
    (hNePid : readPubkey s (AccountView.keyPtr (p.slot m.base.matcherProg)) ≠ readPubkey s p.pid)
    (hOwnPre : readPubkey s (AccountView.ownerPtr (p.slot m.base.matcherCtx)) =
      readPubkey s (AccountView.keyPtr (p.slot m.base.matcherProg)))
    (hInv : invokeMatcher m.base.reserve (p.slot m.base.matcherProg) (p.slot m.base.matcherCtx)
      (m.base.roSlots.map p.slot) p.ix s = .ok () mid)
    (hOwnPost : readPubkey mid (AccountView.ownerPtr (p.slot m.base.matcherCtx)) =
      readPubkey mid (AccountView.keyPtr (p.slot m.base.matcherProg)))
    (hLenPost : mid.readU64 (p.slot m.base.matcherCtx + ABI.accDataLenOffset) ≥ m.postMinLen)
    (hAssume : MatcherAssumption spec (matcherReadQuote m.base p) s.mem mid.mem)
    (hValidateOfSpec : ∀ q, spec.quoteRel s.mem mid.mem q →
      ∃ out, (m.base.validate pre q).eval = .ok out ∧ R pre q out) :
    let q := matcherReadQuote m.base p mid.mem
    ∃ (out : β) (post : SvmState),
      m.run p pre s = .ok () post ∧
      PostCpiFits mid (p.slot m.base.matcherCtx) m.base.priceOff.toNat 8 ∧
      PostCpiFits mid (p.slot m.base.matcherCtx) m.base.sizeOff.toNat 8 ∧
      (m.base.validate pre q).eval = .ok out ∧
      R pre q out ∧
      post = (m.base.event pre q out).nextState
        (writeWordsN k (fun i => AccountView.dataPtr (p.slot (m.base.targets i)))
          (fun i => (m.base.writes pre q out i).words) mid) := by
  dsimp only
  obtain ⟨out, hVal, hR⟩ := hValidateOfSpec (matcherReadQuote m.base p mid.mem) hAssume
  have hChk : checkMatcher (p.slot m.base.matcherProg) (p.slot m.base.matcherCtx) p.pid m.base.err s = .ok () s :=
    (checkMatcher_ok_iff ..).mpr ⟨rfl, hExec, hNePid, hOwnPre⟩
  have hRead : readPostCpiMatcherQuote (p.slot m.base.matcherProg) (p.slot m.base.matcherCtx)
      m.postMinLen m.base.priceOff m.base.sizeOff m.base.err mid =
      .ok (matcherReadQuote m.base p mid.mem) mid :=
    (readPostCpiMatcherQuote_ok_iff ..).mpr ⟨rfl, hOwnPost, hLenPost, rfl⟩
  have hLenNat : m.postMinLen.toNat ≤ (mid.readU64 (p.slot m.base.matcherCtx + ABI.accDataLenOffset)).toNat :=
    UInt64.le_iff_toNat_le.mp hLenPost
  let q := matcherReadQuote m.base p mid.mem
  let midW := writeWordsN k (fun i => AccountView.dataPtr (p.slot (m.base.targets i)))
    (fun i => (m.base.writes pre q out i).words) mid
  let post := (m.base.event pre q out).nextState midW
  have hEvEmit : (m.base.event pre q out).emit midW = .ok () post :=
    (DeclEvent.emit_ok_iff (m.base.event pre q out) midW post).mpr rfl
  have hWordTail : ∀ (n : Nat) (ps : Fin n → Ptr) (fs : Fin n → Contract.Words)
      (tail : SolanaM Unit) (st : SvmState), wordStoresN n ps fs tail st = tail (writeWordsN n ps fs st) := by
    intro n
    induction n with
    | zero =>
      intro _ _ _ _
      rfl
    | succ n ih =>
      intro ps fs tail st
      dsimp only [wordStoresN, writeWordsN]
      have hW : ∀ (ptr : Ptr) (ws : Contract.Words) (t : SolanaM Unit) (st0 : SvmState),
          wordStores ptr ws t st0 = t (Contract.writeWords ptr st0 ws) := by
        intro ptr ws
        induction ws with
        | nil =>
          intro _ _
          rfl
        | cons _ _ ihw =>
          intro t st0
          exact ihw t _
      rw [hW]
      exact ih (fun i => ps i.succ) (fun i => fs i.succ) tail _
  refine ⟨out, post, ?_, Nat.le_trans m.priceWithin hLenNat, Nat.le_trans m.sizeWithin hLenNat, hVal, hR, rfl⟩
  unfold run
  simp only [Bind.bind, SolanaM.bind, hChk, hInv, hRead, emitTargets_valid, hWordTail]
  rw [(m.base.validate pre (matcherReadQuote m.base p mid.mem)).valid, hVal]
  exact hEvEmit

end PostCpiMatcherStep

end LeanSVM.Verify.DslCpiPostCheck
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslCpiPostCheck."
