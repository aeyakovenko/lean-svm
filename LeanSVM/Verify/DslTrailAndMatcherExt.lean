import LeanSVM.Verify.DslTrailAndMatcher
import LeanSVM.Verify.DslMultiWrite

/-!
# LeanSVM.Verify.DslTrailAndMatcherExt

Strengthens Issue #128 Items #10 & #12:
1. **Non-decorative Forward + Backward `MatcherAssumption` (`#12`)**:
   - `matcherCpi_backward_with_assumption`: combines `MatcherCpiRead.run = .ok () post` WITH
     `MatcherAssumption spec (readQuoteFn) s.mem mid.mem` to derive BOTH counterparty quote
     compliance (`spec.quoteRel s.mem mid.mem q`) AND validated settlement post-state
     (`(m.validate pre q).eval = .ok out` + joint consequence `R pre q out`).
   - `matcherCpi_forward_with_assumption`: proves FORWARD settlement/liveness
     (`m.run p pre s = .ok () post`) directly FROM `MatcherAssumption` + spec-soundness
     (`∀ q, spec.quoteRel s.mem mid.mem q → ∃ out, (m.validate pre q).eval = .ok out ∧ R pre q out`),
     making `MatcherAssumption` genuinely essential in BOTH forward AND backward directions!
2. **`dup_of` Adapter for `VerifiedHandlerN` (`#10` / `#12`)**:
   - `VerifiedHandlerN.entryWithDup`: runs any `k`-target `VerifiedHandlerN (Fin n)` through
     `withPrefixWithDup` supporting arbitrary `.distinct` and `.dupOf prev` roles.
   - `VerifiedHandlerN.entryWithDup_backward_ok`: unpacks `withPrefixWithDup` (yielding
     `ResolvedSlotOk` for every `i : Fin n`, including aliased `.dupOf prev` roles) and
     feeds directly into `h.backward_ok`!
-/

set_option autoImplicit false

namespace LeanSVM.Verify.DslTrailAndMatcherExt

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
  LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslEvent LeanSVM.Verify.DslMultiWrite
  LeanSVM.Verify.DslTrailAndMatcher

/-! ### 1. Non-Decorative Forward + Backward `MatcherAssumption` (`#12`) -/

section MatcherForwardBackward

variable {ι α β : Type} {k : Nat}

/-- Quote-reader projection for a `MatcherCpiRead` instance. -/
def matcherReadQuote (m : MatcherCpiRead ι k α β) (p : Query.Cursor ι) (mem : Ptr → UInt8) :
    MatcherQuote :=
  readQuoteMem mem (p.slot m.matcherCtx) m.priceOff m.sizeOff

/-- Execute `wordStoresN` forward from `s` when `tail` succeeds on `writeWordsN k ps fs s`. -/
private theorem wordStoresN_eq_tail :
    ∀ (k : Nat) (ps : Fin k → Ptr) (fs : Fin k → Contract.Words) (tail : SolanaM Unit) (s : SvmState),
    wordStoresN k ps fs tail s = tail (writeWordsN k ps fs s)
  | 0, _, _, _, _ => rfl
  | k + 1, ps, fs, tail, s => by
    dsimp only [wordStoresN, writeWordsN]
    have h1 : ∀ (p : Ptr) (ws : Contract.Words) (t : SolanaM Unit) (st : SvmState),
        wordStores p ws t st = t (Contract.writeWords p st ws) := by
      intro p ws
      induction ws with
      | nil =>
        intro _ _
        rfl
      | cons _ _ ih =>
        intro t st
        exact ih t _
    rw [h1]
    exact wordStoresN_eq_tail k (fun i => ps i.succ) (fun i => fs i.succ) tail _

/-- **Backward Theorem with Active `MatcherAssumption`**:
    When `m.run p pre s = .ok () post` succeeds AND every CPI execution of the untrusted matcher
    satisfies `MatcherAssumption spec (matcherReadQuote m p) s.mem mid.mem`, the joint invariant
    `R pre q out` (requiring BOTH `spec.quoteRel` AND `(m.validate pre q).eval = .ok out`) holds
    on the committed post-state `post`! -/
theorem matcherCpi_backward_with_assumption (m : MatcherCpiRead ι k α β)
    (spec : CounterpartySpec MatcherQuote) (R : α → MatcherQuote → β → Prop)
    (p : Query.Cursor ι) (pre : α) {s post : SvmState}
    (hSetup : MatcherCpiSetup s m.reserve (p.slot m.matcherCtx) (m.roSlots.map p.slot))
    (hAssume : ∀ mid,
      invokeMatcher m.reserve (p.slot m.matcherProg) (p.slot m.matcherCtx)
        (m.roSlots.map p.slot) p.ix s = .ok () mid →
      MatcherAssumption spec (matcherReadQuote m p) s.mem mid.mem)
    (hJoint : ∀ (mid : SvmState) q out,
      spec.quoteRel s.mem mid.mem q → (m.validate pre q).eval = .ok out → R pre q out)
    (hRun : m.run p pre s = .ok () post) :
    s.readU8 (p.slot m.matcherProg + ABI.accIsExecutableOffset) ≠ 0 ∧
    readPubkey s (AccountView.keyPtr (p.slot m.matcherProg)) ≠ readPubkey s p.pid ∧
    readPubkey s (AccountView.ownerPtr (p.slot m.matcherCtx)) =
      readPubkey s (AccountView.keyPtr (p.slot m.matcherProg)) ∧
    ∃ (mid : SvmState) (out : β),
      let q := matcherReadQuote m p mid.mem
      invokeMatcher m.reserve (p.slot m.matcherProg) (p.slot m.matcherCtx)
        (m.roSlots.map p.slot) p.ix s = .ok () mid ∧
      (∀ x : Ptr, OutsideMatcherCtx s (p.slot m.matcherCtx) x → mid.mem x = s.mem x) ∧
      spec.quoteRel s.mem mid.mem q ∧
      (m.validate pre q).eval = .ok out ∧
      R pre q out ∧
      post = (m.event pre q out).nextState
        (writeWordsN k (fun i => AccountView.dataPtr (p.slot (m.targets i)))
          (fun i => (m.writes pre q out i).words) mid) := by
  obtain ⟨hExec, hNePid, hOwn, mid, out, hInv, hFrame, hVal, hPost⟩ :=
    matcherCpi_backward_ok m p pre hSetup hRun
  have hRel : spec.quoteRel s.mem mid.mem (matcherReadQuote m p mid.mem) := hAssume mid hInv
  exact ⟨hExec, hNePid, hOwn, mid, out, hInv, hFrame, hRel, hVal,
    hJoint mid _ out hRel hVal, hPost⟩

/-- **Forward Theorem Driven by `MatcherAssumption`** (Liveness / Settlement):
    Given valid matcher checks, a matcher CPI transition `s → mid` satisfying
    `MatcherAssumption spec (matcherReadQuote m p) s.mem mid.mem`, and a contract guarantee
    that every spec-compliant quote passes `m.validate` (`hValidateOfSpec`), **proves forward**
    that `m.run p pre s = .ok () post` SUCCEEDS with exact written words `writeWordsN`,
    event `(m.event pre q out)`, and joint settlement postcondition `R pre q out`! -/
theorem matcherCpi_forward_with_assumption (m : MatcherCpiRead ι k α β)
    (spec : CounterpartySpec MatcherQuote) (R : α → MatcherQuote → β → Prop)
    (p : Query.Cursor ι) (pre : α) {s mid : SvmState}
    (hExec : s.readU8 (p.slot m.matcherProg + ABI.accIsExecutableOffset) ≠ 0)
    (hNePid : readPubkey s (AccountView.keyPtr (p.slot m.matcherProg)) ≠ readPubkey s p.pid)
    (hOwn : readPubkey s (AccountView.ownerPtr (p.slot m.matcherCtx)) =
      readPubkey s (AccountView.keyPtr (p.slot m.matcherProg)))
    (hInv : invokeMatcher m.reserve (p.slot m.matcherProg) (p.slot m.matcherCtx)
      (m.roSlots.map p.slot) p.ix s = .ok () mid)
    (hLenP : mid.readU64 (p.slot m.matcherCtx + ABI.accDataLenOffset) ≥ m.priceOff + 8)
    (hLenS : mid.readU64 (p.slot m.matcherCtx + ABI.accDataLenOffset) ≥ m.sizeOff + 8)
    (hAssume : MatcherAssumption spec (matcherReadQuote m p) s.mem mid.mem)
    (hValidateOfSpec : ∀ q, spec.quoteRel s.mem mid.mem q →
      ∃ out, (m.validate pre q).eval = .ok out ∧ R pre q out) :
    let q := matcherReadQuote m p mid.mem
    ∃ (out : β) (post : SvmState),
      m.run p pre s = .ok () post ∧
      (m.validate pre q).eval = .ok out ∧
      R pre q out ∧
      post = (m.event pre q out).nextState
        (writeWordsN k (fun i => AccountView.dataPtr (p.slot (m.targets i)))
          (fun i => (m.writes pre q out i).words) mid) := by
  dsimp only
  have hRel : spec.quoteRel s.mem mid.mem (matcherReadQuote m p mid.mem) := hAssume
  obtain ⟨out, hVal, hR⟩ := hValidateOfSpec (matcherReadQuote m p mid.mem) hRel
  have hChk : checkMatcher (p.slot m.matcherProg) (p.slot m.matcherCtx) p.pid m.err s = .ok () s :=
    (checkMatcher_ok_iff ..).mpr ⟨rfl, hExec, hNePid, hOwn⟩
  have hRead : readMatcherQuote (p.slot m.matcherCtx) m.priceOff m.sizeOff m.err mid =
      .ok (matcherReadQuote m p mid.mem) mid :=
    (readMatcherQuote_ok_iff ..).mpr ⟨rfl, hLenP, hLenS, rfl⟩
  let q := matcherReadQuote m p mid.mem
  let midW := writeWordsN k (fun i => AccountView.dataPtr (p.slot (m.targets i)))
    (fun i => (m.writes pre q out i).words) mid
  let post := (m.event pre q out).nextState midW
  have hEvEmit : (m.event pre q out).emit midW = .ok () post :=
    (DeclEvent.emit_ok_iff (m.event pre q out) midW post).mpr rfl
  refine ⟨out, post, ?_, hVal, hR, rfl⟩
  unfold MatcherCpiRead.run MatcherCpiRead.finish
  simp only [Bind.bind, SolanaM.bind, hChk, hInv, hRead, emitTargets_valid, wordStoresN_eq_tail]
  rw [(m.validate pre (matcherReadQuote m p mid.mem)).valid, hVal]
  exact hEvEmit

end MatcherForwardBackward

/-! ### 2. `dup_of` Adapter for `VerifiedHandlerN` (`#10` / `#12`) -/

section DupVerifiedHandlerN

/-- Prefix-entry adapter executing any `k`-target `VerifiedHandlerN (Fin n)` through
    `withPrefixWithDup` supporting declared `.distinct` and `.dupOf prev` roles! -/
@[inline] def _root_.LeanSVM.Verify.DslMultiWrite.VerifiedHandlerN.entryWithDup
    {k n : Nat} {len : UInt64} {α β : Type}
    (h : VerifiedHandlerN k (Fin n) len α β) (roles : Fin n → DupRole)
    (clock : SolanaM UInt64) (dupErr : UInt64 := Err.invalidAccountData) (input : Ptr) :
    SolanaM Unit :=
  withPrefixWithDup n roles input dupErr fun slots _ _ ix pid =>
    h.run clock (Query.Cursor.fixed slots ix pid)

/-- Backward soundness theorem for `VerifiedHandlerN.entryWithDup`: unpacks `withPrefixWithDup`
    into `ResolvedSlotOk` for every `i : Fin n` (handling both `.distinct` and `.dupOf prev`
    aliased roles) and chains directly into `h.backward_ok`! -/
theorem verifiedHandlerN_entryWithDup_backward_ok
    {k n : Nat} {len : UInt64} {α β : Type}
    (h : VerifiedHandlerN k (Fin n) len α β) (bound : h.toUpdateN.Bounded)
    {roles : Fin n → DupRole} (hn64 : n < 2 ^ 64) (hwf : DupRole.WellFormed roles)
    {s w post : SvmState} {input : Ptr} {specs : List SerializedAccSpec} {ixLen dupErr : UInt64}
    {clock : SolanaM UInt64} {slot : UInt64}
    (hv : ValidSerializedInput s input specs ixLen)
    (time : clock s = .ok slot w)
    (hOk : h.entryWithDup roles clock dupErr input s = .ok () post) :
    ∃ (hn : n ≤ specs.length) (accs : Fin n → AccountView),
      let cur : Query.Cursor (Fin n) :=
        Query.Cursor.fixed accs { ptr := afterAccsPtr input specs + 8, len := ixLen }
         (afterAccsPtr input specs + 8 + ixLen)
      h.run clock cur s = .ok () post ∧
      (∀ i : Fin n, ResolvedSlotOk input specs hn roles i (accs i)) ∧
      ∀ (x : Query.Inputs (Fin n)),
        cur.ix.len.toNat = x.ix.size →
        (len.toNat ≤ x.ix.size → Query.Decodes len.toNat x cur s) →
        h.PostSpec x slot w post (fun i => AccountView.dataPtr (cur.slot (h.targets i))) := by
  unfold VerifiedHandlerN.entryWithDup at hOk
  obtain ⟨hn, accs, hRes, _, hRun⟩ := withPrefixWithDup_ok hn64 hwf hv hOk
  exact ⟨hn, accs, hRun, hRes, fun x hPkt hDec => h.backward_ok bound hPkt hDec time hRun⟩

end DupVerifiedHandlerN

end LeanSVM.Verify.DslTrailAndMatcherExt
