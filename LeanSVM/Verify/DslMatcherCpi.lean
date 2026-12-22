import LeanSVM.Verify.DslTrailAndMatcherExt
import LeanSVM.Verify.VerifiedCpiHandler
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.DslMatcherCpi

First-class declarative DSL Matcher CPI stage (`lean-svm#128` `#12`):
- `MatcherPayload`: pure declarative CPI payload slice `(ixOff, ixLen)` built by pre-CPI `compute`.
- `QuoteReader`: generic post-CPI quote readback contract (with `QuoteReader.matcherQuote` for `MatcherQuote`).
- `VerifiedMatcherCpiHandler (ι : Type) (len : UInt64) (α β Quote : Type)`:
  1. declarative pre-CPI `Query` + `compute` + optional `preWrites`,
  2. declared `invokeMatcher` CPI effect (`matcherProg`, `matcherCtx`, `roAccs`, `CounterpartySpec Quote`),
  3. post-CPI quote readback, `validate`, `postWrites`, and `DeclEvent`.
- Core theorems:
  - `performs_backward`: extracts `CounterpartySpec` quote, pre/post writes, and full memory frame
    outside `{matcherCtx, target}`.
  - `performs_forward`: proves forward settlement under `MatcherAssumption`.
  - `verify_matcher_contract`: ties `VerifiedMatcherCpiHandler` directly to `HandlerContract.Contract`
    (`Enabled`, `Foreign`, committed target word-write readback, and frame outside `{matcherCtx, target}`).
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslMatcherCpi

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.DslEvent LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.DslTrailAndMatcher
open LeanSVM.Verify.DslTrailAndMatcherExt LeanSVM.Verify.VerifiedCpiHandler

/-! ### 1. Declarative Payload & Generic `QuoteReader` -/

/-- Pure declarative matcher CPI payload slice `(ixOff, ixLen)` into the instruction buffer. -/
structure MatcherPayload where
  ixOff : UInt64
  ixLen : UInt64
  deriving DecidableEq, Repr

/-- Lower a `MatcherPayload` to a `ByteSlice` relative to `p.ix.ptr`. -/
@[inline] def MatcherPayload.toSlice {ι : Type} (p : Query.Cursor ι) (mp : MatcherPayload) : ByteSlice :=
  { ptr := p.ix.ptr + mp.ixOff, len := mp.ixLen }

/-- Generic post-CPI quote reader from `matcherCtx` with exact `iff` readback soundness. -/
structure QuoteReader (Quote : Type) where
  run  : AccountView → SolanaM Quote
  eval : AccountView → (Ptr → UInt8) → Quote
  ok   : AccountView → (Ptr → UInt8) → Prop
  spec : ∀ (ctx : AccountView) (s s' : SvmState) (q : Quote),
    run ctx s = .ok q s' ↔ s' = s ∧ ok ctx s.mem ∧ q = eval ctx s.mem

/-- Standard two-word `(price, size)` quote reader backed by `readMatcherQuote_ok_iff`. -/
@[inline] def QuoteReader.matcherQuote (priceOff sizeOff : UInt64)
    (err : UInt64 := Err.invalidAccountData) : QuoteReader MatcherQuote where
  run  := fun ctx => readMatcherQuote ctx priceOff sizeOff err
  eval := fun ctx mem => readQuoteMem mem ctx priceOff sizeOff
  ok   := fun ctx mem =>
    memReadU64 mem (ctx + ABI.accDataLenOffset) ≥ priceOff + 8 ∧
    memReadU64 mem (ctx + ABI.accDataLenOffset) ≥ sizeOff + 8
  spec := fun ctx s s' q => by
    rw [readMatcherQuote_ok_iff, memReadU64_eq_readU64]
    exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1, ⟨h2, h3⟩, h4⟩, fun ⟨h1, ⟨h2, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩⟩

/-! ### 2. `VerifiedMatcherCpiHandler` Declarative Stage -/

/-- Declarative 2-phase matcher CPI handler:
    pre-CPI `read` + `compute` (+ optional `preWrites`) -> `checkMatcher` + `invokeMatcher`
    -> post-CPI `quoteReader` + `validate` + `postWrites` + `DeclEvent`.

    The matcher context is not declared in an `AccountSpec`, so its lamports are not checked, unless
    `read` does it with `Query.requireLamports`. -/
structure VerifiedMatcherCpiHandler (ι : Type) (len : UInt64) (α β Quote : Type) where
  matcherProg  : ι
  matcherCtx   : ι
  roAccs       : List ι := []
  target       : ι
  reserve      : UInt64 := 112
  err          : UInt64 := Err.invalidAccountData
  read         : Query ι len.toNat α
  compute      : α → Query.Scalar MatcherPayload
  preWrites    : α → MatcherPayload → LeanSVM.Writes := fun _ _ => Writes.nil
  counterparty : CounterpartySpec Quote
  quoteReader  : QuoteReader Quote
  validate     : α → MatcherPayload → Quote → Query.Scalar β
  postWrites   : α → MatcherPayload → Quote → β → LeanSVM.Writes
  event        : α → MatcherPayload → Quote → β → DeclEvent := fun _ _ _ _ => none

namespace VerifiedMatcherCpiHandler

variable {ι α β Quote : Type} {len : UInt64}

/-- `SolanaM` execution of a `VerifiedMatcherCpiHandler` on cursor `p`. -/
@[inline] def run (h : VerifiedMatcherCpiHandler ι len α β Quote) (p : Query.Cursor ι) : SolanaM Unit := do
  SolanaM.require (p.ix.len >= len) Err.invalidInstructionData
  let a ← h.read.run p
  let mp ← (h.compute a).run
  (h.preWrites a mp).emit (AccountView.dataPtr (p.slot h.target)) (Pure.pure ())
  checkMatcher (p.slot h.matcherProg) (p.slot h.matcherCtx) p.pid h.err
  invokeMatcher h.reserve (p.slot h.matcherProg) (p.slot h.matcherCtx)
    (h.roAccs.map p.slot) (mp.toSlice p)
  let q ← h.quoteReader.run (p.slot h.matcherCtx)
  let out ← (h.validate a mp q).run
  (h.postWrites a mp q out).emit (AccountView.dataPtr (p.slot h.target)) (h.event a mp q out).emit

/-- Pure pre-CPI evaluation: instruction-length guard + `read` + `compute`. -/
def preEval (h : VerifiedMatcherCpiHandler ι len α β Quote) (x : Query.Inputs ι) :
    Except UInt64 (α × MatcherPayload) := do
  if x.ix.size < len.toNat then throw Err.invalidInstructionData
  let a ← h.read.eval x
  let mp ← (h.compute a).eval
  return (a, mp)

/-- Pure full evaluation parameterized by the post-CPI quote `q`. -/
def evalWithQuote (h : VerifiedMatcherCpiHandler ι len α β Quote) (x : Query.Inputs ι) (q : Quote) :
    Except UInt64 (α × MatcherPayload × β × Contract.Words × Contract.Words) := do
  let (a, mp) ← h.preEval x
  let out ← (h.validate a mp q).eval
  return (a, mp, out, (h.preWrites a mp).words, (h.postWrites a mp q out).words)

/-- Bounds obligation for the pre-CPI `Query`. -/
def Bounded (h : VerifiedMatcherCpiHandler ι len α β Quote) : Prop :=
  ∀ x : Query.Inputs ι, len.toNat ≤ x.ix.size → h.read.bounded x

/-- Write-permission and bounds obligation for both pre-CPI and post-CPI writes to `target`. -/
def Safe (h : VerifiedMatcherCpiHandler ι len α β Quote) : Prop :=
  ∀ x q a mp out preW postW,
    h.evalWithQuote x q = .ok (a, mp, out, preW, postW) →
    x.writable h.target = true ∧ (x.acct h.target).owner = x.pid ∧
    Contract.Fits (x.acct h.target).data.size preW ∧
    Contract.Fits (x.acct h.target).data.size postW

/-- Declarative `HandlerContract.Contract` modeling the target-account effect given quote `q`. -/
def matcherContract (h : VerifiedMatcherCpiHandler ι len α β Quote)
    (x : Query.Inputs ι) (q : Quote) : Contract :=
  match h.evalWithQuote x q with
  | .error _ => .require false
  | .ok (_, _, _, preW, postW) =>
    .seq (.words (x.key h.target) preW) (.words (x.key h.target) postW)

/-- Address `y` lies outside every 8-byte word span written by `ws` at base `dp`. -/
def OutsideWords (dp : Ptr) (ws : Contract.Words) (y : Ptr) : Prop :=
  ∀ f ∈ ws, (dp + f.1).toNat + 8 ≤ 2 ^ 64 ∧
    (y.toNat < (dp + f.1).toNat ∨ (dp + f.1).toNat + 8 ≤ y.toNat)

/-- Combined isolation region outside BOTH `matcherCtx` AND `target`'s pre/post writes. -/
def OutsideMatcherAndTarget (sPreW : SvmState) (matcherCtx target : AccountView)
    (preW postW : Contract.Words) (y : Ptr) : Prop :=
  OutsideMatcherCtx sPreW matcherCtx y ∧
  OutsideWords (AccountView.dataPtr target) preW y ∧
  OutsideWords (AccountView.dataPtr target) postW y

/-! ### 3. Internal Execution & Frame Helpers -/

private theorem wordStores_eq_tail (dp : Ptr) (ws : Contract.Words) (tail : SolanaM Unit) (s : SvmState) :
    wordStores dp ws tail s = tail (Contract.writeWords dp s ws) := by
  induction ws generalizing s with
  | nil => rfl
  | cons _ _ ih => exact ih _

private theorem writeWords_mem_outside (dp : Ptr) (ws : Contract.Words) (s : SvmState) (y : Ptr)
    (hOut : OutsideWords dp ws y) : (Contract.writeWords dp s ws).mem y = s.mem y := by
  induction ws generalizing s with
  | nil => rfl
  | cons f rest ih =>
    have hf := hOut f List.mem_cons_self
    have hRest : OutsideWords dp rest y := fun g hg => hOut g (List.mem_cons_of_mem f hg)
    rw [Contract.writeWords, ih _ hRest]
    exact mem_writeU64_outside_span s (dp + f.1) y f.2 hf.1 fun hIn => by
      unfold inSpan at hIn
      have : (8 : UInt64).toNat = 8 := rfl
      omega

private theorem declEvent_nextState_mem (ev : DeclEvent) (s : SvmState) :
    (ev.nextState s).mem = s.mem := by
  cases ev with
  | none => rfl
  | some _ => rfl

private theorem preStage_ok_iff (h : VerifiedMatcherCpiHandler ι len α β Quote)
    (bound : h.Bounded) {x : Query.Inputs ι} {p : Query.Cursor ι} {s : SvmState}
    (packet : p.ix.len.toNat = x.ix.size) (reads : len.toNat ≤ x.ix.size → Query.Decodes len.toNat x p s) :
    ((do
        SolanaM.require (p.ix.len >= len) Err.invalidInstructionData
        let a ← h.read.run p
        let mp ← (h.compute a).run
        Pure.pure (a, mp)) s) = Query.result s (h.preEval x) := by
  have enough : decide (p.ix.len ≥ len) = true ↔ len.toNat ≤ x.ix.size := by
    rw [decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le, packet]
  unfold preEval
  by_cases hLen : len.toNat ≤ x.ix.size
  · simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, SolanaM.require,
      enough.mpr hLen, Nat.not_lt.mpr hLen, ↓reduceIte,
      h.read.valid (reads hLen) (bound x hLen), Except.bind, Except.pure, Query.result]
    cases hR : h.read.eval x with
    | error _ => rfl
    | ok a =>
      simp only [Query.result, (h.compute a).valid]
      cases (h.compute a).eval with
      | error _ => rfl
      | ok _ => rfl
  · simp only [Bind.bind, SolanaM.bind, SolanaM.require, mt enough.mp hLen,
      Nat.lt_of_not_ge hLen, ↓reduceIte, Except.bind, throw, throwThe, MonadExceptOf.throw,
      Query.result]
    rfl

private theorem bind_assoc_m {γ δ ε : Type} (m : SolanaM γ) (f : γ → SolanaM δ) (g : δ → SolanaM ε) :
    ((m >>= f) >>= g) = (m >>= fun a => f a >>= g) := by
  funext s
  simp only [Bind.bind, SolanaM.bind]
  cases m s with
  | err _ _ => rfl
  | ok _ _ => rfl

private theorem run_split_pre (h : VerifiedMatcherCpiHandler ι len α β Quote) (p : Query.Cursor ι) :
    h.run p =
      ((do
          SolanaM.require (p.ix.len >= len) Err.invalidInstructionData
          let a ← h.read.run p
          let mp ← (h.compute a).run
          Pure.pure (a, mp)) >>= fun ⟨a, mp⟩ => do
        (h.preWrites a mp).emit (AccountView.dataPtr (p.slot h.target)) (Pure.pure ())
        checkMatcher (p.slot h.matcherProg) (p.slot h.matcherCtx) p.pid h.err
        invokeMatcher h.reserve (p.slot h.matcherProg) (p.slot h.matcherCtx)
          (h.roAccs.map p.slot) (mp.toSlice p)
        let q ← h.quoteReader.run (p.slot h.matcherCtx)
        let out ← (h.validate a mp q).run
        (h.postWrites a mp q out).emit (AccountView.dataPtr (p.slot h.target)) (h.event a mp q out).emit) := by
  unfold run
  simp only [bind_assoc_m, pure_bind]

/-! ### 4. Backward Soundness (`performs_backward`) -/

/-- **Backward Soundness Theorem (`performs_backward`)**:
    When `h.run p s = .ok () post` succeeds, extracts:
    1. Pure pre-CPI result `h.preEval x = .ok (a, mp)` and post-`preWrites` state `sPreW`,
    2. Matcher safety guards (`isExecutable ≠ 0`, `matcherProg ≠ pid`, `owner(matcherCtx) = matcherProg`),
    3. Exact CPI execution `invokeMatcher ... (mp.toSlice p) sPreW = .ok () mid`,
    4. Active `CounterpartySpec` quote relation `h.counterparty.quoteRel sPreW.mem mid.mem q`,
    5. Validated post-CPI output `(h.validate a mp q).eval = .ok out`,
    6. Exact post-state `post = (h.event a mp q out).nextState (writeWords target mid postWrites)`,
    7. Full memory frame outside `{matcherCtx, target}`: `post.mem y = s.mem y`! -/
theorem performs_backward (h : VerifiedMatcherCpiHandler ι len α β Quote)
    (bound : h.Bounded) {x : Query.Inputs ι} {p : Query.Cursor ι} {s post : SvmState}
    (packet : p.ix.len.toNat = x.ix.size) (reads : len.toNat ≤ x.ix.size → Query.Decodes len.toNat x p s)
    (hSetup : ∀ a mp, h.preEval x = .ok (a, mp) →
      let sPreW := Contract.writeWords (AccountView.dataPtr (p.slot h.target)) s (h.preWrites a mp).words
      MatcherCpiSetup sPreW h.reserve (p.slot h.matcherCtx) (h.roAccs.map p.slot))
    (hAssume : ∀ a mp mid, h.preEval x = .ok (a, mp) →
      let sPreW := Contract.writeWords (AccountView.dataPtr (p.slot h.target)) s (h.preWrites a mp).words
      invokeMatcher h.reserve (p.slot h.matcherProg) (p.slot h.matcherCtx)
        (h.roAccs.map p.slot) (mp.toSlice p) sPreW = .ok () mid →
      MatcherAssumption h.counterparty (h.quoteReader.eval (p.slot h.matcherCtx)) sPreW.mem mid.mem)
    (hRun : h.run p s = .ok () post) :
    ∃ (a : α) (mp : MatcherPayload) (mid : SvmState) (out : β),
      let sPreW := Contract.writeWords (AccountView.dataPtr (p.slot h.target)) s (h.preWrites a mp).words
      let q := h.quoteReader.eval (p.slot h.matcherCtx) mid.mem
      h.preEval x = .ok (a, mp) ∧
      sPreW.readU8 (p.slot h.matcherProg + ABI.accIsExecutableOffset) ≠ 0 ∧
      readPubkey sPreW (AccountView.keyPtr (p.slot h.matcherProg)) ≠ readPubkey sPreW p.pid ∧
      readPubkey sPreW (AccountView.ownerPtr (p.slot h.matcherCtx)) =
        readPubkey sPreW (AccountView.keyPtr (p.slot h.matcherProg)) ∧
      invokeMatcher h.reserve (p.slot h.matcherProg) (p.slot h.matcherCtx)
        (h.roAccs.map p.slot) (mp.toSlice p) sPreW = .ok () mid ∧
      h.counterparty.quoteRel sPreW.mem mid.mem q ∧
      h.evalWithQuote x q = .ok (a, mp, out, (h.preWrites a mp).words, (h.postWrites a mp q out).words) ∧
      post = (h.event a mp q out).nextState
        (Contract.writeWords (AccountView.dataPtr (p.slot h.target)) mid (h.postWrites a mp q out).words) ∧
      ∀ y : Ptr, OutsideMatcherAndTarget sPreW (p.slot h.matcherCtx) (p.slot h.target)
        (h.preWrites a mp).words (h.postWrites a mp q out).words y → post.mem y = s.mem y := by
  have hPreRun := preStage_ok_iff h bound packet reads
  rw [run_split_pre] at hRun
  change (SolanaM.bind _ _) s = .ok () post at hRun
  unfold SolanaM.bind at hRun
  rw [hPreRun] at hRun
  cases hPre : h.preEval x with
  | error _ =>
    rw [hPre] at hRun
    cases hRun
  | ok amp =>
    rcases amp with ⟨a, mp⟩
    rw [hPre] at hRun
    simp only [Query.result, Bind.bind, SolanaM.bind, (h.preWrites a mp).valid,
      wordStores_eq_tail, Pure.pure, SolanaM.pure] at hRun
    let sPreW := Contract.writeWords (AccountView.dataPtr (p.slot h.target)) s (h.preWrites a mp).words
    have hStep : (checkMatcher (p.slot h.matcherProg) (p.slot h.matcherCtx) p.pid h.err >>= fun _ =>
        invokeMatcher h.reserve (p.slot h.matcherProg) (p.slot h.matcherCtx)
          (h.roAccs.map p.slot) (mp.toSlice p) >>= fun _ =>
        h.quoteReader.run (p.slot h.matcherCtx) >>= fun q =>
        (h.validate a mp q).run >>= fun out =>
        (h.postWrites a mp q out).emit (AccountView.dataPtr (p.slot h.target))
          (h.event a mp q out).emit) sPreW = .ok () post := hRun
    rcases (bind_ok_iff ..).mp hStep with ⟨_, s1, hChk, h2⟩
    obtain ⟨hs1, hExec, hNePid, hOwn⟩ := (checkMatcher_ok_iff ..).mp hChk
    rw [hs1] at h2
    rcases (bind_ok_iff ..).mp h2 with ⟨_, mid, hInv, h3⟩
    have ⟨_, _, _, hFrameCpi⟩ := matcherCpi_frame (hSetup a mp hPre) hInv
    have hQuoteRel : h.counterparty.quoteRel sPreW.mem mid.mem (h.quoteReader.eval (p.slot h.matcherCtx) mid.mem) :=
      hAssume a mp mid hPre hInv
    rcases (bind_ok_iff ..).mp h3 with ⟨q, s3, hRead, h4⟩
    obtain ⟨hs3, _, rfl⟩ := (h.quoteReader.spec ..).mp hRead
    rw [hs3] at h4
    rcases (bind_ok_iff ..).mp h4 with ⟨out, s4, hVal, hEmit⟩
    rw [(h.validate a mp _).valid] at hVal
    cases hV : (h.validate a mp _).eval with
    | error _ =>
      rw [hV] at hVal
      cases hVal
    | ok out' =>
      rw [hV] at hVal
      obtain ⟨hOutEq, hs4⟩ := SvmStep.ok.inj hVal
      subst hOutEq
      rw [← hs4, (h.postWrites a mp _ out').valid, wordStores_eq_tail] at hEmit
      have hPost := (DeclEvent.emit_ok_iff _ _ post).mp hEmit
      have hEvQ : h.evalWithQuote x (h.quoteReader.eval (p.slot h.matcherCtx) mid.mem) =
          .ok (a, mp, out', (h.preWrites a mp).words,
            (h.postWrites a mp (h.quoteReader.eval (p.slot h.matcherCtx) mid.mem) out').words) := by
        simp only [evalWithQuote, Bind.bind, Except.bind, Pure.pure, Except.pure, hPre, hV]
      refine ⟨a, mp, mid, out', rfl, hExec, hNePid, hOwn, hInv, hQuoteRel, hEvQ, hPost, ?_⟩
      intro y ⟨hOutCtx, hOutPre, hOutPost⟩
      rw [hPost, declEvent_nextState_mem,
        writeWords_mem_outside _ _ _ y hOutPost,
        hFrameCpi y hOutCtx,
        writeWords_mem_outside _ _ _ y hOutPre]

/-! ### 5. Forward Settlement (`performs_forward`) -/

/-- **Forward Soundness / Settlement Theorem (`performs_forward`)**:
    Driven by `MatcherAssumption`: given pre-CPI success `h.preEval x = .ok (a, mp)`, valid matcher
    checks, a matcher CPI transition `sPreW → mid` satisfying `MatcherAssumption`, and contract
    acceptance of spec-compliant quotes (`hValidateOfSpec`), proves FORWARD that `h.run p s = .ok () post`
    succeeds with exact post-state, event, and joint postcondition `R a mp q out`! -/
theorem performs_forward (h : VerifiedMatcherCpiHandler ι len α β Quote)
    (bound : h.Bounded) (R : α → MatcherPayload → Quote → β → Prop)
    {x : Query.Inputs ι} {p : Query.Cursor ι} {s mid : SvmState}
    (packet : p.ix.len.toNat = x.ix.size) (reads : len.toNat ≤ x.ix.size → Query.Decodes len.toNat x p s)
    {a : α} {mp : MatcherPayload} (hPre : h.preEval x = .ok (a, mp))
    (hExec : (Contract.writeWords (AccountView.dataPtr (p.slot h.target)) s (h.preWrites a mp).words).readU8
      (p.slot h.matcherProg + ABI.accIsExecutableOffset) ≠ 0)
    (hNePid : readPubkey (Contract.writeWords (AccountView.dataPtr (p.slot h.target)) s (h.preWrites a mp).words)
      (AccountView.keyPtr (p.slot h.matcherProg)) ≠
      readPubkey (Contract.writeWords (AccountView.dataPtr (p.slot h.target)) s (h.preWrites a mp).words) p.pid)
    (hOwn : readPubkey (Contract.writeWords (AccountView.dataPtr (p.slot h.target)) s (h.preWrites a mp).words)
      (AccountView.ownerPtr (p.slot h.matcherCtx)) =
      readPubkey (Contract.writeWords (AccountView.dataPtr (p.slot h.target)) s (h.preWrites a mp).words)
        (AccountView.keyPtr (p.slot h.matcherProg)))
    (hInv : invokeMatcher h.reserve (p.slot h.matcherProg) (p.slot h.matcherCtx) (h.roAccs.map p.slot) (mp.toSlice p)
      (Contract.writeWords (AccountView.dataPtr (p.slot h.target)) s (h.preWrites a mp).words) = .ok () mid)
    (hQOk : h.quoteReader.ok (p.slot h.matcherCtx) mid.mem)
    (hAssume : MatcherAssumption h.counterparty (h.quoteReader.eval (p.slot h.matcherCtx))
      (Contract.writeWords (AccountView.dataPtr (p.slot h.target)) s (h.preWrites a mp).words).mem mid.mem)
    (hValidateOfSpec : ∀ q, h.counterparty.quoteRel
      (Contract.writeWords (AccountView.dataPtr (p.slot h.target)) s (h.preWrites a mp).words).mem mid.mem q →
      ∃ out, (h.validate a mp q).eval = .ok out ∧ R a mp q out) :
    let q := h.quoteReader.eval (p.slot h.matcherCtx) mid.mem
    ∃ (out : β) (post : SvmState),
      h.run p s = .ok () post ∧
      (h.validate a mp q).eval = .ok out ∧
      R a mp q out ∧
      post = (h.event a mp q out).nextState
        (Contract.writeWords (AccountView.dataPtr (p.slot h.target)) mid (h.postWrites a mp q out).words) := by
  dsimp only
  let sPreW := Contract.writeWords (AccountView.dataPtr (p.slot h.target)) s (h.preWrites a mp).words
  let q := h.quoteReader.eval (p.slot h.matcherCtx) mid.mem
  obtain ⟨out, hVal, hR⟩ := hValidateOfSpec q hAssume
  have hChk : checkMatcher (p.slot h.matcherProg) (p.slot h.matcherCtx) p.pid h.err sPreW = .ok () sPreW :=
    (checkMatcher_ok_iff ..).mpr ⟨rfl, hExec, hNePid, hOwn⟩
  have hRead : h.quoteReader.run (p.slot h.matcherCtx) mid = .ok q mid :=
    (h.quoteReader.spec ..).mpr ⟨rfl, hQOk, rfl⟩
  let midW := Contract.writeWords (AccountView.dataPtr (p.slot h.target)) mid (h.postWrites a mp q out).words
  let post := (h.event a mp q out).nextState midW
  have hEvEmit : (h.event a mp q out).emit midW = .ok () post :=
    (DeclEvent.emit_ok_iff _ midW post).mpr rfl
  have hPreRun := preStage_ok_iff h bound packet reads
  refine ⟨out, post, ?_, hVal, hR, rfl⟩
  rw [run_split_pre]
  change (SolanaM.bind _ _) s = .ok () post
  unfold SolanaM.bind
  rw [hPreRun, hPre]
  dsimp only [sPreW] at hChk
  simp only [Query.result, Bind.bind, SolanaM.bind, (h.preWrites a mp).valid, wordStores_eq_tail,
    Pure.pure, SolanaM.pure, hChk, hInv, hRead, (h.validate a mp q).valid, hVal,
    (h.postWrites a mp q out).valid]
  exact hEvEmit

/-! ### 6. Declarative `HandlerContract.Contract` Verification (`verify_matcher_contract`) -/

theorem matcherContract_foreign (h : VerifiedMatcherCpiHandler ι len α β Quote)
    (x : Query.Inputs ι) (q : Quote) {owner pid : Pubkey} (hNe : pid ≠ owner) :
    (h.matcherContract x q).Foreign owner pid := by
  unfold matcherContract
  cases h.evalWithQuote x q with
  | error _ => exact hNe
  | ok res =>
    rcases res with ⟨_, _, _, preW, postW⟩
    exact ⟨Update2.words_foreign _ preW hNe, Update2.words_foreign _ postW hNe⟩

theorem matcherContract_enabled (h : VerifiedMatcherCpiHandler ι len α β Quote)
    (safe : h.Safe) {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (index : ι → Fin ms.length) (q : Quote) :
    let x := Query.inputs c ms sg ix pid index
    (h.matcherContract x q).Enabled (fun _ _ => False) ⟨pid, ms, sg⟩ c.acctOrEmpty ↔
      ∃ res, h.evalWithQuote x q = .ok res := by
  let x := Query.inputs c ms sg ix pid index
  dsimp only [matcherContract]
  cases hEv : h.evalWithQuote x q with
  | error _ => simp [Contract.Enabled]
  | ok res =>
    rcases res with ⟨a, mp, out, preW, postW⟩
    obtain ⟨wr, own, hFitPre, hFitPost⟩ := safe x q a mp out preW postW hEv
    have hPreEn : (Contract.words (x.key h.target) preW).Enabled (fun _ _ => False) ⟨pid, ms, sg⟩ c.acctOrEmpty :=
      Contract.words_enabled wr own hFitPre
    have hMeta := (Contract.words (x.key h.target) preW).metadata c.acctOrEmpty (x.key h.target)
    have hPostEn : (Contract.words (x.key h.target) postW).Enabled (fun _ _ => False) ⟨pid, ms, sg⟩
        ((Contract.words (x.key h.target) preW).apply c.acctOrEmpty) :=
      Contract.words_enabled wr (hMeta.2.1.trans own) (hMeta.2.2.2.symm ▸ hFitPost)
    exact ⟨fun _ => ⟨_, rfl⟩, fun _ => ⟨hPreEn, hPostEn⟩⟩

/-- **End-to-End Matcher Contract Verification (`verify_matcher_contract`)**:
    Ties `VerifiedMatcherCpiHandler.run` directly to `matcherContract`:
    1. `matcherContract` is `Enabled` for the post-CPI quote `q` (under `h.Safe`),
    2. `matcherContract` is `Foreign` to every other program owner,
    3. Every byte of `target`'s data buffer in `post` equals the exact `matcherContract.apply`
       byte image (composing `preWrites` followed by `postWrites`),
    4. Every memory byte outside `{matcherCtx, target}` is preserved (`post.mem y = s.mem y`)! -/
theorem verify_matcher_contract (h : VerifiedMatcherCpiHandler ι len α β Quote)
    (safe : h.Safe) (bound : h.Bounded)
    {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (index : ι → Fin ms.length) {p : Query.Cursor ι} {s post : SvmState}
    (packet : p.ix.len.toNat = ix.size)
    (reads : len.toNat ≤ ix.size → Query.Decodes len.toNat (Query.inputs c ms sg ix pid index) p s)
    (hTargetNW : (AccountView.dataPtr (p.slot h.target)).toNat +
      (c.acctOrEmpty (ms[(index h.target).val].key)).data.size ≤ 2 ^ 64)
    (hTargetPre : ∀ off, off < (c.acctOrEmpty (ms[(index h.target).val].key)).data.size →
      s.mem (AccountView.dataPtr (p.slot h.target) + UInt64.ofNat off) =
        byteArrayRead (c.acctOrEmpty (ms[(index h.target).val].key)).data off)
    (hSetup : ∀ a mp, h.preEval (Query.inputs c ms sg ix pid index) = .ok (a, mp) →
      let sPreW := Contract.writeWords (AccountView.dataPtr (p.slot h.target)) s (h.preWrites a mp).words
      MatcherCpiSetup sPreW h.reserve (p.slot h.matcherCtx) (h.roAccs.map p.slot))
    (hTargetOutCtx : ∀ a mp, h.preEval (Query.inputs c ms sg ix pid index) = .ok (a, mp) →
      let sPreW := Contract.writeWords (AccountView.dataPtr (p.slot h.target)) s (h.preWrites a mp).words
      ∀ off, off < (c.acctOrEmpty (ms[(index h.target).val].key)).data.size →
        OutsideMatcherCtx sPreW (p.slot h.matcherCtx)
          (AccountView.dataPtr (p.slot h.target) + UInt64.ofNat off))
    (hAssume : ∀ a mp mid, h.preEval (Query.inputs c ms sg ix pid index) = .ok (a, mp) →
      let sPreW := Contract.writeWords (AccountView.dataPtr (p.slot h.target)) s (h.preWrites a mp).words
      invokeMatcher h.reserve (p.slot h.matcherProg) (p.slot h.matcherCtx)
        (h.roAccs.map p.slot) (mp.toSlice p) sPreW = .ok () mid →
      MatcherAssumption h.counterparty (h.quoteReader.eval (p.slot h.matcherCtx)) sPreW.mem mid.mem)
    (hRun : h.run p s = .ok () post) :
    let x := Query.inputs c ms sg ix pid index
    ∃ (a : α) (mp : MatcherPayload) (mid : SvmState) (out : β),
      let sPreW := Contract.writeWords (AccountView.dataPtr (p.slot h.target)) s (h.preWrites a mp).words
      let q := h.quoteReader.eval (p.slot h.matcherCtx) mid.mem
      let C := h.matcherContract x q
      h.preEval x = .ok (a, mp) ∧
      invokeMatcher h.reserve (p.slot h.matcherProg) (p.slot h.matcherCtx)
        (h.roAccs.map p.slot) (mp.toSlice p) sPreW = .ok () mid ∧
      h.evalWithQuote x q = .ok (a, mp, out, (h.preWrites a mp).words, (h.postWrites a mp q out).words) ∧
      h.counterparty.quoteRel sPreW.mem mid.mem q ∧
      C.Enabled (fun _ _ => False) ⟨pid, ms, sg⟩ c.acctOrEmpty ∧
      (∀ owner, pid ≠ owner → C.Foreign owner pid) ∧
      (∀ off, off < (c.acctOrEmpty (x.key h.target)).data.size →
        post.mem (AccountView.dataPtr (p.slot h.target) + UInt64.ofNat off) =
          byteArrayRead (C.apply c.acctOrEmpty (x.key h.target)).data off) ∧
      (∀ y : Ptr, OutsideMatcherAndTarget sPreW (p.slot h.matcherCtx) (p.slot h.target)
        (h.preWrites a mp).words (h.postWrites a mp q out).words y → post.mem y = s.mem y) := by
  let x := Query.inputs c ms sg ix pid index
  obtain ⟨a, mp, mid, out, hPre, _, _, _, hInv, hQuoteRel, hEvQ, hPost, hFrame⟩ :=
    h.performs_backward bound packet reads hSetup hAssume hRun
  let sPreW := Contract.writeWords (AccountView.dataPtr (p.slot h.target)) s (h.preWrites a mp).words
  let q := h.quoteReader.eval (p.slot h.matcherCtx) mid.mem
  obtain ⟨_, _, hFitPre, hFitPost⟩ := safe x q a mp out _ _ hEvQ
  have hEn : (h.matcherContract x q).Enabled (fun _ _ => False) ⟨pid, ms, sg⟩ c.acctOrEmpty :=
    (h.matcherContract_enabled safe index q).mpr ⟨_, hEvQ⟩
  have hCpiFrame := (matcherCpi_frame (hSetup a mp hPre) hInv).2.2.2
  let db1 := (Contract.words (x.key h.target) (h.preWrites a mp).words).apply c.acctOrEmpty
  have hSz1 : (db1 (x.key h.target)).data.size = (c.acctOrEmpty (x.key h.target)).data.size :=
    ((Contract.words (x.key h.target) (h.preWrites a mp).words).metadata c.acctOrEmpty (x.key h.target)).2.2.2
  have hMidBytes : ∀ off, off < (db1 (x.key h.target)).data.size →
      mid.mem (AccountView.dataPtr (p.slot h.target) + UInt64.ofNat off) =
        byteArrayRead (db1 (x.key h.target)).data off := fun off hoff => by
    have hoff0 : off < (c.acctOrEmpty (x.key h.target)).data.size := hSz1 ▸ hoff
    rw [hCpiFrame _ (hTargetOutCtx a mp hPre off hoff0)]
    exact mem_writeWords_eq_words (h.preWrites a mp).words hTargetNW hFitPre hTargetPre off hoff0
  have hPostBytes : ∀ off, off < (c.acctOrEmpty (x.key h.target)).data.size →
      post.mem (AccountView.dataPtr (p.slot h.target) + UInt64.ofNat off) =
        byteArrayRead ((h.matcherContract x q).apply c.acctOrEmpty (x.key h.target)).data off := fun off hoff => by
    have hCEq : (h.matcherContract x q).apply c.acctOrEmpty (x.key h.target) =
        (Contract.words (x.key h.target) (h.postWrites a mp q out).words).apply db1 (x.key h.target) := by
      unfold matcherContract
      change (match h.evalWithQuote x q with
        | .error _ => Contract.require false
        | .ok (_, _, _, preW, postW) =>
          Contract.seq (Contract.words (x.key h.target) preW) (Contract.words (x.key h.target) postW)).apply
          c.acctOrEmpty (x.key h.target) = _
      rw [hEvQ]
      rfl
    rw [hCEq, hPost, declEvent_nextState_mem]
    exact mem_writeWords_eq_words (h.postWrites a mp q out).words (hSz1.symm ▸ hTargetNW)
      (hSz1.symm ▸ hFitPost) hMidBytes off (hSz1.symm ▸ hoff)
  exact ⟨a, mp, mid, out, hPre, hInv, hEvQ, hQuoteRel, hEn,
    fun _ hNe => h.matcherContract_foreign x q hNe, hPostBytes, hFrame⟩

end VerifiedMatcherCpiHandler

end LeanSVM.Verify.DslMatcherCpi

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslMatcherCpi."
