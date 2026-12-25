import LeanSVM.Verify.SignedClosesForm
import LeanSVM.Verify.HandlerCloses
import LeanSVM.Verify.TransactionHandlerSignedWorks

/-!
# What a signed call followed by a close did, and when it succeeds (`lean-svm#199`)

`Handler.ran_signed_closes`: a successful instruction of `signedClosesEntry` is a successful instruction of
`signedEntry` followed by the close. So `ran_signed` applies to it unchanged, with its passed accounts.
`Handler.works_signed_closes`: if `signedEntry` succeeds, so does `signedClosesEntry`, given that the two balances, as
the call leaves them, fit in 64 bits together. `works_signed` gives the run of `signedEntry`.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.Handler
open LeanSVM LeanSVM.Verify ConstructiveChainAuto HandlerContract TxForward TxCommitFrame
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.CallRecord
open LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslPdaExt

variable {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-- `h` with the signed call as its last step, as `signedEntry` runs it. -/
private abbrev withCall {k n : Nat} {len : UInt64} {α β : Type}
    (h : UInt64 → VerifiedHandlerN k (Fin n) len α β) (call : BoundCpiSpecExt (Fin n) α β)
    (when_ : α → UInt64 → β → Bool) (signer : PdaSigner (Fin n)) (now : UInt64) : Handler k (Fin n) len α β :=
  { h now with after := fun a slot b p => if when_ a slot b then call.toAfterSigned signer a slot b p else pure () }

/-- On the state a transaction starts in, both entries are the same address check and clock read, followed by the
handler without and with the close. -/
private theorem split_signed {k n : Nat} {len : UInt64} {α β : Type} {authority : PdaGate (Fin n)}
    (h : UInt64 → VerifiedHandlerN k (Fin n) len α β) {call : BoundCpiSpecExt (Fin n) α β}
    {when_ : α → UInt64 → β → Bool} {dupErr : UInt64} {owned : authority.seeds.prog = .program}
    {unsigned : ∀ a slot b, call.signer a slot b = none} (target : Fin k) (dest : Fin n) {st : SvmState}
    (bounds : AgaveTxBounds c ms sg ix) (same : st.mem = (serializeTx c ms sg ix pid).mem)
    (distinct : StrictInput.Prefix n c ms sg ix pid) (count : n ≤ ms.length) :
    let p := trailingCursor distinct.slots (prefixIndex n count) n
    signedEntry authority h call when_ dupErr owned unsigned ACC_MEM_LO st =
        runWithSigner authority (fun signer p => getClockSlot >>= fun now =>
          (withCall h call when_ signer now).run (pure now) p) p owned st ∧
      signedClosesEntry authority h target dest call when_ dupErr owned unsigned ACC_MEM_LO st =
        runWithSigner authority (fun signer p => getClockSlot >>= fun now =>
          ((withCall h call when_ signer now).closes target dest).run (pure now) p) p owned st := by
  have valid : ValidSerializedInput st ACC_MEM_LO distinct.slots.specs (UInt64.ofNat ix.size) := by
    have v := validSerializedInput_of_mem_eq same (serializeTx_valid_input_of_bounds c ms sg ix pid bounds)
    rwa [TxSlotBundle.specs]
  have full : ∀ j : Fin n, distinct.slots.nonDup (prefixIndex n count j) = true := fun j => distinct.full _ j.isLt
  intro p
  constructor
  · unfold signedEntry entryPda
    rw [withPrefixTrailing_run n dupErr _ distinct.slots valid count full]
    rfl
  · unfold signedClosesEntry
    rw [withPrefixTrailing_run n dupErr _ distinct.slots valid count full]
    rfl

/-- A run that got past the address check of `authority` shows that whatever follows the check and the clock read runs
with one and the same signer, at the slot of the chain, in one and the same state. -/
private theorem enter {n : Nat} {authority : PdaGate (Fin n)} {owned : authority.seeds.prog = .program}
    {st post : SvmState} (same : st.mem = (serializeTx c ms sg ix pid).mem)
    (stack : st.stackSp = STACK_MEM_HI) (now : st.slot = c.slot) (distinct : StrictInput.Prefix n c ms sg ix pid)
    (count : n ≤ ms.length) {K₀ : PdaSigner (Fin n) → UInt64 → Query.Cursor (Fin n) → SolanaM Unit}
    (run : runWithSigner authority (fun signer p => getClockSlot >>= fun now => K₀ signer now p)
      (trailingCursor distinct.slots (prefixIndex n count) n) owned st = .ok () post) :
    ∃ (signer : PdaSigner (Fin n)) (w : SvmState),
      ∀ K : PdaSigner (Fin n) → UInt64 → Query.Cursor (Fin n) → SolanaM Unit,
        runWithSigner authority (fun signer p => getClockSlot >>= fun now => K signer now p)
          (trailingCursor distinct.slots (prefixIndex n count) n) owned st =
          K signer c.slot (trailingCursor distinct.slots (prefixIndex n count) n) w := by
  let b := distinct.slots
  let idx := prefixIndex n count
  have full : ∀ j : Fin n, b.nonDup (idx j) = true := fun j => distinct.full _ j.isLt
  let x := trailingInputs c ms sg ix pid idx n
  have clean : MemStackOr b.sPre st (fun _ => False) := fun a _ => congrFun same a
  have decodes : Query.Decodes 0 x (trailingCursor b idx n) st :=
    decodeTrailing b idx full clean (Nat.zero_le _) n count
  have hi : st.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    rw [stack]
    exact Nat.le_refl _
  have bounded : authority.bounded x := Classical.byContradiction fun out => by
    cases (runWithSigner_oob_rejects authority _ owned decodes out).symm.trans run
  obtain ⟨-, s1, checked, -, -, meta1, sp1⟩ := runWithSigner_ok_elim authority _ owned decodes bounded
    (by
      rw [stack]
      decide) (by
      rw [stack]
      decide) (authority.ptrsAbove_slots b idx full hi _ _ bounded) run
  rw [stack] at sp1
  obtain ⟨slot, w, forward, is, -⟩ := fwd_getClockSlot s1 (by
    unfold MathSpecs.StackRoom
    rw [sp1]
    decide) (by
    rw [sp1]
    decide)
  obtain rfl : slot = c.slot := is.trans (meta1.1.trans now)
  refine ⟨authority.signer x, w, fun K => ?_⟩
  unfold runWithSigner runWithPda
  rw [CheckedDispatch.bind_ok checked]
  exact CheckedDispatch.bind_ok forward.run

/-- `ran_signed_closes` on one given start state. -/
private theorem ran_at {k n : Nat} {len : UInt64} {α β : Type} {authority : PdaGate (Fin n)}
    (h : UInt64 → VerifiedHandlerN k (Fin n) len α β) {call : BoundCpiSpecExt (Fin n) α β}
    {when_ : α → UInt64 → β → Bool} {dupErr : UInt64} {owned : authority.seeds.prog = .program}
    {unsigned : ∀ a slot b, call.signer a slot b = none} (target : Fin k) (dest : Fin n)
    (safe : (h c.slot).toUpdateN.Safe) (bound : (h c.slot).toUpdateN.Bounded)
    (writableTarget : ∃ p ∈ (h c.slot).specs, p.1 = (h c.slot).targets target ∧ p.2.writable = true)
    (writableDest : ∃ p ∈ (h c.slot).specs, p.1 = dest ∧ p.2.writable = true)
    (separate : (h c.slot).targets target ≠ dest) (bounds : AgaveTxBounds c ms sg ix) {st post : SvmState}
    (same : st.mem = (serializeTx c ms sg ix pid).mem) (stack : st.stackSp = STACK_MEM_HI) (now : st.slot = c.slot)
    (none : st.cpiCalls = [])
    (run : signedClosesEntry authority h target dest call when_ dupErr owned unsigned ACC_MEM_LO st =
      .ok () post)
    (fits : n < 2 ^ 64) :
    ∃ (post₀ : SvmState) (count : n ≤ ms.length),
      let x := trailingInputs c ms sg ix pid (prefixIndex n count) n
      signedEntry authority h call when_ dupErr owned unsigned ACC_MEM_LO st = .ok () post₀ ∧
      post₀.cpiCalls = post.cpiCalls ∧
      ClosedInto c (commitIx c ms sg post₀) (commitIx c ms sg post) (x.key ((h c.slot).targets target))
        (x.key dest) := by
  obtain ⟨count, distinct⟩ := StrictInput.Prefix.of_ok dupErr bounds same fits run
  obtain ⟨without, with_⟩ := split_signed h (call := call) (when_ := when_) (dupErr := dupErr) (owned := owned)
    (unsigned := unsigned) target dest bounds same distinct count
  rw [with_] at run
  obtain ⟨signer, w, goes⟩ := enter same stack now distinct count run
  rw [goes (fun signer now p => ((withCall h call when_ signer now).closes target dest).run (pure now) p)] at run
  obtain ⟨done, closed, logs, ranH, close, _, sameCalls, l, rfl⟩ := run_closes _ target dest c.slot _ run
  have first : signedEntry authority h call when_ dupErr owned unsigned ACC_MEM_LO st =
      .ok () { done with logs := logs } := by
    rw [without]
    exact (goes _).trans ranH
  obtain ⟨total, sum, rfl⟩ : ∃ total : UInt64, _ ∧ closed = closedState _ _ total done := closeTo_ok close
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, saw, sat, _⟩ := signed_from h (dupErr := dupErr) (owned := owned)
    (unsigned := unsigned) safe bound bounds same stack now none first fits
  let b := distinct.slots
  let idx := prefixIndex n count
  let x := trailingInputs c ms sg ix pid idx n
  have full : ∀ j : Fin n, b.nonDup (idx j) = true := fun j => distinct.full _ j.isLt
  have writable (i : Fin n) (w : ∃ p ∈ (h c.slot).specs, p.1 = i ∧ p.2.writable = true) :
      metaIsWritable ms (x.key i) = true := by
    obtain ⟨p, listed, rfl, flag⟩ := w
    exact saw.writable _ ▸ (sat p listed).writable flag
  have neKey : b.key (idx ((h c.slot).targets target)) ≠ b.key (idx dest) := fun e => by
    have same_ := txAccSpecs_nonDup_unique c ms sg (idx _).isLt (idx _).isLt (b.hNonDup _ (full _))
      (b.hNonDup _ (full _)) e
    exact separate (Fin.ext same_)
  have logged (s : SvmState) (l' : List String) : commitIx c ms sg { s with logs := l' } = commitIx c ms sg s := by
    unfold commitIx
    simp only [commitIxAcctsGo_logs]
  refine ⟨_, count, first, sameCalls.symm, ?_⟩
  have shut := closed_commit b (full _) (full dest) neKey (writable _ writableTarget) (writable _ writableDest) sum
  rw [logged done logs]
  exact (logged (closedState (b.slotPtr (idx ((h c.slot).targets target))) (b.slotPtr (idx dest)) total done)
    l).symm ▸ shut

/-- **A successful instruction of `signedClosesEntry` is one of `signedEntry`, followed by the close.** `c₁` is what
`signedEntry` alone leaves, with the same calls, and `c'` is `c₁` with the record closed. -/
theorem ran_signed_closes {k n : Nat} {len : UInt64} {α β : Type} {authority : PdaGate (Fin n)}
    (h : UInt64 → VerifiedHandlerN k (Fin n) len α β) {call : BoundCpiSpecExt (Fin n) α β}
    {when_ : α → UInt64 → β → Bool} {dupErr : UInt64} {owned : authority.seeds.prog = .program}
    {unsigned : ∀ a slot b, call.signer a slot b = none} (target : Fin k) (dest : Fin n)
    (safe : (h c.slot).toUpdateN.Safe) (bound : (h c.slot).toUpdateN.Bounded)
    (writableTarget : ∃ p ∈ (h c.slot).specs, p.1 = (h c.slot).targets target ∧ p.2.writable = true)
    (writableDest : ∃ p ∈ (h c.slot).specs, p.1 = dest ∧ p.2.writable = true)
    (separate : (h c.slot).targets target ≠ dest) {calls : List CpiCall} (bounds : AgaveTxBounds c ms sg ix)
    (success : RanCalling (signedClosesEntry authority h target dest call when_ dupErr owned unsigned) c ms
      sg ix pid c' calls)
    (fits : n < 2 ^ 64 := by decide) :
    ∃ (c₁ : Chain) (count : n ≤ ms.length),
      let x := trailingInputs c ms sg ix pid (prefixIndex n count) n
      RanCalling (signedEntry authority h call when_ dupErr owned unsigned) c ms sg ix pid c₁ calls ∧
      ClosedInto c c₁ c' (x.key ((h c.slot).targets target)) (x.key dest) := by
  obtain ⟨st, post, same, stack, now, time, none, caller, privileges, lens, rent, policy, unlinked, run, rfl,
    recorded⟩ := success
  obtain ⟨post₀, count, first, calls_, shut⟩ := ran_at h target dest safe bound writableTarget writableDest separate
    bounds same stack now none run fits
  exact ⟨_, count, ⟨st, post₀, same, stack, now, time, none, caller, privileges, lens, rent, policy, unlinked, first,
    rfl,
    calls_.trans recorded⟩, shut⟩

/-- **If `signedEntry` succeeds, so does `signedClosesEntry`.** On one and the same start of a transaction: the same
called programs, the same calls made, and the accounts are those that `signedEntry` alone leaves with the record closed.
The one condition is that the lamports of the two accounts, as the call leaves them, fit in 64 bits together. -/
theorem works_signed_closes {k n : Nat} {len : UInt64} {α β : Type} {authority : PdaGate (Fin n)}
    (h : UInt64 → VerifiedHandlerN k (Fin n) len α β) {call : BoundCpiSpecExt (Fin n) α β}
    {when_ : α → UInt64 → β → Bool} {dupErr : UInt64} {owned : authority.seeds.prog = .program}
    {unsigned : ∀ a slot b, call.signer a slot b = none} (target : Fin k) (dest : Fin n)
    (safe : (h c.slot).toUpdateN.Safe) (bound : (h c.slot).toUpdateN.Bounded)
    (writableTarget : ∃ p ∈ (h c.slot).specs, p.1 = (h c.slot).targets target ∧ p.2.writable = true)
    (writableDest : ∃ p ∈ (h c.slot).specs, p.1 = dest ∧ p.2.writable = true)
    (separate : (h c.slot).targets target ≠ dest) (bounds : AgaveTxBounds c ms sg ix)
    {cpi : VerifyCpiHandler} {linked : List (List UInt8)} {returns : ReturnData}
    {post : SvmState}
    (run : signedEntry authority h call when_ dupErr owned unsigned ACC_MEM_LO
      (start c ms sg ix pid cpi linked returns) = .ok () post)
    (count : n ≤ ms.length)
    (shown : let x := trailingInputs c ms sg ix pid (prefixIndex n count) n
      Synced c ms sg post ∧ SlotsHeld (canonical (ix := ix) (sg := sg) bounds pid) post ∧
        ((commitIx c ms sg post).acctOrEmpty (x.key ((h c.slot).targets target))).owner = pid)
    (room : let x := trailingInputs c ms sg ix pid (prefixIndex n count) n
      ((commitIx c ms sg post).acctOrEmpty (x.key dest)).lamports.toNat +
        ((commitIx c ms sg post).acctOrEmpty (x.key ((h c.slot).targets target))).lamports.toNat < 2 ^ 64)
    (fits : n < 2 ^ 64 := by decide) :
    let x := trailingInputs c ms sg ix pid (prefixIndex n count) n
    ∃ post', signedClosesEntry authority h target dest call when_ dupErr owned unsigned ACC_MEM_LO
        (start c ms sg ix pid cpi linked returns) = .ok () post' ∧ post'.cpiCalls = post.cpiCalls ∧
      EndAccepted c ms sg pid post' ∧
      ClosedInto c (commitIx c ms sg post) (commitIx c ms sg post') (x.key ((h c.slot).targets target))
        (x.key dest) := by
  intro x
  let st := start c ms sg ix pid cpi linked returns
  have same : st.mem = (serializeTx c ms sg ix pid).mem := rfl
  obtain ⟨_, distinct⟩ := StrictInput.Prefix.of_ok dupErr bounds same fits run
  obtain ⟨without, with_⟩ := split_signed h (call := call) (when_ := when_) (dupErr := dupErr) (owned := owned)
    (unsigned := unsigned) target dest bounds same distinct count
  have inner := run
  rw [without] at inner
  obtain ⟨signer, w, goes⟩ := enter same rfl rfl distinct count inner
  rw [goes (fun signer now p => (withCall h call when_ signer now).run (pure now) p)] at inner
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, saw, sat, _⟩ := signed_from h (dupErr := dupErr) (owned := owned)
    (unsigned := unsigned) safe bound bounds same rfl rfl rfl run fits
  let b := distinct.slots
  let idx := prefixIndex n count
  have full : ∀ j : Fin n, b.nonDup (idx j) = true := fun j => distinct.full _ j.isLt
  have writable (i : Fin n) (w : ∃ p ∈ (h c.slot).specs, p.1 = i ∧ p.2.writable = true) :
      metaIsWritable ms (x.key i) = true := by
    obtain ⟨p, listed, rfl, flag⟩ := w
    exact saw.writable _ ▸ (sat p listed).writable flag
  have held (i : Fin n) (flag : ∃ p ∈ (h c.slot).specs, p.1 = i ∧ p.2.writable = true) (done : SvmState)
      (l : List String) (shape : post = { done with logs := l }) :
      (done.readU64 (b.slotPtr (idx i) + ABI.accLamportsOffset)).toNat =
        ((commitIx c ms sg post).acctOrEmpty (x.key i)).lamports.toNat := by
    have slot_ : (commitIx c ms sg post).accts (b.key (idx i)) =
        some (readChainAcctFromSlot post (b.key (idx i)) (b.slotPtr (idx i))
          (c.acctOrEmpty (b.key (idx i))).executable) := by
      refine commitIx_slot post _ (writable i flag) _ fun q' hq' key' nodup' => ?_
      have eq : q' = (idx i).val := txAccSpecs_nonDup_unique c ms sg hq' (idx i).isLt nodup'
        (b.hNonDup _ (full _)) key'
      subst eq
      rfl
    change _ = ((commitIx c ms sg post).acctOrEmpty (b.key (idx i))).lamports.toNat
    unfold Chain.acctOrEmpty
    rw [slot_, shape]
    rfl
  obtain ⟨post', done, total, logs, logs', shape, closedIs, ran', calls⟩ := closes_of_run _ target dest c.slot _ inner
    fun done shape => by
    obtain ⟨l, shape⟩ := shape
    change (done.readU64 (b.slotPtr (idx dest) + ABI.accLamportsOffset)).toNat +
      (done.readU64 (b.slotPtr (idx ((h c.slot).targets target)) + ABI.accLamportsOffset)).toNat < 2 ^ 64
    rw [held dest writableDest done l shape, held _ writableTarget done l shape]
    exact room
  have run' : signedClosesEntry authority h target dest call when_ dupErr owned unsigned ACC_MEM_LO st =
      .ok () post' := by
    rw [with_]
    exact (goes _).trans ran'
  obtain ⟨post₀, _, first, _, shut⟩ := ran_at h (dupErr := dupErr) (owned := owned) (unsigned := unsigned) target dest
    safe bound writableTarget writableDest separate bounds same rfl rfl rfl run' fits
  obtain rfl : post₀ = post := (SvmStep.ok.inj (first.symm.trans run)).2
  obtain ⟨synced, lengths, still⟩ := shown
  exact ⟨post', run', calls, EndAccepted.closed_synced (full _) (full _) (writable _ writableTarget) synced lengths
    still shape closedIs, shut⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.Handler."

end LeanSVM.Verify.Handler
