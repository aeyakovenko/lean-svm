import LeanSVM.Verify.AskHandlerRan
import LeanSVM.Verify.HandlerMeets

/-!
# What a handler that asks another program needs, in the words of an attempt (`lean-svm#191`)

`Attempt.met_ask`: a successful instruction was what the handler asks for, and it did what `AskHandler.Did` says.

`Attempt.meets_ask`: the instruction is what the handler asks for, it may make the call, and the called program answers
well (`AnswersWell`). Then it succeeds.

`AnswersWell` is what the author assumes about the called program. It says nothing about an account that the called
program resized, so an answer that is read from one is outside the theorem.
-/
set_option autoImplicit false

namespace LeanSVM.Verify
open LeanSVM LeanSVM.Verify ConstructiveChainAuto HandlerContract TxForward TxCommitFrame
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.CallRecord LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslStageRunKit

/-- The handler takes the answer that it finds in the accounts `y`: they meet `answerSpecs`, `answer` reads them, and
`settle` accepts what was read. -/
def AskHandler.Takes {k m : Nat} {ι α β γ δ : Type} {len : UInt64} (h : AskHandler k m ι len α β γ δ)
    (y : Query.Inputs ι) (v : α) (slot : UInt64) (new : β) : Prop :=
  (∀ p ∈ h.answerSpecs, p.2.Sat y p.1) ∧
    ∃ g d, (h.answer v new).eval y = .ok g ∧ (h.settle v slot new g).eval = .ok d

namespace Attempt
variable {entryPoint : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entryPoint op n)
  {k m : Nat} {len : UInt64} {α β γ δ : Type}

/-- What a handler reads of this attempt when the accounts are as in `c₂`. -/
def inputsOn (c₂ : Chain) : Query.Inputs (Fin n) :=
  trailingInputs c₂ d.metas d.sg d.ix d.pid (prefixIndex n d.enough) n

/-- What it means that the accounts `c₂` pass a check for a record of a program that account `j` names: `R.account
{ owner := .account j }`. -/
theorem sat_answer (c₂ : Chain) (i j : Fin n) (spec : AccountSpec (Fin n)) {size : UInt64} {marker : UInt32}
    (small : (c₂.acctOrEmpty (d.key i)).data.size < 2 ^ 64) (owner : spec.owner = .account j)
    (reads : spec.writable = false) (unsigned : spec.signer = false) (magic : spec.magic = none)
    (tag : spec.tag = some (0, marker)) (exact_ : spec.exactSize = some size) (least : spec.minSize ≤ size) :
    spec.Sat (d.inputsOn c₂) i ↔ IsRecord (c₂.acctOrEmpty (d.key i)) (d.key j) size marker := by
  have sized : UInt64.ofNat (c₂.acctOrEmpty (d.key i)).data.size = size ↔
      (c₂.acctOrEmpty (d.key i)).data.size = size.toNat := by
    constructor
    · intro e
      rw [← e, UInt64.toNat_ofNat', Nat.mod_eq_of_lt small]
    · intro e
      rw [e, UInt64.ofNat_toNat]
  constructor
  · intro s
    have live := s.lamports (by
      rw [owner]
      rfl)
    have owned := s.owner
    rw [owner] at owned
    exact ⟨live, owned, sized.mp (s.exactSize size exact_), s.tag 0 marker tag⟩
  · rintro ⟨live, owned, len, tagged⟩
    refine ⟨fun e => ?_, fun e => ?_, ?_, fun _ => ?_, fun off v e => ?_, fun off v e => ?_, fun _ => live,
      fun m e => ?_⟩
    · rw [reads] at e
      cases e
    · rw [unsigned] at e
      cases e
    · rw [owner]
      exact owned
    · change spec.minSize ≤ UInt64.ofNat (c₂.acctOrEmpty (d.key i)).data.size
      rw [sized.mpr len]
      exact least
    · rw [magic] at e
      cases e
    · rw [tag] at e
      cases e
      exact tagged
    · rw [exact_] at e
      cases e
      exact sized.mpr len

/-- **A successful instruction met the handler, and did what the handler declares.** -/
theorem met_ask_routed (h : UInt64 → AskHandler k m (Fin n) len α β γ δ) {dupErr tooMany : UInt64}
    (routed : Routes entryPoint op
      (CheckedDispatch.upTo n (h d.c.slot).call.more (AskHandler.entry h getClockSlot dupErr) tooMany))
    (checked : (h d.c.slot).Checked d.c.slot) (ok : d.ok)
    (fits : n + (h d.c.slot).call.more < 2 ^ 64 := by decide) :
    d.MeetsPassed (h d.c.slot).toHandler (h d.c.slot).call.more ∧
      (h d.c.slot).Did d.cpi d.c d.committed d.pid d.calls d.inputsOn := by
  have small : n < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) fits
  obtain ⟨post, run, accepted⟩ := ok
  have committed : d.committed = commitIx d.c d.metas d.sg post := by
    unfold Attempt.committed
    rw [d.result_of_run run accepted]
  have calls : d.calls = post.cpiCalls := by
    unfold Attempt.calls
    rw [d.result_of_run run accepted]
  rw [d.at_start routed, CheckedDispatch.upTo_run (st := d.start) d.fits rfl fits] at run
  by_cases few : d.metas.length < n
  · rw [ite_eq_left few] at run
    cases run
  by_cases many : n + (h d.c.slot).call.more < d.metas.length
  · rw [ite_eq_right few, ite_eq_left many] at run
    cases run
  rw [ite_eq_right few, ite_eq_right many] at run
  obtain ⟨_, parsed⟩ := StrictInput.Prefix.of_ok dupErr d.fits
    (show d.start.mem = (serializeTx d.c d.metas d.sg d.ix d.pid).mem from rfl) small run
  obtain ⟨_, did⟩ := AskHandler.ran h d.c d.committed d.metas d.sg d.ix d.pid dupErr d.calls d.cpi d.fits small checked
    ⟨d.start, post, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, d.policy, d.unlinked, run, committed, calls.symm⟩
  have ⟨v, new, _, _, _, _, _, sat, read, computed, _⟩ := did
  exact ⟨⟨by omega, parsed.unique, sat, v, new, read, computed⟩, did⟩

/-- `met_ask_routed` behind a dispatch table. -/
theorem met_ask (h : UInt64 → AskHandler k m (Fin n) len α β γ δ) {dupErr tooMany bad : UInt64}
    {rows : CheckedDispatch.OpcodeRows} (table : entryPoint = CheckedDispatch.dispatchRows rows bad)
    (member : (op, CheckedDispatch.upTo n (h d.c.slot).call.more (AskHandler.entry h getClockSlot dupErr) tooMany) ∈
      rows)
    (checked : (h d.c.slot).Checked d.c.slot) (ok : d.ok)
    (fits : n + (h d.c.slot).call.more < 2 ^ 64 := by decide) (unique : (rows.map Prod.fst).Nodup := by decide) :
    d.MeetsPassed (h d.c.slot).toHandler (h d.c.slot).call.more ∧
      (h d.c.slot).Did d.cpi d.c d.committed d.pid d.calls d.inputsOn :=
  d.met_ask_routed h (Routes.of_rows table member unique) checked ok fits

/-- The called program accepts the request, on the accounts as the writes before the call leave them and within
Solana's limits (`Accepts`). And whatever it then leaves, the handler takes it as an answer. -/
def AnswersWell (H : AskHandler k m (Fin n) len α β γ δ) (v : α) (new : β) : Prop :=
  let program := H.call.target.eval d.inputs
  let data := (H.call.data v d.c.slot new).toBytes
  let accounts := Handler.calledWith d.inputs H.call v d.c.slot new
  ∀ c₁, Wrote d.c c₁ d.pid (d.writes H.toHandler v new) →
    Accepts d.cpi program data accounts c₁ ∧
    ∀ c₂, AfterCall d.cpi program data accounts c₁ c₂ → H.Takes (d.inputsOn c₂) v d.c.slot new

/-- `AnswersWell` for a handler that writes nothing before the call: it is enough to look at the accounts as they are
when the instruction starts. -/
theorem answersWell_of_start {H : AskHandler k m (Fin n) len α β γ δ} {v : α} {new : β}
    (none_ : d.writes H.toHandler v new = [])
    (accepts : Accepts d.cpi (H.call.target.eval d.inputs) (H.call.data v d.c.slot new).toBytes
      (Handler.calledWith d.inputs H.call v d.c.slot new) d.c)
    (takes : ∀ c₂, AfterCall d.cpi (H.call.target.eval d.inputs) (H.call.data v d.c.slot new).toBytes
      (Handler.calledWith d.inputs H.call v d.c.slot new) d.c c₂ → H.Takes (d.inputsOn c₂) v d.c.slot new) :
    d.AnswersWell H v new := by
  intro c₁ wrote
  rw [none_] at wrote
  have same : ∀ key, c₁.acctOrEmpty key = d.c.acctOrEmpty key := fun key => wrote.others key List.not_mem_nil
  exact ⟨accepts.of_same same wrote.sysvars.symm, fun c₂ left => takes c₂ (left.of_same same wrote.sysvars.symm)⟩

/-- **An instruction that meets the handler succeeds, if it may make the call and the called program answers well.**
A call to this program itself is refused, so the target must be another one. -/
theorem meets_ask_routed (h : UInt64 → AskHandler k m (Fin n) len α β γ δ) {dupErr tooMany : UInt64}
    (routed : Routes entryPoint op
      (CheckedDispatch.upTo n (h d.c.slot).call.more (AskHandler.entry h getClockSlot dupErr) tooMany))
    (checked : (h d.c.slot).Checked d.c.slot)
    (apart : ∀ p ∈ (h d.c.slot).distinct, p.1 ≠ p.2) (long : len.toNat ≤ d.ix.size)
    (met : d.MeetsPassed (h d.c.slot).toHandler (h d.c.slot).call.more)
    (calls : ∀ v new, (h d.c.slot).read.eval d.inputs = .ok v → ((h d.c.slot).compute v d.c.slot).eval = .ok new →
      (h d.c.slot).call.target.eval d.inputs ≠ d.pid ∧
      Handler.CanCall d.inputs d.sg ((h d.c.slot).call.target.eval d.inputs) (h d.c.slot).call v d.c.slot new ∧
      Handler.PassedFits d.inputs (h d.c.slot).call ∧ d.AnswersWell (h d.c.slot) v new)
    (kept : ∀ i a slot new, (h d.c.slot).call.target.apartFrom ((h d.c.slot).targets i)
      (((h d.c.slot).fields i a slot new).words.map Prod.fst) = true := by seeds_apart)
    (fits : n + (h d.c.slot).call.more < 2 ^ 64 := by decide) : d.ok := by
  obtain ⟨few, unique, sat, v, new, read, computed⟩ := met
  obtain ⟨other, can, passed, answers⟩ := calls v new read computed
  let H := h d.c.slot
  let b : TxSlotBundle d.c d.metas d.sg d.ix d.pid d.metas.length := canonical d.fits d.pid
  let idx := prefixIndex n d.enough
  let p : Query.Cursor (Fin n) := trailingCursor b idx n
  let S : StrictInput.Prefix n d.c d.metas d.sg d.ix d.pid := ⟨d.fits, unique⟩
  have full : ∀ j : Fin n, b.nonDup (idx j) = true := fun j => S.full _ j.isLt
  have apartKeys : ∀ p ∈ H.distinct, d.inputs.key p.1 ≠ d.inputs.key p.2 := fun p listed =>
    d.apart_of_first unique (apart p listed)
  have evaluated : H.toHandler.toUpdateN.eval d.inputs d.c.slot = .ok (fun i => (H.fields i v d.c.slot new).words) :=
    (H.toHandler.toUpdateN.eval_ok d.inputs d.c.slot _).mpr
      ⟨long, v, (guardedRead_eval_ok_iff _ _ _ _ d.inputs v).mpr ⟨sat, apartKeys, read⟩, new, computed, rfl⟩
  obtain ⟨-, each⟩ := checked.safe d.inputs d.c.slot _ evaluated
  let dep : Deployment :=
    { progId := d.pid, entrypoint := Handler.entry (fun t => (h t).whole) getClockSlot dupErr,
      isOffCurve := fun _ => False, isProgPda := fun _ => False, userSigns := fun _ => True, pdaSigns := fun _ => True }
  have works := Handler.works_stored (fun t => (h t).whole) checked.safe checked.bounded (dupErr := dupErr) dep
    (ms := d.metas) (sg := d.sg) (ix := d.ix) (cpi := d.cpi) (linked := d.linked) (returns := d.returns) d.policy
    d.unlinked rfl (fun _ _ => Or.inl ⟨trivial, fun f => f⟩) d.fits d.enough unique long sat apartKeys read computed
    (fun w frame at_ => by
      let before : SvmState := writeWordsN k (fun i => b.dataPtr (idx (H.targets i)))
        (fun i => (H.fields i v d.c.slot new).words) w
      change ∃ done, H.rest v d.c.slot new p before = .ok () done ∧ EndAccepted d.c d.metas d.sg d.pid done
      have dirtyOk : ∀ i ∈ slotsListN k fun j => idx (H.targets j), AskHandler.Touched d.fits d.pid n i := by
        intro i member
        obtain ⟨j, rfl⟩ := (DslLedgerExt.mem_slotsListN_iff ..).mp member
        exact ⟨full _, (H.targets j).isLt, (each j).1⟩
      have beforeDecodes := decode_after_call (l := len.toNat) d.fits
        (AskHandler.kept_of_writes d.fits dirtyOk at_.memory) idx full long d.enough
      -- the call is not to this program
      have own : readPubkey before p.pid = d.pid := beforeDecodes.key .program trivial
      have prog : readPubkey before (AccountView.keyPtr (p.slot H.call.progSlot)) = d.inputs.key H.call.progSlot :=
        (beforeDecodes.key (.account H.call.progSlot) trivial).trans rfl
      have notSelf : pubkeyEq (AccountView.keyPtr (p.slot H.call.progSlot)) p.pid before = .ok false before :=
        (pubkeyEq_ok_iff ..).mpr ⟨(decide_eq_false (by
          rw [own, prog, can.program]
          exact other)).symm, rfl⟩
      -- the call succeeds
      have target := Handler.target_read d.fits d.enough unique (checked.inside d.inputs sat) (targets := H.targets)
        (fields := fun i => (H.fields i v d.c.slot new).words) frame (fun i => (each i).2.2)
        (fun i => kept i v d.c.slot new) at_.memory
      have targetOk := (requireProgTarget_ok_iff _ H.call.target _ H.call.err _ _).mpr
        ⟨rfl, prog.trans (can.program.trans target.symm)⟩
      obtain ⟨after, called⟩ := Handler.call_step checked.sized (checked.unsigned _ _ _) d.fits d.enough unique
        (fun i member => (dirtyOk i member).2.2) can.program can.different
        (fun e listed => ⟨can.writable e listed, can.signed e listed⟩) passed (fun c₁ wrote => (answers c₁ wrote).1)
        targetOk at_
      -- and the answer is taken
      obtain ⟨afterKept, left, -⟩ := AskHandler.after_call checked.sized d.fits d.enough unique dirtyOk
        (checked.unsigned v d.c.slot new) at_.memory at_.stack at_.privileges at_.lens at_.clock called
      rw [at_.handler] at left
      rw [show (trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex n d.enough) n).key (h d.c.slot).call.progSlot =
        (h d.c.slot).call.target.eval d.inputs from can.program] at left
      obtain ⟨answerSat, g, e, answered, settled⟩ := (answers _ at_.wrote).2 _ left
      have decodes := decode_after_call (l := len.toNat) d.fits afterKept idx full long d.enough
      have answerRun : (guardedRead H.answerSpecs H.errAlias [] (H.answer v new)).run p after = .ok g after := by
        rw [(guardedRead H.answerSpecs H.errAlias [] (H.answer v new)).valid decodes
          (checked.answerBounded v new _ long)]
        exact congrArg (Query.result after) ((guardedRead_eval_ok_iff _ _ _ _ _ _).mpr
          ⟨answerSat, fun _ listed => absurd listed List.not_mem_nil, answered⟩)
      have settleRun : (H.settle v d.c.slot new g).run after = .ok e after := by
        rw [Scalar.valid, settled]
        rfl
      let written := writeWordsN m (fun i => b.dataPtr (idx (H.replyTargets i)))
        (fun i => (H.replies i v d.c.slot new g e).words) after
      obtain ⟨last, log, -⟩ := Contract.logged (H.event v d.c.slot new g e).id (H.event v d.c.slot new g e).a
        (H.event v d.c.slot new g e).b (H.event v d.c.slot new g e).c (H.event v d.c.slot new g e).d written
      have stored : emitTargets m H.replyTargets (fun i => H.replies i v d.c.slot new g e) p
          (H.event v d.c.slot new g e).emit after = .ok () last := by
        rw [emitTargets_valid, Handler.wordStoresN_run]
        exact log.run
      -- the writes after the call change account data only
      obtain ⟨-, replyEach⟩ := checked.replySafe d.inputs (d.inputsOn (commitIx d.c d.metas d.sg after))
        v new g e rfl rfl rfl
        (fun i j ne => d.apart_of_first unique ne) sat apartKeys read computed answerSat answered settled
      have logs : ∃ l, last = { written with logs := l } := by
        have r := log.run
        cases r
        exact ⟨_, rfl⟩
      obtain ⟨l, same⟩ := logs
      obtain ⟨synced, held⟩ := at_.synced_call checked.sized d.fits full called
      have replied := DslPostStage.writeWordsN_memStackOr (b := b) (fun i => idx (H.replyTargets i))
        (fun i => (H.replies i v d.c.slot new g e).words) after (fun _ => full _) (fun i => (replyEach i).2.2.1)
      have calls : last.cpiCalls = after.cpiCalls := by
        rw [same]
        exact (congrArg SvmState.cpiCalls (Handler.writeWordsN_mem_only after m _ _)).trans rfl
      have accepted := (synced.data_writes held calls (show MemStackOr after last _ by
        rw [same]
        exact replied)).1.endAccepted (program := d.pid)
      exact ⟨last, (CheckedDispatch.bind_ok notSelf).trans ((CheckedDispatch.bind_ok rfl).trans
        ((CheckedDispatch.bind_ok called).trans ((CheckedDispatch.bind_ok answerRun).trans
          ((CheckedDispatch.bind_ok settleRun).trans stored)))), accepted⟩)
  obtain ⟨_, _, _, post, _, _, _, run, -, -, -, -, -, accepted⟩ := works
  -- `whole` only logs one line more
  obtain ⟨_, w, clock, rfl⟩ := fwd_getClockSlot_at_entry d.start rfl
  have valid : ValidSerializedInput d.start ACC_MEM_LO b.specs (UInt64.ofNat d.ix.size) := by
    have is := validSerializedInput_of_mem_eq
      (show d.start.mem = (serializeTx d.c d.metas d.sg d.ix d.pid).mem from rfl)
      (serializeTx_valid_input_of_bounds d.c d.metas d.sg d.ix d.pid d.fits)
    rwa [TxSlotBundle.specs]
  have route (R : Query.Cursor (Fin n) → UInt64 → SolanaM Unit) :
      withPrefixTrailing n ACC_MEM_LO dupErr (fun cur => getClockSlot >>= fun t => R cur t) d.start =
        R p d.start.slot w := by
    rw [withPrefixTrailing_run n dupErr _ b valid d.enough full]
    exact CheckedDispatch.bind_ok clock.run
  have longer : (H.whole).run (pure d.c.slot) p w = .ok () post :=
    (route (fun cur t => (h t).whole.run (pure t) cur)).symm.trans run
  rw [AskHandler.run_whole] at longer
  obtain ⟨_, last, ran, log⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp longer
  have accepted' : EndAccepted d.c d.metas d.sg d.pid last := by
    cases log
    exact accepted
  refine ⟨last, ?_, accepted'⟩
  have enough := d.enough
  rw [d.at_start routed, CheckedDispatch.upTo_run (st := d.start) d.fits rfl fits, ite_eq_right (by omega),
    ite_eq_right (by omega)]
  exact (route (fun cur t => (h t).run (pure t) cur)).trans ran
/-- `meets_ask_routed` behind a dispatch table. -/
theorem meets_ask (h : UInt64 → AskHandler k m (Fin n) len α β γ δ) {dupErr tooMany bad : UInt64}
    {rows : CheckedDispatch.OpcodeRows} (table : entryPoint = CheckedDispatch.dispatchRows rows bad)
    (member : (op, CheckedDispatch.upTo n (h d.c.slot).call.more (AskHandler.entry h getClockSlot dupErr) tooMany) ∈
      rows)
    (checked : (h d.c.slot).Checked d.c.slot)
    (apart : ∀ p ∈ (h d.c.slot).distinct, p.1 ≠ p.2) (long : len.toNat ≤ d.ix.size)
    (met : d.MeetsPassed (h d.c.slot).toHandler (h d.c.slot).call.more)
    (calls : ∀ v new, (h d.c.slot).read.eval d.inputs = .ok v → ((h d.c.slot).compute v d.c.slot).eval = .ok new →
      (h d.c.slot).call.target.eval d.inputs ≠ d.pid ∧
      Handler.CanCall d.inputs d.sg ((h d.c.slot).call.target.eval d.inputs) (h d.c.slot).call v d.c.slot new ∧
      Handler.PassedFits d.inputs (h d.c.slot).call ∧ d.AnswersWell (h d.c.slot) v new)
    (kept : ∀ i a slot new, (h d.c.slot).call.target.apartFrom ((h d.c.slot).targets i)
      (((h d.c.slot).fields i a slot new).words.map Prod.fst) = true := by seeds_apart)
    (fits : n + (h d.c.slot).call.more < 2 ^ 64 := by decide) (unique : (rows.map Prod.fst).Nodup := by decide) :
    d.ok :=
  d.meets_ask_routed h (Routes.of_rows table member unique) checked apart long met calls kept fits

end Attempt

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.Attempt."

end LeanSVM.Verify
