import LeanSVM.Verify.TransactionHandlerPda
import LeanSVM.Verify.TransactionHandlerWorks

/-!
# An instruction behind an address check succeeds (`lean-svm#137`)

`Handler.works_pda_no_call` is `Handler.works_no_call` for `Handler.entryPda`: the author shows in addition that the
check accepts the account (`matchesPda`). The search for the address and the clock are done here.
-/
set_option autoImplicit false

namespace LeanSVM.Verify
open LeanSVM LeanSVM.Verify ConstructiveChainAuto HandlerContract TxForward TxCommitFrame
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.DslPdaExt
open LeanSVM.Verify.DslStageRunKit

namespace Handler

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}

/-- The forward twin of `entryPda_checked`: when the check accepts, the entry does what the handler does with the signer
of the check, from a state `w` in which the accounts are as the transaction gave them. -/
theorem entryPda_runs {k n : Nat} {len : UInt64} {α β : Type} {check : PdaGate (Fin n)}
    (h : PdaSigner (Fin n) → UInt64 → Handler k (Fin n) len α β) {dupErr : UInt64}
    {owned : check.seeds.prog = .program} {pid : Pubkey} {st : SvmState} (bounds : AgaveTxBounds c ms sg ix)
    (same : st.mem = (serializeTx c ms sg ix pid).mem) (stack : st.stackSp = STACK_MEM_HI) (now : st.slot = c.slot)
    (count : n ≤ ms.length) (unique : ((ms.take n).map TxAccMeta.key).Nodup)
    (bounded : check.bounded (trailingInputs c ms sg ix pid (prefixIndex n count) n))
    (accepted : check.matchesPda (trailingInputs c ms sg ix pid (prefixIndex n count) n) = true) :
    ∃ w : SvmState, MemStackOr (canonical (ix := ix) (sg := sg) bounds pid).sPre w (fun _ => False) ∧ SameRecord st w ∧
      entryPda check h dupErr owned ACC_MEM_LO st =
        (h (check.signer (trailingInputs c ms sg ix pid (prefixIndex n count) n)) c.slot).run (pure c.slot)
          (trailingCursor (canonical bounds pid) (prefixIndex n count) n) w := by
  let S : StrictInput.Prefix n c ms sg ix pid := ⟨bounds, unique⟩
  let b : TxSlotBundle c ms sg ix pid ms.length := canonical bounds pid
  let idx := prefixIndex n count
  let x := trailingInputs c ms sg ix pid idx n
  have full : ∀ j : Fin n, b.nonDup (idx j) = true := fun j => S.full _ j.isLt
  have valid : ValidSerializedInput st ACC_MEM_LO b.specs (UInt64.ofNat ix.size) := by
    have v := validSerializedInput_of_mem_eq same (serializeTx_valid_input_of_bounds c ms sg ix pid bounds)
    rwa [TxSlotBundle.specs]
  have clean : MemStackOr b.sPre st (fun _ => False) := fun a _ => congrFun same a
  have decodes : Query.Decodes 0 x (trailingCursor b idx n) st :=
    decodeTrailing b idx full clean (Nat.zero_le _) n count
  have hi : st.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    rw [stack]
    exact Nat.le_refl _
  obtain ⟨s1, checked, frame1, meta1, sp1, -⟩ := check.exec decodes bounded (by
    rw [stack]
    decide) (by
    rw [stack]
    decide) (check.ptrsAbove_slots b idx full hi _ _ bounded)
  rw [show check.matchesPda x = true from accepted] at checked
  rw [stack] at sp1
  obtain ⟨slot, w, clock, is, -⟩ := fwd_getClockSlot s1 (by
    unfold MathSpecs.StackRoom
    rw [sp1]
    decide) (by
    rw [sp1]
    decide)
  obtain rfl : slot = c.slot := is.trans (meta1.1.trans now)
  have shape := getClockSlot_frame clock.run
  refine ⟨w, fun a ha => (clock.mem a ha).trans ((frame1 a ha).trans (clean a ha)),
    (check.quiet _ _ _ _ checked).trans ?_, ?_⟩
  · rw [shape]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · unfold entryPda
    rw [withPrefixTrailing_run n dupErr _ b valid count full]
    unfold runWithSigner runWithPda
    exact (CheckedDispatch.bind_ok checked).trans (CheckedDispatch.bind_ok clock.run)

/-- An instruction of `entryPda` whose handler makes no call succeeds and is a step of the transaction model. The check
accepts the account (`accepted`, and `bounded` says that its seeds lie within the accounts), and the handler with the
found bump passes its specs, `read` and `compute`. It made no call and wrote exactly the declared words. -/
theorem works_pda_no_call {k n : Nat} {len : UInt64} {α β : Type} {check : PdaGate (Fin n)}
    (h : PdaSigner (Fin n) → UInt64 → Handler k (Fin n) len α β) {dupErr : UInt64}
    {owned : check.seeds.prog = .program} (safe : ∀ signer, (h signer c.slot).toUpdateN.Safe)
    (bound : ∀ signer, (h signer c.slot).toUpdateN.Bounded)
    (quiet : ∀ signer v new p, (h signer c.slot).after v c.slot new p = Pure.pure ()) (d : Deployment)
    {cpi : VerifyCpiHandler} {linked : List (List UInt8)} {returns : ReturnData}
    (policy : CpiPolicyNested d.progId cpi) (unlinked : PinnedUnlinked linked)
    (entryIs : d.entrypoint ACC_MEM_LO (start c ms sg ix d.progId cpi linked returns) =
      entryPda check h dupErr owned ACC_MEM_LO (start c ms sg ix d.progId cpi linked returns))
    (signed : ExtendedSignerOk d.isOffCurve d.userSigns d.pdaSigns sg) (bounds : AgaveTxBounds c ms sg ix)
    (count : n ≤ ms.length) (unique : ((ms.take n).map TxAccMeta.key).Nodup) (long : len.toNat ≤ ix.size) :
    let x := trailingInputs c ms sg ix d.progId (prefixIndex n count) n
    let g := h (check.signer x) c.slot
    ∀ {v : α} {new : β}, check.bounded x → check.matchesPda x = true → (∀ p ∈ g.specs, p.2.Sat x p.1) →
      (∀ p ∈ g.distinct, x.key p.1 ≠ x.key p.2) → g.read.eval x = .ok v → (g.compute v c.slot).eval = .ok new →
      ∃ c', EntryStep d c (.ours ms sg ix []) c' ∧
        Wrote c c' d.progId (List.ofFn fun i => (x.key (g.targets i), (g.fields i v c.slot new).words)) ∧
        ∃ post, entryPda check h dupErr owned ACC_MEM_LO (start c ms sg ix d.progId cpi linked returns) = .ok () post ∧
          post.cpiCalls = [] ∧ c' = commitIx c ms sg post ∧ EndAccepted c ms sg d.progId post := by
  intro x g v new bounded accepted sat apart read computed
  let S : StrictInput.Prefix n c ms sg ix d.progId := ⟨bounds, unique⟩
  obtain ⟨w, fresh, record, runs⟩ := entryPda_runs h (dupErr := dupErr) (owned := owned)
    (st := start c ms sg ix d.progId cpi linked returns) bounds rfl rfl rfl count unique bounded accepted
  obtain ⟨before, only, stackOnly, -, -, wrote, finish⟩ :=
    run_from g (safe _) (bound _) bounds count (fun j => S.full _ j.isLt) long sat apart read computed fresh
  obtain ⟨last, ran_, sameCalls, agree, logs, shape⟩ := finish before (congrFun (quiet _ v new _) before)
  have silent : before.cpiCalls = [] := by
    rw [only]
    exact record.calls
  have accepted : EndAccepted c ms sg d.progId last :=
    shape ▸ (Synced.of_data_writes stackOnly silent).endAccepted
  have run := runs.trans ran_
  have none : last.cpiCalls = [] := by
    rw [sameCalls, silent]
  refine ⟨commitIx c ms sg last, .ours (cpi := cpi) (linked := linked) (returns := returns) policy signed bounds
    unlinked (entryIs.trans run) none accepted,
    ⟨wrote.owned, fun p member a found => (agree _).trans (wrote.written p member a found),
      fun q a found free => (agree _).trans (wrote.kept q a found free), fun q free => ?_, rfl, rfl⟩,
    last, run, none, rfl, accepted⟩
  refine Eq.trans ?_ (wrote.others q free)
  unfold Chain.acctOrEmpty
  rw [agree q]

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.Handler."

end Handler
end LeanSVM.Verify
