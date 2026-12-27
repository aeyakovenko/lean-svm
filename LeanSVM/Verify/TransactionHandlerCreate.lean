import LeanSVM.Verify.CreateHandlerForm
import LeanSVM.Verify.DslCreateStepRun
import LeanSVM.Verify.TransactionHandler
import LeanSVM.Verify.DslPdaSignerRun

/-!
# What an instruction that creates an account did (`lean-svm#140`)

`Handler.ran_create` is `Handler.ran` for `Handler.createEntry`: the checks and writes of the handler, and `Created` for
the new account.
-/
set_option autoImplicit false

namespace LeanSVM.Verify
open LeanSVM LeanSVM.Verify ConstructiveChainAuto HandlerContract TxForward TxCommitFrame
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.CallRecord
open LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslCreateRecord

namespace Handler

variable {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-- The step reads only the declared accounts, so the accounts after them make no difference to it. -/
private theorem create_trailing {ι α β : Type} (create : CreateCall ι α β) (signer : PdaSigner ι) (v : α)
    (slot : UInt64) (new : β) (p : Query.Cursor ι) (rest : Query.Trailing) :
    create.run signer v slot new { p with rest := rest } = create.run signer v slot new p := rfl

theorem then_nothing {step : SolanaM Unit} {s t : SvmState} :
    (step >>= fun _ => Pure.pure ()) s = .ok () t ↔ step s = .ok () t := by
  change SolanaM.bind step _ s = _ ↔ _
  unfold SolanaM.bind
  cases step s
  all_goals exact Iff.rfl

/-- What a successful instruction of `createEntry` did.
- The new account is at the canonical address of its seeds (`PdaCheck.matchesPda_iff`), and the payer signed.
- The declared accounts are different accounts. The checks, reads and writes are those of `h`.
- The account was unused and is now an account of the program with the declared contents (`Created`). The bump in
  them is the one of the address. `payer` paid what the account lacked for its rent.
- The instruction data has at least the `len` bytes that `h` declares.
- Every call was to the System program. No other account changed, except by the writes of `h`.

`apart`: the handler writes neither the payer nor the new account itself. `nothing`: it has no `after`. -/
theorem ran_create {k n : Nat} {len : UInt64} {α β : Type} (h : UInt64 → Handler k (Fin n) len α β)
    {create : CreateCall (Fin n) α β} {dupErr : UInt64} (safe : (h c.slot).toUpdateN.Safe)
    (bound : (h c.slot).toUpdateN.Bounded) {calls : List CpiCall} (bounds : AgaveTxBounds c ms sg ix)
    (success : RanCalling (createEntry create h dupErr) c ms sg ix pid c' calls)
    (apart : ∀ i, (h c.slot).targets i ≠ create.payer ∧ (h c.slot).targets i ≠ create.address.account)
    (fits : n < 2 ^ 64 := by decide)
    (nothing : (h c.slot).after = fun _ _ _ _ => Pure.pure () := by rfl) :
    ∃ count : n ≤ ms.length,
      let x := trailingInputs c ms sg ix pid (prefixIndex n count) n
      ∃ (v : α) (new : β), len.toNat ≤ ix.size ∧ Saw x c ms sg ix pid ∧ (∀ i j, i ≠ j → x.key i ≠ x.key j) ∧
        create.address.matchesPda x = true ∧
        x.key create.payer ∈ sg ∧ x.key create.system = systemProgId ∧
        (∀ p ∈ (h c.slot).specs, p.2.Sat x p.1) ∧
        (h c.slot).read.eval x = .ok v ∧ ((h c.slot).compute v c.slot).eval = .ok new ∧
        (∀ i j, i ≠ j → x.key ((h c.slot).targets i) ≠ x.key ((h c.slot).targets j)) ∧
        Created c c' pid (x.key create.payer) (x.key create.address.account) create.size
          (create.contents v c.slot new (create.address.bump x)).words ∧
        (∀ call ∈ calls, call.programIs systemProgId) ∧
        WroteBut c c' pid
          (List.ofFn fun i => (x.key ((h c.slot).targets i), ((h c.slot).fields i v c.slot new).words))
          [x.key create.payer, x.key create.address.account] := by
  obtain ⟨st, post, same, stack, now, -, none, caller, privileges, lens, rent, policy, -, run, rfl, recorded⟩ := success
  obtain ⟨count, distinct⟩ := StrictInput.Prefix.of_ok dupErr bounds same fits run
  let b := distinct.slots
  have valid : ValidSerializedInput st ACC_MEM_LO b.specs (UInt64.ofNat ix.size) := by
    have v := validSerializedInput_of_mem_eq same (serializeTx_valid_input_of_bounds c ms sg ix pid bounds)
    rwa [TxSlotBundle.specs]
  let idx := prefixIndex n count
  have full : ∀ j : Fin n, b.nonDup (idx j) = true := fun j => distinct.full _ j.isLt
  let x := trailingInputs c ms sg ix pid idx n
  have clean : MemStackOr b.sPre st (fun _ => False) := fun a _ => congrFun same a
  have decodes : Query.Decodes 0 x (trailingCursor b idx n) st :=
    decodeTrailing b idx full clean (Nat.zero_le _) n count
  unfold createEntry at run
  rw [withPrefixTrailing_run n dupErr _ b valid count full] at run
  have hi : st.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    rw [stack]
    exact Nat.le_refl _
  let gate := create.address.gate
  have bounded : gate.bounded x := Classical.byContradiction fun out => by
    cases (runWithSigner_oob_rejects gate _ create.owned decodes out).symm.trans run
  obtain ⟨accepted, s1, checked, run, frame1, meta1, sp1⟩ := runWithSigner_ok_elim gate _ create.owned decodes bounded
    (by
      rw [stack]
      decide) (by
      rw [stack]
      decide) (gate.ptrsAbove_slots b idx full hi _ _ bounded) run
  rw [stack] at sp1
  obtain ⟨slot, w, time, run⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp run
  obtain ⟨slot', w', forward, is, -⟩ := fwd_getClockSlot s1 (by
    unfold MathSpecs.StackRoom
    rw [sp1]
    decide) (by
    rw [sp1]
    decide)
  cases forward.run.symm.trans time
  obtain rfl : slot = c.slot := is.trans (meta1.1.trans now)
  have shape := getClockSlot_frame (st := s1) time
  have sp : w.stackSp = STACK_MEM_HI - 184 := by
    rw [shape]
    change s1.stackSp - 40 = _
    rw [sp1]
    decide
  have fresh : MemStackOr b.sPre w (fun _ => False) := fun a ha =>
    (forward.mem a ha).trans ((frame1 a ha).trans (clean a ha))
  have record := gate.quiet _ _ _ _ checked
  obtain ⟨v, new, before, done, long, saw, sat, read, computed, ne, -, -, only, memory, wrote, stepped, agree, made,
    -⟩ :=
    ran_parsed ((h c.slot).withStep (create.run (gate.signer x))) safe bound b count full fresh run
  dsimp only [withStep] at stepped wrote sat read computed ne
  have inj : ∀ i j, idx i = idx j → i = j := fun _ _ => prefixIndex_injective
  have differ (i j : Fin n) (ne : i ≠ j) : x.key i ≠ x.key j :=
    txAccSpecs_nonDup_key_ne c ms sg (idx i).isLt (idx j).isLt (fun same => ne (inj _ _ (Fin.ext same)))
      (b.hNonDup _ (full i)) (b.hNonDup _ (full j))
  have silent : before.cpiCalls = [] := by
    rw [only, shape]
    exact record.calls.trans none
  -- The handler changed neither the payer nor the new account.
  have off (j : Fin n) (free : ∀ i, (h c.slot).targets i ≠ j) :
      (commitIx c ms sg before).acctOrEmpty (x.key j) = c.acctOrEmpty (x.key j) := by
    refine wrote.others _ fun member => ?_
    obtain ⟨p, listed, named⟩ := List.mem_map.mp member
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp listed
    exact differ _ j (free i) named
  have low : before.stackSp = STACK_MEM_HI - 184 := by
    rw [only]
    exact sp
  have plain : create.run (gate.signer x) v c.slot new (Query.slotCursor b idx) before = .ok () done := by
    have both : (create.run (gate.signer x) v c.slot new (Query.slotCursor b idx) >>= fun _ =>
        (h c.slot).after v c.slot new (trailingCursor b idx n)) before = .ok () done := stepped
    rw [nothing] at both
    exact then_nothing.mp both
  obtain ⟨signs, system, created, rest, sent⟩ := create.ran (gate.signer x) b idx full memory (by
      rw [only, shape]
      exact record.dataLens.trans lens) (by
      rw [only, shape]
      change CpiPolicyNested pid s1.cpiHandler
      rw [meta1.2.2.2.2.2]
      exact policy) (by
      rw [only, shape]
      exact record.rent.trans rent) (by
      rw [low]
      decide) (by
      rw [low]
      decide) (off _ fun i => (apart i).1) (off _ fun i => (apart i).2) plain
  have eq : (commitIx c ms sg post).acctOrEmpty = (commitIx c ms sg done).acctOrEmpty := funext fun q => by
    unfold Chain.acctOrEmpty
    rw [agree q]
  refine ⟨count, v, new, long, saw, differ, accepted, signs, system, sat, read, computed, ne, ?_, fun call listed => ?_,
    WroteBut.of_agree wrote (fun q free => ?_) rfl⟩
  · obtain ⟨unused, there, holds, stays, paid, kept, other, empty, wallet⟩ := created
    rw [← eq] at there holds stays paid kept
    exact ⟨unused, (agree _).trans there, holds, stays, paid, kept, other, empty, wallet⟩
  · rw [← recorded, made] at listed
    exact (sent call listed).resolve_left (by simp [silent])
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at free
    exact (agree q).trans (rest q free.1 free.2)

end Handler
end LeanSVM.Verify

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.Handler."
