import LeanSVM.Verify.TransactionHandlerCreate

/-!
# What an instruction that creates a token account did (`lean-svm#185`)

`Handler.ran_create_token` is `Handler.ran` for `Handler.createAccountEntry` with a `CreateTokenCall`.
-/
set_option autoImplicit false

namespace LeanSVM.Verify
open LeanSVM LeanSVM.Verify ConstructiveChainAuto HandlerContract TxForward TxCommitFrame
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.CallRecord
open LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslCreateRecord

namespace Handler

variable {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-- What a successful instruction did that creates a token account: as `ran_create`, with `CreatedToken` for the new
account. The handler is the one that got the signer of the new address. Every call was to the System program or to the
classic SPL Token program. The instruction data has at least the `len` bytes that `h` declares.
`nothing`: the handler has no `after`. -/
theorem ran_create_token {k n : Nat} {len : UInt64} {α β : Type}
    (h : PdaSigner (Fin n) → UInt64 → Handler k (Fin n) len α β) {create : CreateTokenCall (Fin n)}
    {dupErr : UInt64} (safe : ∀ signer, (h signer c.slot).toUpdateN.Safe)
    (bound : ∀ signer, (h signer c.slot).toUpdateN.Bounded) {calls : List CpiCall} (bounds : AgaveTxBounds c ms sg ix)
    (success : RanCalling (createAccountEntry (NewAccount.token create : NewAccount (Fin n) α β) h dupErr) c ms sg ix
      pid c' calls)
    (apart : ∀ signer i, (h signer c.slot).targets i ≠ create.payer ∧
      (h signer c.slot).targets i ≠ create.address.account)
    (fits : n < 2 ^ 64 := by decide)
    (nothing : ∀ signer, (h signer c.slot).after = fun _ _ _ _ => Pure.pure () := by
      intro _
      rfl) :
    ∃ count : n ≤ ms.length,
      let x := trailingInputs c ms sg ix pid (prefixIndex n count) n
      let g := h (create.address.gate.signer x) c.slot
      ∃ (v : α) (new : β), len.toNat ≤ ix.size ∧ Saw x c ms sg ix pid ∧ (∀ i j, i ≠ j → x.key i ≠ x.key j) ∧
        create.address.matchesPda x = true ∧
        x.key create.payer ∈ sg ∧ x.key create.system = systemProgId ∧ x.key create.tokenProgram = splTokenProgId ∧
        x.key create.mint ≠ nativeMintPubkey ∧
        (∀ p ∈ g.specs, p.2.Sat x p.1) ∧ g.read.eval x = .ok v ∧ (g.compute v c.slot).eval = .ok new ∧
        (∀ i j, i ≠ j → x.key (g.targets i) ≠ x.key (g.targets j)) ∧
        CreatedToken c c' (x.key create.payer) (x.key create.address.account) (x.key create.mint)
          (x.key create.authority) ∧
        (∀ call ∈ calls, call.programIs systemProgId ∨ call.programIs splTokenProgId) ∧
        WroteBut c c' pid (List.ofFn fun i => (x.key (g.targets i), (g.fields i v c.slot new).words))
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
  unfold createAccountEntry at run
  rw [withPrefixTrailing_run n dupErr _ b valid count full] at run
  have hi : st.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    rw [stack]
    exact Nat.le_refl _
  let gate := create.address.gate
  have bounded : gate.bounded x := Classical.byContradiction fun out => by
    cases (runWithSigner_oob_rejects gate _ (NewAccount.token create : NewAccount (Fin n) α β).owned decodes
        out).symm.trans run
  obtain ⟨accepted, s1, checked, run, frame1, meta1, sp1⟩ := runWithSigner_ok_elim gate _ (NewAccount.token create :
      NewAccount (Fin n) α β).owned decodes bounded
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
    ran_parsed ((h (gate.signer x) c.slot).withStep fun _ _ _ => create.run (gate.signer x)) (safe _) (bound _) b
      count full fresh run
  dsimp only [withStep] at stepped wrote sat read computed ne
  have inj : ∀ i j, idx i = idx j → i = j := fun _ _ => prefixIndex_injective
  have differ (i j : Fin n) (ne : i ≠ j) : x.key i ≠ x.key j :=
    txAccSpecs_nonDup_key_ne c ms sg (idx i).isLt (idx j).isLt (fun same => ne (inj _ _ (Fin.ext same)))
      (b.hNonDup _ (full i)) (b.hNonDup _ (full j))
  have silent : before.cpiCalls = [] := by
    rw [only, shape]
    exact record.calls.trans none
  -- The handler changed neither the payer nor the new account.
  have off (j : Fin n) (free : ∀ i, (h (gate.signer x) c.slot).targets i ≠ j) :
      (commitIx c ms sg before).acctOrEmpty (x.key j) = c.acctOrEmpty (x.key j) := by
    refine wrote.others _ fun member => ?_
    obtain ⟨p, listed, named⟩ := List.mem_map.mp member
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp listed
    exact differ _ j (free i) named
  have low : before.stackSp = STACK_MEM_HI - 184 := by
    rw [only]
    exact sp
  have plain : create.run (gate.signer x) (Query.slotCursor b idx) before = .ok () done := by
    have both : (create.run (gate.signer x) (Query.slotCursor b idx) >>= fun _ =>
        (h (gate.signer x) c.slot).after v c.slot new (trailingCursor b idx n)) before = .ok () done := stepped
    rw [nothing] at both
    exact then_nothing.mp both
  obtain ⟨signs, system, token, native, created, rest, sent⟩ := create.ran (gate.signer x) b idx full memory (by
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
      decide) (off _ fun i => (apart _ i).1) (off _ fun i => (apart _ i).2) plain
  have eq : (commitIx c ms sg post).acctOrEmpty = (commitIx c ms sg done).acctOrEmpty := funext fun q => by
    unfold Chain.acctOrEmpty
    rw [agree q]
  refine ⟨count, v, new, long, saw, differ, accepted, signs, system, token, native, sat, read, computed, ne, ?_,
    fun call listed => ?_, WroteBut.of_agree wrote (fun q free => ?_) rfl⟩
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
