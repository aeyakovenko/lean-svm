import LeanSVM.Verify.Transaction

/-!
# The older models inside `Transactions` (`lean-svm#185`)

* Every successful or failed step of this program in the older one-instruction relations, and every passing of
  time, is a step or sequence of `Transactions`, **from a state with no 0-lamport account** (`LiveChain`, which
  Solana guarantees between transactions and `Transactions.live` keeps) and at sizes a real transaction can have
  (`AgaveTxBounds`).
* An older "external transaction" is included only when it is one other-program instruction under
  `AgaveExternalIxStep` with a `LiveChain` result. The older external conditions are weaker than that rule
  (they allow states that the rule does not), so older sequences with arbitrary external steps are NOT included.
* There is no theorem for whole `ChainTrace` or `ExtendedChainTrace` values: their steps carry no label to
  state these conditions on. Their single steps are covered by the theorems below.
* The message layer's `execMultiIxTx` is a `TransactionStep`, or changes nothing.

These carry histories over, not theorems about a handler, and they assume:
`transactions_of_dslChainReach`: one call handler for the whole history, satisfying `CpiPolicyNested`, and every
step is an `IncludedDslStep`.
`transactionStep_of_execMultiIxTx`: such a handler, signers allowed by `ExtendedSignerOk`, an executor of other
programs that obeys `AgaveExternalIxStep` and keeps the sysvars, and instructions of possible size.
-/

set_option autoImplicit false

namespace LeanSVM.Verify
open LeanSVM.Verify.DslLiveness

variable {d : Deployment}

/-- A one-instruction transaction of the older relations is a `TransactionStep`. -/
theorem transactionStep_of_executeChainTxnWithCpi {c : Chain} (live : LiveChain c)
    (accounts : List TxAccMeta) (signers : List Pubkey) (data : ByteArray) {cpi : VerifyCpiHandler}
    (policy : CpiPolicyNested d.progId cpi)
    (signed : ExtendedSignerOk d.isOffCurve d.userSigns d.pdaSigns signers)
    (bounds : AgaveTxBounds c accounts signers data) :
    ∃ entries, TransactionStep d c entries
      (executeChainTxnWithCpi c d.progId d.entrypoint accounts signers data cpi) := by
  unfold executeChainTxnWithCpi
  dsimp only
  cases run : d.entrypoint ACC_MEM_LO (serializeTxWithCpi c accounts signers data d.progId cpi) with
  | err _ _ =>
    refine ⟨[], ?_⟩
    have h := TransactionStep.transaction (d := d) (ReachChain.nil (Step := EntryStep d) c)
    rwa [reapZeroLamportAccounts_eq_self_of_live live] at h
  | ok u post =>
    cases u
    refine ⟨[.ours accounts signers data post.cpiCalls], ?_⟩
    have h := TransactionStep.transaction (d := d) (ReachChain.single (Step := EntryStep d)
      (EntryStep.ours (linked := []) (returns := fun _ _ => none) policy signed bounds unlinked_nil run rfl))
    rwa [reapZeroLamportAccounts_commitIx_eq_commitTx c accounts signers post live] at h

/-- An older external step that is one instruction of another program under the runtime rules. It may move
    the clock, so it is a transaction followed by time passing. -/
theorem transactions_of_external {c c' : Chain} {p : Pubkey} (notOurs : p ≠ d.progId)
    (rules : AgaveExternalIxStep p d.isOffCurve d.isProgPda d.userSigns c c')
    (live : LiveChain c') : ∃ history, Transactions d c c' history := by
  let mid : Chain := { c with accts := c'.accts, keysConsistent := c'.keysConsistent }
  have midRules : AgaveExternalIxStep p d.isOffCurve d.isProgPda d.userSigns c mid :=
    { slotMono := Nat.le_refl _
      ownerRule := rules.ownerRule
      assignZeroInit := rules.assignZeroInit
      assignSigned := rules.assignSigned
      splTokenRule := rules.splTokenRule }
  have first := TransactionStep.transaction (d := d) (ReachChain.single (Step := EntryStep d)
    (EntryStep.other notOurs midRules rfl))
  have midLive : LiveChain mid := live
  rw [reapZeroLamportAccounts_eq_self_of_live midLive] at first
  exact ⟨_, .cons first (.single (.timePasses rules.slotMono rfl))⟩

/-- An older DSL step that a `Transactions` history includes. A transaction is of possible size. An external
    step is one instruction of another program under the runtime rules, with no 0-lamport account after it. -/
def IncludedDslStep (d : Deployment) (cpi : VerifyCpiHandler) (c : Chain) (event : LivenessEvent) (c' : Chain) : Prop :=
  DslChainStep d.progId d.entrypoint cpi d.isOffCurve d.isProgPda d.userSigns c event c' ∧
    (event = .externalBenign → LiveChain c' ∧
      ∃ p, p ≠ d.progId ∧ AgaveExternalIxStep p d.isOffCurve d.isProgPda d.userSigns c c') ∧
    ∀ accounts signers data, event = .tx accounts signers data → AgaveTxBounds c accounts signers data

/-- Every older DSL history of such steps is a `Transactions` history. -/
theorem transactions_of_dslChainReach {cpi : VerifyCpiHandler} (policy : CpiPolicyNested d.progId cpi)
    {c c' : Chain} {events : List LivenessEvent}
    (run : ReachChain (IncludedDslStep d cpi) c c' events) (live : LiveChain c) :
    ∃ history, Transactions d c c' history := by
  induction run with
  | nil => exact ⟨[], .nil _⟩
  | @cons s0 s1 s2 ev rest step _ ih =>
    obtain ⟨step, external, sized⟩ := step
    have first : ∃ history, Transactions d s0 s1 history := by
      cases step with
      | dslTx accounts signers data post signs ok =>
        have h := transactionStep_of_executeChainTxnWithCpi (d := d) live accounts signers data policy
          (fun k hk => Or.inl (signs k hk)) (sized _ _ _ rfl)
        have same : executeChainTxnWithCpi s0 d.progId d.entrypoint accounts signers data cpi =
            commitTx s0 accounts signers post := by
          unfold executeChainTxnWithCpi
          dsimp only
          have stack : { serializeTxWithCpi s0 accounts signers data d.progId cpi with stackSp := STACK_MEM_HI } =
              serializeTxWithCpi s0 accounts signers data d.progId cpi := rfl
          rw [← stack, ok]
        rw [same] at h
        obtain ⟨entries, h⟩ := h
        exact ⟨[entries], .single h⟩
      | slotAdvance newSlot later => exact ⟨[[]], .single (.timePasses later rfl)⟩
      | externalBenign =>
        obtain ⟨s1Live, p, notOurs, rules⟩ := external rfl
        exact transactions_of_external notOurs rules s1Live
    obtain ⟨history, first⟩ := first
    obtain ⟨rest, later⟩ := ih (Transactions.live first live)
    exact ⟨history ++ rest, ReachChain.trans first later⟩

private theorem entries_of_execCompiledIxs {cpi : VerifyCpiHandler}
    {extExec : Pubkey → Chain → List TxAccMeta → List Pubkey → ByteArray → Option Chain}
    {msg : SolanaMessage} (policy : CpiPolicyNested d.progId cpi)
    (signed : ExtendedSignerOk d.isOffCurve d.userSigns d.pdaSigns (msgSigners msg))
    (extSound : ∀ p c1 accounts data c2, p ≠ d.progId →
      extExec p c1 accounts (msgSigners msg) data = some c2 →
      AgaveExternalIxStep p d.isOffCurve d.isProgPda d.userSigns c1 c2 ∧
        c2 = { c1 with accts := c2.accts, keysConsistent := c2.keysConsistent })
    (sized : ∀ c1, ∀ ix ∈ msg.instructions, ∀ c2,
      execCompiledIx d.progId d.entrypoint cpi extExec msg c1 ix = some c2 →
      AgaveTxBounds c1 (toTxAccMetas msg ix) (msgSigners msg) ix.data) :
    ∀ (ixs : List CompiledIx), (∀ ix ∈ ixs, ix ∈ msg.instructions) → ∀ (c cFinal : Chain),
      execCompiledIxs d.progId d.entrypoint cpi extExec msg c ixs = some cFinal →
      ∃ entries, ReachChain (EntryStep d) c cFinal entries := by
  intro ixs
  induction ixs with
  | nil =>
    intro _ c cFinal h
    cases h
    exact ⟨[], .nil _⟩
  | cons ix rest ih =>
    intro sub c cFinal h
    unfold execCompiledIxs at h
    cases one : execCompiledIx d.progId d.entrypoint cpi extExec msg c ix with
    | none => simp [one] at h
    | some c1 =>
      rw [one] at h
      obtain ⟨entries, later⟩ := ih (fun x hx => sub x (List.mem_cons_of_mem _ hx)) c1 cFinal h
      have size := sized c ix (sub ix List.mem_cons_self) c1 one
      have first : ∃ entry, EntryStep d c entry c1 := by
        unfold execCompiledIx at one
        dsimp only at one
        by_cases ours : (ixProgramId msg ix == d.progId) = true
        · simp only [ours, ↓reduceIte] at one
          cases run : d.entrypoint ACC_MEM_LO
              (serializeTxWithCpi c (toTxAccMetas msg ix) (msgSigners msg) ix.data d.progId cpi) with
          | err _ _ => simp [run] at one
          | ok u post =>
            cases u
            rw [run] at one
            cases one
            exact ⟨_, .ours (linked := []) (returns := fun _ _ => none) policy signed size unlinked_nil run rfl⟩
        · simp only [ours, Bool.false_eq_true, ↓reduceIte] at one
          have notOurs : ixProgramId msg ix ≠ d.progId := fun eq => ours (beq_iff_eq.mpr eq)
          have sound := extSound _ _ _ _ _ notOurs one
          exact ⟨_, .other notOurs sound.1 sound.2⟩
      obtain ⟨entry, first⟩ := first
      exact ⟨entry :: entries, .cons first later⟩

/-- The message layer's transaction is one `TransactionStep`, or changes nothing (it failed). -/
theorem transactionStep_of_execMultiIxTx {cpi : VerifyCpiHandler}
    {extExec : Pubkey → Chain → List TxAccMeta → List Pubkey → ByteArray → Option Chain}
    (c : Chain) (msg : SolanaMessage) (policy : CpiPolicyNested d.progId cpi)
    (signed : ExtendedSignerOk d.isOffCurve d.userSigns d.pdaSigns (msgSigners msg))
    (extSound : ∀ p c1 accounts data c2, p ≠ d.progId →
      extExec p c1 accounts (msgSigners msg) data = some c2 →
      AgaveExternalIxStep p d.isOffCurve d.isProgPda d.userSigns c1 c2 ∧
        c2 = { c1 with accts := c2.accts, keysConsistent := c2.keysConsistent })
    (sized : ∀ c1, ∀ ix ∈ msg.instructions, ∀ c2,
      execCompiledIx d.progId d.entrypoint cpi extExec msg c1 ix = some c2 →
      AgaveTxBounds c1 (toTxAccMetas msg ix) (msgSigners msg) ix.data) :
    execMultiIxTx d.progId d.entrypoint cpi extExec msg c = c ∨
      ∃ entries, TransactionStep d c entries (execMultiIxTx d.progId d.entrypoint cpi extExec msg c) := by
  unfold execMultiIxTx
  cases run : execCompiledIxs d.progId d.entrypoint cpi extExec msg c msg.instructions with
  | none => exact Or.inl rfl
  | some cFinal =>
    obtain ⟨entries, reach⟩ := entries_of_execCompiledIxs policy signed extSound sized _ (fun _ h => h) _ _ run
    exact Or.inr ⟨entries, .transaction reach⟩

end LeanSVM.Verify
