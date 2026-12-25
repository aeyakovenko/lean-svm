import LeanSVM.Verify.ExactAccounts
import LeanSVM.Verify.PromiseWords
import LeanSVM.Verify.TokenWords
import LeanSVM.Verify.TransactionHandler

/-!
# Proving the sentences of `PromiseWords` (`lean-svm#192`)

A proof about an `Attempt` goes in three steps. The theorems about handlers speak of `d.committed`; for what a record
says, the last step goes from it to `d.after`.

1. `d.ran h` turns `h : d.ok` into `RanCalling`. With a dispatch table, `d.row` gives the row that ran, and
   `RanCalling.exactly` takes off `CheckedDispatch.exactly`.
2. The theorem of the handler's kind (`Handler.ran_quiet`, `ran_call`, `ran_transfer`, `ran_burn_signed`) says what it
   read and that it wrote `WroteBut`. `d.key i = x.key i` by `d.key_eq`.
3. `d.onlyChanges`, `d.onlyData` and `d.newData` turn `WroteBut` into the sentences.

`Attempt.ofStep` says that no successful instruction of a history is missed. `EntryStep.row` gives the row that ran, and
`Attempt.ofStepAt` the attempt with the opcode and number of accounts of that row.

For the sentences about the number of accounts use `Handler.atLeast` or `Attempt.exactlyOf`.
-/

set_option autoImplicit false

namespace LeanSVM.Verify
open LeanSVM LeanSVM.Verify ConstructiveChainAuto HandlerContract
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.CheckedDispatch

/-- An instruction that passed `exactly n` had `n` accounts, and the entry inside ran. -/
theorem RanCalling.exactly {entry : Ptr → SolanaM Unit} {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {calls : List CpiCall} {n : Nat} {tooMany : UInt64}
    (bounds : AgaveTxBounds c ms sg ix)
    (ran : RanCalling (CheckedDispatch.exactly n entry tooMany) c ms sg ix pid c' calls)
    (fits : n < 2 ^ 64 := by decide) : ms.length = n ∧ RanCalling entry c ms sg ix pid c' calls := by
  obtain ⟨st, post, same, stack, now, time, none, caller, privileges, lens, rent, policy, unlinked, ok, after,
    recorded⟩ := ran
  obtain ⟨count, done⟩ := exactly_ok bounds same ok fits
  exact ⟨count, st, post, same, stack, now, time, none, caller, privileges, lens, rent, policy, unlinked, done, after,
    recorded⟩

/-- An instruction that passed `upTo n more` had from `n` to `n + more` accounts, and the entry inside ran. -/
theorem RanCalling.upTo {entry : Ptr → SolanaM Unit} {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {calls : List CpiCall} {n more : Nat} {tooMany : UInt64}
    (bounds : AgaveTxBounds c ms sg ix)
    (ran : RanCalling (CheckedDispatch.upTo n more entry tooMany) c ms sg ix pid c' calls)
    (fits : n + more < 2 ^ 64 := by decide) :
    (n ≤ ms.length ∧ ms.length ≤ n + more) ∧ RanCalling entry c ms sg ix pid c' calls := by
  obtain ⟨st, post, same, stack, now, time, none, caller, privileges, lens, rent, policy, unlinked, ok, after,
    recorded⟩ := ran
  obtain ⟨count, done⟩ := upTo_ok bounds same ok fits
  exact ⟨count, st, post, same, stack, now, time, none, caller, privileges, lens, rent, policy, unlinked, done, after,
    recorded⟩

private theorem oneRow {op : UInt8} {a b : Ptr → SolanaM Unit} : ∀ {rows : OpcodeRows},
    (rows.map Prod.fst).Nodup → (op, a) ∈ rows → (op, b) ∈ rows → a = b
  | [], _, ha, _ => nomatch ha
  | first :: rest, unique, ha, hb => by
    rw [List.map_cons, List.nodup_cons] at unique
    rcases List.mem_cons.mp ha with h1 | h1 <;> rcases List.mem_cons.mp hb with h2 | h2
    · exact (Prod.mk.inj (h1.trans h2.symm)).2
    · exact absurd (List.mem_map.mpr ⟨_, h2, (congrArg Prod.fst h1 : op = first.1)⟩) unique.1
    · exact absurd (List.mem_map.mpr ⟨_, h1, (congrArg Prod.fst h2 : op = first.1)⟩) unique.1
    · exact oneRow unique.2 h1 h2

namespace Attempt
variable {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entry op n)

/-- The address in position `i`. -/
def key (i : Fin n) : Pubkey := (d.metas[i.val]'(Nat.lt_of_lt_of_le i.isLt d.enough)).key

theorem after_eq (h : d.ok) : d.after = removeEmptied d.c d.committed := by
  obtain ⟨post, is⟩ := d.ok_iff_result.mp h
  unfold Attempt.after
  rw [is]

/-- A successful attempt, in the form the theorems about handlers take. -/
theorem ran (h : d.ok) : RanCalling entry d.c d.metas d.sg d.ix d.pid d.committed d.calls := by
  obtain ⟨post, is⟩ := d.ok_iff_result.mp h
  have run := (d.of_result is).1
  have committed : d.committed = commitIx d.c d.metas d.sg post := by
    unfold Attempt.committed
    rw [is]
  have calls : d.calls = post.cpiCalls := by
    unfold Attempt.calls
    rw [is]
  exact ⟨d.start, post, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, d.policy, d.unlinked, run, committed, calls.symm⟩

/-- With a dispatch table, the row of the opcode ran. `table` is usually `rfl`. -/
theorem row {rows : OpcodeRows} {bad : UInt64} {run : Ptr → SolanaM Unit} (table : entry = dispatchRows rows bad)
    (member : (op, run) ∈ rows) (h : d.ok) (unique : (rows.map Prod.fst).Nodup := by decide) :
    RanCalling run d.c d.metas d.sg d.ix d.pid d.committed d.calls := by
  have ran : RanCalling (dispatchRows rows bad) d.c d.metas d.sg d.ix d.pid d.committed d.calls := by
    rw [← table]
    exact d.ran h
  obtain ⟨_, handler, listed, done⟩ := RanCalling.row d.fits ran unique
  rw [d.opcode.2] at listed
  have same : handler = run := oneRow unique listed member
  exact same ▸ done

/-- The address a handler saw in position `i` is the one the attempt names. -/
theorem key_eq {x : Query.Inputs (Fin n)} (saw : Saw x d.c d.metas d.sg d.ix d.pid) (i : Fin n) :
    d.key i = x.key i := by
  have h := congrArg (fun l => l[i.val]?) saw.keys
  simp only [List.getElem?_map, List.getElem?_take, i.isLt, ↓reduceIte, List.getElem?_ofFn, ↓reduceDIte,
    List.getElem?_eq_getElem (Nat.lt_of_lt_of_le i.isLt d.enough), Option.map_some, Fin.eta,
    Option.some.injEq] at h
  exact h

variable {d}
variable {writes : List (Pubkey × Contract.Words)} {passed : List Pubkey}

private theorem removeEmptied_keeps {old new : Chain} {k : Pubkey}
    (stays : (new.acctOrEmpty k).lamports ≠ 0 ∨ new.acctOrEmpty k = old.acctOrEmpty k) :
    (removeEmptied old new).acctOrEmpty k = new.acctOrEmpty k := by
  cases get : new.accts k with
  | none => simp only [Chain.acctOrEmpty, removeEmptied, get]
  | some a =>
    have here : new.acctOrEmpty k = a := by simp only [Chain.acctOrEmpty, get]
    have kept : ¬ (a.lamports = 0 ∧ ¬ SameAcct (new.acctOrEmpty k) (old.acctOrEmpty k)) := by
      rintro ⟨empty, changed⟩
      rcases stays with lamports | same
      · exact lamports (here ▸ empty)
      · exact changed (same ▸ ⟨rfl, rfl, rfl, rfl, rfl⟩)
    have found : (removeEmptied old new).accts k = some a := by
      simp only [removeEmptied, get, kept, ↓reduceIte]
    rw [here]
    simp only [Chain.acctOrEmpty, found]

/-- `after` agrees with `committed` on an account that has lamports, and on one that the call did not change. -/
theorem after_acct (h : d.ok) {k : Pubkey}
    (stays : (d.committed.acctOrEmpty k).lamports ≠ 0 ∨ d.committed.acctOrEmpty k = d.c.acctOrEmpty k) :
    d.after.acctOrEmpty k = d.committed.acctOrEmpty k := by
  rw [d.after_eq h]
  exact removeEmptied_keeps stays

/-- An account that survives holds in `after` what it holds in `committed`. -/
theorem after_survivor (h : d.ok) {k : Pubkey} (survives : (d.after.acctOrEmpty k).lamports ≠ 0) :
    d.after.acctOrEmpty k = d.committed.acctOrEmpty k := by
  refine d.after_acct h (.inl fun empty => survives ?_)
  rw [d.after_eq h]
  cases get : d.committed.accts k with
  | none => simp only [Chain.acctOrEmpty, removeEmptied, get]
  | some a =>
    have zero : a.lamports = 0 := by simpa only [Chain.acctOrEmpty, get] using empty
    have either : (removeEmptied d.c d.committed).accts k = none ∨
        (removeEmptied d.c d.committed).accts k = some a := by
      simp only [removeEmptied, get]
      split
      · exact .inl rfl
      · exact .inr rfl
    rcases either with gone | kept
    · simp only [Chain.acctOrEmpty, gone]
    · simp only [Chain.acctOrEmpty, kept, zero]

/-- A transfer that `committed` shows is shown by `after`, if both token accounts survive. -/
theorem transferred (h : d.ok) {mint src dst auth : Pubkey} {amount : UInt64}
    (moved : Transferred d.c d.committed mint src dst auth amount)
    (source : (d.after.acctOrEmpty src).lamports ≠ 0) (destination : (d.after.acctOrEmpty dst).lamports ≠ 0) :
    Transferred d.c d.after mint src dst auth amount := by
  have s := d.after_survivor h source
  have t := d.after_survivor h destination
  exact ⟨moved.source, moved.destination, moved.allowed, s ▸ moved.left, t ▸ moved.arrived, s ▸ moved.sourceBytes,
    s ▸ moved.sourceByOwner, t ▸ moved.destinationBytes, s ▸ t ▸ moved.wrapped, t ▸ moved.unwrapped⟩

/-- A transfer that `committed` shows is shown by `after`, if the token accounts were funded before the call. -/
theorem transferredFunded (h : d.ok) {mint src dst auth : Pubkey} {amount : UInt64}
    (moved : Transferred d.c d.committed mint src dst auth amount)
    (funded : FundedTransfer (d.c.acctOrEmpty src) (d.c.acctOrEmpty dst) amount) :
    Transferred d.c d.after mint src dst auth amount := by
  obtain ⟨sourceHas, destinationHas, enough⟩ := funded
  have source : (d.committed.acctOrEmpty src).lamports ≠ 0 := by
    by_cases native : (d.c.acctOrEmpty src).splIsNative = 0
    · rw [moved.sourceBytes.2.2.1 native]
      exact sourceHas
    · intro empty
      have left := (moved.wrapped native).1
      rw [empty] at left
      have less := enough native
      simp only [UInt64.toNat_zero, Nat.zero_add] at left
      omega
  have destination : (d.committed.acctOrEmpty dst).lamports ≠ 0 := by
    by_cases native : (d.c.acctOrEmpty src).splIsNative = 0
    · rw [moved.unwrapped native]
      exact destinationHas
    · intro empty
      have arrived := (moved.wrapped native).2
      rw [empty] at arrived
      simp only [UInt64.toNat_zero] at arrived
      exact destinationHas (UInt64.toNat_inj.mp (by rw [UInt64.toNat_zero]; omega))
  refine d.transferred h moved ?_ ?_
  · rw [d.after_acct h (.inl source)]
    exact source
  · rw [d.after_acct h (.inl destination)]
    exact destination

/-- Every successful instruction of a history whose first data byte is `op` is an `Attempt` that is `ok`, with the
same chain and calls. So a sentence about all attempts speaks of all of them. -/
theorem ofStep {deployment : Deployment} {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {calls : List CpiCall} (step : EntryStep deployment c (.ours ms sg ix calls) c') (data : 0 < ix.size) :
    ∃ a : Attempt deployment.entrypoint (byteArrayRead ix 0) 0, a.c = c ∧ a.pid = deployment.progId ∧ a.sg = sg ∧
      a.ix = ix ∧ a.metas = ms ∧ a.ok ∧ a.committed = c' ∧ a.calls = calls := by
  cases step with
  | @ours _ _ _ _ cpi linked returns post policy _ bounds unlinked run recorded accepted =>
    let a : Attempt deployment.entrypoint (byteArrayRead ix 0) 0 :=
      { c, pid := deployment.progId, sg, ix, metas := ms, cpi, linked, returns, enough := Nat.zero_le _,
        fits := bounds, opcode := ⟨data, rfl⟩, policy, unlinked }
    have ran : deployment.entrypoint ACC_MEM_LO a.start = .ok () post := run
    have is : a.result = some post := a.result_of_run ran accepted
    refine ⟨a, rfl, rfl, rfl, rfl, rfl, ⟨post, ran, accepted⟩, ?_, ?_⟩
    · unfold Attempt.committed
      rw [is]
    · unfold Attempt.calls
      rw [is]
      exact recorded

/-- A successful instruction of a program with a dispatch table: the row of its first data byte ran. -/
theorem _root_.LeanSVM.Verify.EntryStep.row {dep : Deployment} {c c' : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {calls : List CpiCall} {rows : OpcodeRows} {bad : UInt64} (step : EntryStep dep c (.ours ms sg ix calls) c')
    (table : dep.entrypoint = dispatchRows rows bad) (unique : (rows.map Prod.fst).Nodup := by decide) :
    AgaveTxBounds c ms sg ix ∧ 0 < ix.size ∧
      ∃ run, (byteArrayRead ix 0, run) ∈ rows ∧ RanCalling run c ms sg ix dep.progId c' calls := by
  obtain ⟨bounds, ran⟩ := step.ranCalling
  rw [table] at ran
  exact ⟨bounds, RanCalling.row bounds ran unique⟩

/-- `Attempt.ofStep` with the opcode and the number of accounts of the row. -/
theorem ofStepAt {dep : Deployment} {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {calls : List CpiCall} {op : UInt8} {n : Nat} (step : EntryStep dep c (.ours ms sg ix calls) c')
    (opcode : 0 < ix.size ∧ byteArrayRead ix 0 = op) (enough : n ≤ ms.length) :
    ∃ a : Attempt dep.entrypoint op n, a.c = c ∧ a.pid = dep.progId ∧ a.sg = sg ∧
      a.ix = ix ∧ a.metas = ms ∧ a.ok ∧ a.committed = c' ∧ a.calls = calls := by
  obtain ⟨data, rfl⟩ := opcode
  obtain ⟨a, chain, pid, signers, bytes, metas, ok, after, made⟩ := ofStep step data
  exact ⟨{ a with enough := metas ▸ enough }, chain, pid, signers, bytes, metas, ok, after, made⟩

/-- Only the accounts written, and those passed writable to a call, can change. -/
theorem onlyChanges (wrote : WroteBut d.c d.committed d.pid writes passed) {keys : List Pubkey}
    (written : ∀ p ∈ writes, p.1 ∈ keys) (called : ∀ k ∈ passed, k ∈ keys) : d.OnlyChanges keys := by
  intro k out
  refine wrote.others k (fun member => ?_) (fun member => out (called k member))
  obtain ⟨p, listed, eq⟩ := List.mem_map.mp member
  exact out (eq ▸ written p listed)

/-- What `OnlyChanges` says of `committed` holds of `after` too. -/
theorem after_of_onlyChanges (h : d.ok) {keys : List Pubkey} (only : d.OnlyChanges keys) {k : Pubkey}
    (out : k ∉ keys) : d.after.acctOrEmpty k = d.c.acctOrEmpty k :=
  (d.after_acct h (.inr (only k out))).trans (only k out)

/-- What a written account holds afterwards, if it had lamports and no call was passed it writable. -/
theorem newData (h : d.ok) (wrote : WroteBut d.c d.committed d.pid writes passed) {i : Fin n}
    {words : Contract.Words} (listed : (d.key i, words) ∈ writes) (free : d.key i ∉ passed)
    (there : (d.c.acctOrEmpty (d.key i)).lamports ≠ 0) {R : Type} (read : ByteArray → R) :
    (d.account i read).new = { (d.account i read).old with data := afterWrites (d.account i read).old words } := by
  change d.after.acctOrEmpty (d.key i) =
    { d.c.acctOrEmpty (d.key i) with data := afterWrites (d.c.acctOrEmpty (d.key i)) words }
  have now : d.committed.acctOrEmpty (d.key i) =
      { d.c.acctOrEmpty (d.key i) with data := afterWrites (d.c.acctOrEmpty (d.key i)) words } := by
    cases get : d.c.accts (d.key i) with
    | none => exact absurd (by simp [Chain.acctOrEmpty, get]) there
    | some a =>
      have written := wrote.written _ listed free a get
      simp only [Chain.acctOrEmpty, get, written]
  have lamports : (d.committed.acctOrEmpty (d.key i)).lamports ≠ 0 := by
    rw [now]
    exact there
  exact (d.after_acct h (.inl lamports)).trans now

/-- A written account that no call was passed writable keeps everything but its data. -/
theorem onlyData (h : d.ok) (wrote : WroteBut d.c d.committed d.pid writes passed) {i : Fin n}
    {words : Contract.Words} (listed : (d.key i, words) ∈ writes) (free : d.key i ∉ passed)
    (there : (d.c.acctOrEmpty (d.key i)).lamports ≠ 0) {R : Type} (read : ByteArray → R) :
    (d.account i read).OnlyDataChanges := by
  have new := d.newData h wrote listed free there read
  refine ⟨there, ?_, ?_⟩
  · rw [new]
  · rw [new]
    exact (Contract.metadata _ (fun _ => (d.account i read).old) Pubkey.zero).2.2.2

/-- Coverage from `exactly`: each call of this opcode goes to an entry wrapped in `exactly n`. -/
theorem exactlyOf {inner : Ptr → SolanaM Unit} {tooMany : UInt64}
    (route : ∀ d : Attempt entry op 0, d.ok →
      RanCalling (CheckedDispatch.exactly n inner tooMany) d.c d.metas d.sg d.ix d.pid d.committed d.calls)
    (fits : n < 2 ^ 64 := by decide) : Exactly entry op n :=
  fun d h => (RanCalling.exactly d.fits (route d h) fits).1

end Attempt

namespace Handler

variable {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-- A handler whose `after` does nothing: no call, and only its writes. -/
theorem ran_quiet {k n : Nat} {len : UInt64} {α β : Type} (h : UInt64 → Handler k (Fin n) len α β)
    (safe : (h c.slot).toUpdateN.Safe) (bound : (h c.slot).toUpdateN.Bounded)
    (quiet : ∀ a slot new p, (h c.slot).after a slot new p = Pure.pure ())
    {dupErr : UInt64} {calls : List CpiCall} (bounds : AgaveTxBounds c ms sg ix)
    (success : RanCalling (entry h getClockSlot dupErr) c ms sg ix pid c' calls) (fits : n < 2 ^ 64 := by decide) :
    ∃ count : n ≤ ms.length,
      let x := trailingInputs c ms sg ix pid (prefixIndex n count) n
      ∃ (v : α) (new : β), Saw x c ms sg ix pid ∧ (∀ p ∈ (h c.slot).specs, p.2.Sat x p.1) ∧
        (h c.slot).read.eval x = .ok v ∧ ((h c.slot).compute v c.slot).eval = .ok new ∧
        (∀ i j, i ≠ j → x.key ((h c.slot).targets i) ≠ x.key ((h c.slot).targets j)) ∧ calls = [] ∧
        WroteBut c c' pid
          (List.ofFn fun i => (x.key ((h c.slot).targets i), ((h c.slot).fields i v c.slot new).words)) [] := by
  obtain ⟨count, v, new, _, before, done, saw, sat, read, computed, apart, _, _, _, _, silent, _, _, _, _, _, wrote,
    stepped, agree, slotKept, made⟩ := Handler.ran h safe bound bounds success fits
  rw [quiet] at stepped
  cases stepped
  exact ⟨count, v, new, saw, sat, read, computed, apart, by rw [made, silent],
    WroteBut.of_agree wrote (fun q _ => agree q) slotKept⟩

/-- Coverage: if each call of this opcode goes to the handler, a successful one has all the declared accounts. -/
theorem atLeast {entry' : Ptr → SolanaM Unit} {op : UInt8} {k n : Nat} {len : UInt64} {α β : Type}
    (h : UInt64 → Handler k (Fin n) len α β) (safe : ∀ slot, (h slot).toUpdateN.Safe)
    (bound : ∀ slot, (h slot).toUpdateN.Bounded) {dupErr : UInt64}
    (route : ∀ d : Attempt entry' op 0, d.ok →
      RanCalling (entry h getClockSlot dupErr) d.c d.metas d.sg d.ix d.pid d.committed d.calls)
    (fits : n < 2 ^ 64 := by decide) : Attempt.AtLeast entry' op n :=
  fun d ok => (Handler.ran h (safe _) (bound _) d.fits (route d ok) fits).1

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.Attempt."
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.Handler."

end Handler
end LeanSVM.Verify
