import LeanSVM.Verify.ExactAccounts
import LeanSVM.Verify.PromiseWords
import LeanSVM.Verify.TransactionHandler

/-!
# Proving the sentences of `PromiseWords` (`lean-svm#192`)

A proof about an `Attempt` goes in three steps.

1. `d.ran h` turns `h : d.ok` into `RanCalling`. With a dispatch table, `d.row` gives the row that ran, and
   `RanCalling.exactly` takes off `CheckedDispatch.exactly`.
2. The theorem of the handler's kind (`Handler.ran_quiet`, `ran_call`, `ran_transfer`, `ran_burn_signed`) says what it
   read and that it wrote `WroteBut`. `d.key i = x.key i` by `d.key_eq`.
3. `d.onlyChanges`, `d.onlyData` and `d.newData` turn `WroteBut` into the sentences.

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
  obtain ⟨st, post, same, stack, now, time, none, caller, privileges, policy, unlinked, ok, after, recorded⟩ := ran
  obtain ⟨count, done⟩ := exactly_ok bounds same ok fits
  exact ⟨count, st, post, same, stack, now, time, none, caller, privileges, policy, unlinked, done, after, recorded⟩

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

/-- A successful attempt, in the form the theorems about handlers take. -/
theorem ran (h : d.ok) : RanCalling entry d.c d.metas d.sg d.ix d.pid d.after d.calls := by
  obtain ⟨post, run⟩ := h
  have after : d.after = commitIx d.c d.metas d.sg post := by
    unfold Attempt.after
    rw [run]
  have calls : d.calls = post.cpiCalls := by
    unfold Attempt.calls
    rw [run]
  exact ⟨d.start, post, rfl, rfl, rfl, rfl, rfl, rfl, rfl, d.policy, d.unlinked, run, after, calls.symm⟩

/-- With a dispatch table, the row of the opcode ran. `table` is usually `rfl`. -/
theorem row {rows : OpcodeRows} {bad : UInt64} {run : Ptr → SolanaM Unit} (table : entry = dispatchRows rows bad)
    (member : (op, run) ∈ rows) (h : d.ok) (unique : (rows.map Prod.fst).Nodup := by decide) :
    RanCalling run d.c d.metas d.sg d.ix d.pid d.after d.calls := by
  have ran : RanCalling (dispatchRows rows bad) d.c d.metas d.sg d.ix d.pid d.after d.calls := by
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

/-- Only the accounts written, and those passed writable to a call, can change. -/
theorem onlyChanges (wrote : WroteBut d.c d.after d.pid writes passed) {keys : List Pubkey}
    (written : ∀ p ∈ writes, p.1 ∈ keys) (called : ∀ k ∈ passed, k ∈ keys) : d.OnlyChanges keys := by
  intro k out
  refine wrote.others k (fun member => ?_) (fun member => out (called k member))
  obtain ⟨p, listed, same⟩ := List.mem_map.mp member
  exact out (same ▸ written p listed)

/-- What a written account holds afterwards, if no call was passed it writable. -/
theorem newData (wrote : WroteBut d.c d.after d.pid writes passed) {i : Fin n} {words : Contract.Words}
    (listed : (d.key i, words) ∈ writes) (free : d.key i ∉ passed) (there : (d.c.acctOrEmpty (d.key i)).lamports ≠ 0)
    {R : Type} (read : ByteArray → R) :
    (d.account i read).new = { (d.account i read).old with data := afterWrites (d.account i read).old words } := by
  change d.after.acctOrEmpty (d.key i) =
    { d.c.acctOrEmpty (d.key i) with data := afterWrites (d.c.acctOrEmpty (d.key i)) words }
  cases get : d.c.accts (d.key i) with
  | none => exact absurd (by simp [Chain.acctOrEmpty, get]) there
  | some a =>
    have now := wrote.written _ listed free a get
    simp only [Chain.acctOrEmpty, get, now]

/-- A written account that no call was passed writable keeps everything but its data. -/
theorem onlyData (wrote : WroteBut d.c d.after d.pid writes passed) {i : Fin n} {words : Contract.Words}
    (listed : (d.key i, words) ∈ writes) (free : d.key i ∉ passed) (there : (d.c.acctOrEmpty (d.key i)).lamports ≠ 0)
    {R : Type} (read : ByteArray → R) : (d.account i read).OnlyDataChanges := by
  have new := d.newData wrote listed free there read
  refine ⟨there, ?_, ?_⟩
  · rw [new]
  · rw [new]
    exact (Contract.metadata _ (fun _ => (d.account i read).old) Pubkey.zero).2.2.2

/-- Coverage from `exactly`: each call of this opcode goes to an entry wrapped in `exactly n`. -/
theorem exactlyOf {inner : Ptr → SolanaM Unit} {tooMany : UInt64}
    (route : ∀ d : Attempt entry op 0, d.ok →
      RanCalling (CheckedDispatch.exactly n inner tooMany) d.c d.metas d.sg d.ix d.pid d.after d.calls)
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
      RanCalling (entry h getClockSlot dupErr) d.c d.metas d.sg d.ix d.pid d.after d.calls)
    (fits : n < 2 ^ 64 := by decide) : Attempt.AtLeast entry' op n :=
  fun d ok => (Handler.ran h (safe _) (bound _) d.fits (route d ok) fits).1

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.Attempt."
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.Handler."

end Handler
end LeanSVM.Verify
