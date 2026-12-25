import LeanSVM.Verify.TransactionKeeping

/-!
# What a successful instruction says about its accounts (`lean-svm#196`)

In chain words, for a DSL handler without calls: what the handler saw (`Saw`), what its accounts met (the specs),
what it read and computed, and what the chain holds afterwards (`Wrote`).

From `EntryStep`: `EntryStep.ran`, then `Ran.row` for an entry point with a dispatch table, then the handler's
`did`.
-/
set_option autoImplicit false

namespace LeanSVM.Verify
open LeanSVM LeanSVM.Verify ConstructiveChainAuto HandlerContract
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler

variable {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  {ι α β : Type} {len : UInt64}

/-- `entry` succeeded on this instruction on `c` and left `c'`. Accounts with 0 lamports are still there. -/
def Ran (entry : Ptr → SolanaM Unit) (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
    (pid : Pubkey) (c' : Chain) : Prop :=
  ∃ st post : SvmState, st.mem = (serializeTx c ms sg ix pid).mem ∧ st.stackSp = STACK_MEM_HI ∧ st.slot = c.slot ∧
    entry ACC_MEM_LO st = .ok () post ∧ c' = commitIx c ms sg post

theorem EntryStep.ran {d : Deployment} {calls : List CpiCall}
    (step : EntryStep d c (.ours ms sg ix calls) c') :
    AgaveTxBounds c ms sg ix ∧ Ran d.entrypoint c ms sg ix d.progId c' := by
  cases step with
  | ours _ _ bounds _ ok _ _ => exact ⟨bounds, _, _, by exact rfl, by exact rfl, by exact rfl, ok, rfl⟩

/-- The row of the dispatch table whose tag is the first data byte is what ran. -/
theorem Ran.row {rows : CheckedDispatch.OpcodeRows} {bad : UInt64} (bounds : AgaveTxBounds c ms sg ix)
    (ran : Ran (CheckedDispatch.dispatchRows rows bad) c ms sg ix pid c')
    (unique : (rows.map Prod.fst).Nodup := by decide) :
    0 < ix.size ∧ ∃ handler, (byteArrayRead ix 0, handler) ∈ rows ∧ Ran handler c ms sg ix pid c' := by
  obtain ⟨st, post, same, stack, now, ok, after⟩ := ran
  obtain ⟨long, handler, member, done⟩ := dispatchRows_row bounds same ok unique
  exact ⟨long, handler, member, st, post, same, stack, now, done, after⟩

/-! ### What the handler saw -/

/-- What a handler with `n` accounts saw: the first `n` accounts of the instruction, as `c` holds them. -/
structure Saw {n : Nat} (x : Query.Inputs (Fin n)) (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (pid : Pubkey) : Prop where
  keys : (ms.take n).map TxAccMeta.key = List.ofFn x.key
  acct : ∀ i, x.acct i = c.acctOrEmpty (x.key i)
  writable : ∀ i, x.writable i = metaIsWritable ms (x.key i)
  signer : ∀ i, x.signer i = decide (x.key i ∈ sg)
  data : x.ix = ix
  program : x.pid = pid

theorem Saw.of_inputs {n : Nat} (count : n ≤ ms.length) :
    Saw (Query.inputs c ms sg ix pid (prefixIndex n count)) c ms sg ix pid := by
  refine ⟨?_, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, rfl⟩
  refine List.ext_getElem (by simp [Nat.min_eq_left count]) fun i _ _ => ?_
  simp only [List.getElem_map, List.getElem_take, List.getElem_ofFn]
  rfl

/-- A declared account that must be owned by the program existed, with lamports, and met its spec. -/
theorem Saw.account {n : Nat} {x : Query.Inputs (Fin n)} (saw : Saw x c ms sg ix pid) {spec : AccountSpec (Fin n)}
    {i : Fin n} (sat : spec.Sat x i) (program : spec.owner = .program) :
    ∃ a, c.accts (x.key i) = some a ∧ x.acct i = a ∧ a.owner = pid ∧ a.lamports ≠ 0 := by
  have lam : (x.acct i).lamports ≠ 0 := sat.lamports (by
    rw [program]
    rfl)
  have owner : (x.acct i).owner = pid := by
    have own : (x.acct i).owner = x.pid := by simpa [program] using sat.owner
    exact own.trans saw.program
  have here := saw.acct i
  unfold Chain.acctOrEmpty at here
  split at here
  · next a found => exact ⟨a, found, here, here ▸ owner, here ▸ lam⟩
  · exact absurd (here ▸ rfl : (x.acct i).lamports = 0) lam

/-- A declared signer signed. -/
theorem Saw.signed {n : Nat} {x : Query.Inputs (Fin n)} (saw : Saw x c ms sg ix pid) {spec : AccountSpec (Fin n)}
    {i : Fin n} (sat : spec.Sat x i) (signer : spec.signer = true) : x.key i ∈ sg := by
  have h := sat.signer signer
  rw [saw.signer] at h
  exact of_decide_eq_true h

/-- A declared writable account was passed writable. -/
theorem Saw.passedWritable {n : Nat} {x : Query.Inputs (Fin n)} (saw : Saw x c ms sg ix pid)
    {spec : AccountSpec (Fin n)} {i : Fin n} (sat : spec.Sat x i) (writable : spec.writable = true) :
    metaIsWritable ms (x.key i) = true :=
  saw.writable i ▸ sat.writable writable

/-- What any spec says about the data `c` holds there, also with `owner := .any`: the least size and the two tags.
    With `.any` nothing is known about the owner, nor that the account exists. -/
theorem Saw.held {n : Nat} {x : Query.Inputs (Fin n)} (saw : Saw x c ms sg ix pid) {spec : AccountSpec (Fin n)}
    {i : Fin n} (sat : spec.Sat x i) :
    spec.minSize.toNat ≤ (c.acctOrEmpty (x.key i)).data.size ∧
      (∀ off w, spec.magic = some (off, w) → byteArrayReadU64 (c.acctOrEmpty (x.key i)).data off.toNat = w) ∧
      (∀ off w, spec.tag = some (off, w) → byteArrayReadU32 (c.acctOrEmpty (x.key i)).data off.toNat = w) :=
  saw.acct i ▸ ⟨sat.minSize_le, sat.magic, sat.tag⟩

/-! ### What the chain holds afterwards -/

/-- The instruction wrote the words of `writes`, account by account, and nothing else. -/
structure Wrote (c c' : Chain) (pid : Pubkey) (writes : List (Pubkey × Contract.Words)) : Prop where
  owned : ∀ p ∈ writes, (c.acctOrEmpty p.1).owner = pid
  written : ∀ p ∈ writes, ∀ a, c.accts p.1 = some a → c'.accts p.1 = some { a with data := afterWrites a p.2 }
  kept : ∀ k a, c.accts k = some a → k ∉ writes.map Prod.fst → c'.accts k = some a
  others : ∀ k, k ∉ writes.map Prod.fst → c'.acctOrEmpty k = c.acctOrEmpty k
  slot : c'.slot = c.slot
  sysvars : c'.sysvars = c.sysvars

/-- An account of another program is as before. -/
theorem Wrote.foreign {writes : List (Pubkey × Contract.Words)} (wrote : Wrote c c' pid writes) {k : Pubkey}
    {a : ChainAcct} (get : c.accts k = some a) (other : a.owner ≠ pid) : c'.accts k = some a := by
  refine wrote.kept k a get fun member => ?_
  obtain ⟨p, listed, same⟩ := List.mem_map.mp member
  have own := wrote.owned p listed
  rw [same, show c.acctOrEmpty k = a by simp [Chain.acctOrEmpty, get]] at own
  exact other own

/-- The accounts after a handler, from the model of its writes. -/
private theorem of_accts {writes : List (Pubkey × Contract.Words)} {contract : Contract}
    (writable : ∀ p ∈ writes, metaIsWritable ms p.1 = true) (owned : ∀ p ∈ writes, (c.acctOrEmpty p.1).owner = pid)
    (shape : ∀ k, k ∉ writes.map Prod.fst → contract.apply c.acctOrEmpty k = c.acctOrEmpty k)
    (at_ : ∀ p ∈ writes, contract.apply c.acctOrEmpty p.1 =
      { c.acctOrEmpty p.1 with data := afterWrites (c.acctOrEmpty p.1) p.2 })
    (accts : ∀ k, c'.accts k = if metaIsWritable ms k then some (contract.apply c.acctOrEmpty k) else c.accts k)
    (slot : c'.slot = c.slot) (sys : c'.sysvars = c.sysvars) : Wrote c c' pid writes := by
  have old : ∀ k a, c.accts k = some a → c.acctOrEmpty k = a := fun k a get => by simp [Chain.acctOrEmpty, get]
  have kept : ∀ k a, c.accts k = some a → k ∉ writes.map Prod.fst → c'.accts k = some a := by
    intro k a get out
    rw [accts, shape k out, old k a get]
    split
    · rfl
    · exact get
  refine ⟨owned, fun p listed a get => ?_, kept, fun k out => ?_, slot, sys⟩
  · rw [accts, writable p listed, at_ p listed, old _ a get]
    rfl
  · have new : c'.accts k = if metaIsWritable ms k then some (c.acctOrEmpty k) else c.accts k := by
      rw [accts, shape k out]
    cases writable : metaIsWritable ms k
    · rw [writable] at new
      simp only [Chain.acctOrEmpty, show c'.accts k = c.accts k from new]
    · rw [writable] at new
      unfold Chain.acctOrEmpty
      rw [show c'.accts k = some (c.acctOrEmpty k) from new]
      rfl

/-- The accounts after `k` writes, before any removal. -/
theorem Wrote.of_many {k : Nat} {ks : Fin k → Pubkey} {fs : Fin k → Contract.Words}
    (distinct : ∀ i j : Fin k, i ≠ j → ks i ≠ ks j) (writable : ∀ i, metaIsWritable ms (ks i) = true)
    (owned : ∀ i, (c.acctOrEmpty (ks i)).owner = pid)
    (accts : ∀ x, c'.accts x = if metaIsWritable ms x then
      some ((DslMultiWrite.contractN k ks fs).apply c.acctOrEmpty x) else c.accts x)
    (slot : c'.slot = c.slot) (sys : c'.sysvars = c.sysvars) : Wrote c c' pid (List.ofFn fun i => (ks i, fs i)) := by
  have listed : ∀ p ∈ List.ofFn (fun i => (ks i, fs i)), ∃ i, p = (ks i, fs i) := fun p member => by
    obtain ⟨i, same⟩ := List.mem_ofFn.mp member
    exact ⟨i, same.symm⟩
  refine of_accts (contract := DslMultiWrite.contractN k ks fs) (fun p member => ?_) (fun p member => ?_)
    (fun x out => ?_) (fun p member => ?_) accts slot sys
  · obtain ⟨i, rfl⟩ := listed p member
    exact writable i
  · obtain ⟨i, rfl⟩ := listed p member
    exact owned i
  · refine DslMultiWrite.contractN_other fun i same => out ?_
    exact List.mem_map.mpr ⟨(ks i, fs i), List.mem_ofFn.mpr ⟨i, rfl⟩, same.symm⟩
  · obtain ⟨i, rfl⟩ := listed p member
    have data : ((DslMultiWrite.contractN k ks fs).apply c.acctOrEmpty (ks i)).data =
        afterWrites (c.acctOrEmpty (ks i)) (fs i) := contractNGo_data k ks fs _ c.acctOrEmpty distinct i
    have lam : ((DslMultiWrite.contractN k ks fs).apply c.acctOrEmpty (ks i)).lamports =
        (c.acctOrEmpty (ks i)).lamports := contractNGo_lamports _ k ks fs _ c.acctOrEmpty
    have meta_ := (DslMultiWrite.contractN k ks fs).metadata c.acctOrEmpty (ks i)
    change _ = { c.acctOrEmpty (ks i) with data := afterWrites (c.acctOrEmpty (ks i)) (fs i) }
    rw [← data]
    generalize (DslMultiWrite.contractN k ks fs).apply c.acctOrEmpty (ks i) = new at meta_ lam ⊢
    obtain ⟨key, owner, executable, _⟩ := meta_
    cases new
    cases old : c.acctOrEmpty (ks i)
    rw [old] at key owner executable lam
    simp only at key owner executable lam
    subst key owner executable lam
    rfl

end LeanSVM.Verify
