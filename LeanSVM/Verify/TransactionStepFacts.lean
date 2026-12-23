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
  | ours _ _ bounds _ ok _ => exact ⟨bounds, _, _, by exact rfl, by exact rfl, by exact rfl, ok, rfl⟩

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

/-- An account of another program is as before. -/
theorem Wrote.foreign {writes : List (Pubkey × Contract.Words)} (wrote : Wrote c c' pid writes) {k : Pubkey}
    {a : ChainAcct} (get : c.accts k = some a) (other : a.owner ≠ pid) : c'.accts k = some a := by
  refine wrote.kept k a get fun member => ?_
  obtain ⟨p, listed, same⟩ := List.mem_map.mp member
  have own := wrote.owned p listed
  rw [same, show c.acctOrEmpty k = a by simp [Chain.acctOrEmpty, get]] at own
  exact other own

/-- The same after the transaction removed accounts without lamports, for an account that was not written. -/
theorem Wrote.reaped {writes : List (Pubkey × Contract.Words)} (wrote : Wrote c c' pid writes) {k : Pubkey}
    (out : k ∉ writes.map Prod.fst) : (reapZeroLamportAccounts c').accts k = c.accts k ∨
      ((reapZeroLamportAccounts c').accts k = none ∧ (c.acctOrEmpty k).lamports = 0) := by
  cases get : c.accts k with
  | some a =>
    have now := wrote.kept k a get out
    by_cases empty : a.lamports = 0
    · exact .inr ⟨reapZeroLamportAccounts_accts_none_of_zero now empty, by simp [Chain.acctOrEmpty, get, empty]⟩
    · exact .inl (reapZeroLamportAccounts_accts_some.mpr ⟨now, empty⟩)
  | none =>
    refine .inl ?_
    have same := wrote.others k out
    cases now : c'.accts k with
    | none =>
      cases after : (reapZeroLamportAccounts c').accts k with
      | none => rfl
      | some b =>
        rw [(reapZeroLamportAccounts_accts_some.mp after).1] at now
        cases now
    | some b =>
      simp only [Chain.acctOrEmpty, now, get] at same
      exact reapZeroLamportAccounts_accts_none_of_zero now (by rw [same])

private theorem words_at (k x : Pubkey) (fields : Contract.Words) (db : AccountDb) :
    (Contract.words k fields).apply db x =
      { db x with data := if x = k then afterWrites (db x) fields else (db x).data } := by
  have meta_ := (Contract.words k fields).metadata db x
  have lam := Contract.words_lamports k fields db x
  have data : ((Contract.words k fields).apply db x).data =
      if x = k then afterWrites (db x) fields else (db x).data := by
    split
    · next same =>
      subst same
      exact congrArg ChainAcct.data (words_apply_at x Pubkey.zero fields db (fun _ => db x) rfl)
    · next different => rw [Query.Update2.words_other _ _ _ _ different]
  rw [← data]
  generalize (Contract.words k fields).apply db x = new at meta_ lam ⊢
  obtain ⟨key, owner, executable, size⟩ := meta_
  cases new
  cases old : db x
  rw [old] at key owner executable lam
  simp only at key owner executable lam
  subst key owner executable lam
  rfl

/-- The accounts after a handler, from the model of its writes. -/
private theorem of_accts {writes : List (Pubkey × Contract.Words)} {contract : Contract}
    (writable : ∀ p ∈ writes, metaIsWritable ms p.1 = true) (owned : ∀ p ∈ writes, (c.acctOrEmpty p.1).owner = pid)
    (shape : ∀ k, k ∉ writes.map Prod.fst → contract.apply c.acctOrEmpty k = c.acctOrEmpty k)
    (at_ : ∀ p ∈ writes, contract.apply c.acctOrEmpty p.1 =
      { c.acctOrEmpty p.1 with data := afterWrites (c.acctOrEmpty p.1) p.2 })
    (accts : ∀ k, c'.accts k = if metaIsWritable ms k then some (contract.apply c.acctOrEmpty k) else c.accts k)
    (slot : c'.slot = c.slot) : Wrote c c' pid writes := by
  have old : ∀ k a, c.accts k = some a → c.acctOrEmpty k = a := fun k a get => by simp [Chain.acctOrEmpty, get]
  have kept : ∀ k a, c.accts k = some a → k ∉ writes.map Prod.fst → c'.accts k = some a := by
    intro k a get out
    rw [accts, shape k out, old k a get]
    split
    · rfl
    · exact get
  refine ⟨owned, fun p listed a get => ?_, kept, fun k out => ?_, slot⟩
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

/-- For a handler that is not run by `h.entry`: the accounts after one write, before any removal. -/
theorem Wrote.of_one {t : Pubkey} {fields : Contract.Words} (writable : metaIsWritable ms t = true)
    (owned : (c.acctOrEmpty t).owner = pid)
    (accts : ∀ k, c'.accts k = if metaIsWritable ms k then
      some ((Contract.words t fields).apply c.acctOrEmpty k) else c.accts k)
    (slot : c'.slot = c.slot) : Wrote c c' pid [(t, fields)] := by
  refine of_accts (by simpa using writable) (by simpa using owned) (fun k out => ?_) (fun p listed => ?_) accts slot
  · exact Query.Update2.words_other _ _ _ _ (by simpa using out)
  · cases List.mem_singleton.mp listed
    rw [words_at]
    simp

theorem Wrote.of_two {t u : Pubkey} {first second : Contract.Words} (distinct : t ≠ u)
    (writable : metaIsWritable ms t = true) (writable' : metaIsWritable ms u = true)
    (owned : (c.acctOrEmpty t).owner = pid) (owned' : (c.acctOrEmpty u).owner = pid)
    (accts : ∀ k, c'.accts k = if metaIsWritable ms k then
      some ((Contract.words u second).apply ((Contract.words t first).apply c.acctOrEmpty) k) else c.accts k)
    (slot : c'.slot = c.slot) : Wrote c c' pid [(t, first), (u, second)] := by
  refine of_accts (contract := .seq (.words t first) (.words u second)) (by simp [writable, writable'])
    (by simp [owned, owned']) (fun k out => ?_) (fun p listed => ?_) accts slot
  · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, not_or] at out
    change (Contract.words u second).apply ((Contract.words t first).apply c.acctOrEmpty) k = _
    rw [Query.Update2.words_other _ _ _ _ out.2, Query.Update2.words_other _ _ _ _ out.1]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    change (Contract.words u second).apply ((Contract.words t first).apply c.acctOrEmpty) p.1 = _
    rcases listed with rfl | rfl
    · rw [Query.Update2.words_other _ _ _ _ distinct, words_at]
      simp
    · have before : (Contract.words t first).apply c.acctOrEmpty u = c.acctOrEmpty u :=
        Query.Update2.words_other _ _ _ _ distinct.symm
      rw [words_at, before]
      simp

/-- The accounts after `k` writes, before any removal. -/
theorem Wrote.of_many {k : Nat} {ks : Fin k → Pubkey} {fs : Fin k → Contract.Words}
    (distinct : ∀ i j : Fin k, i ≠ j → ks i ≠ ks j) (writable : ∀ i, metaIsWritable ms (ks i) = true)
    (owned : ∀ i, (c.acctOrEmpty (ks i)).owner = pid)
    (accts : ∀ x, c'.accts x = if metaIsWritable ms x then
      some ((DslMultiWrite.contractN k ks fs).apply c.acctOrEmpty x) else c.accts x)
    (slot : c'.slot = c.slot) : Wrote c c' pid (List.ofFn fun i => (ks i, fs i)) := by
  have listed : ∀ p ∈ List.ofFn (fun i => (ks i, fs i)), ∃ i, p = (ks i, fs i) := fun p member => by
    obtain ⟨i, same⟩ := List.mem_ofFn.mp member
    exact ⟨i, same.symm⟩
  refine of_accts (contract := DslMultiWrite.contractN k ks fs) (fun p member => ?_) (fun p member => ?_)
    (fun x out => ?_) (fun p member => ?_) accts slot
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

/-! ### The handler kinds -/

/-- One written account. -/
theorem VerifiedHandler.VerifiedHandler.did {n : Nat} (h : VerifiedHandler (Fin n) len α β) (safe : h.toUpdate.Safe)
    (bound : h.toUpdate.Bounded) {dupErr : UInt64} (bounds : AgaveTxBounds c ms sg ix)
    (ran : Ran (h.entry getClockSlot dupErr) c ms sg ix pid c') (fits : n < 2 ^ 64 := by decide) :
    ∃ x v new, Saw x c ms sg ix pid ∧ (∀ p ∈ h.specs, p.2.Sat x p.1) ∧ h.read.eval x = .ok v ∧
      (h.compute v c.slot).eval = .ok new ∧ Wrote c c' pid [(x.key h.target, (h.fields v c.slot new).words)] := by
  obtain ⟨st, post, same, stack, now, run, rfl⟩ := ran
  obtain ⟨count, enabled, accts⟩ := h.holds_of_ok safe bound dupErr bounds same stack now run fits
  have saw := Saw.of_inputs (c := c) (sg := sg) (ix := ix) (pid := pid) count
  generalize Query.inputs c ms sg ix pid (prefixIndex n count) = x at enabled accts saw
  change (Query.Update.contract (x.key h.target) (h.toUpdate.eval x c.slot)).Enabled _ _ _ at enabled
  change ∀ k, (commitIx c ms sg post).accts k = if metaIsWritable ms k then
    some ((Query.Update.contract (x.key h.target) (h.toUpdate.eval x c.slot)).apply c.acctOrEmpty k)
    else c.accts k at accts
  cases eq : h.toUpdate.eval x c.slot with
  | error e =>
    rw [eq] at enabled
    simp [Query.Update.contract, Contract.Enabled] at enabled
  | ok fields =>
    rw [eq] at accts
    obtain ⟨writable, owned, _⟩ := safe x c.slot fields eq
    obtain ⟨_, v, read, new, compute, rfl⟩ := (Query.Update.eval_ok ..).mp eq
    obtain ⟨sat, _, read⟩ := (guardedRead_eval_ok_iff _ _ _ _ x v).mp read
    exact ⟨x, v, new, saw, sat, read, compute, Wrote.of_one (saw.writable _ ▸ writable)
      (saw.acct _ ▸ saw.program ▸ owned) accts rfl⟩

/-- Two written accounts. -/
theorem VerifiedHandler.VerifiedHandler2.did {n : Nat} (h : VerifiedHandler2 (Fin n) len α β)
    (safe : h.toUpdate2.Safe) (bound : h.toUpdate2.Bounded) {dupErr : UInt64} (bounds : AgaveTxBounds c ms sg ix)
    (ran : Ran (h.entry getClockSlot dupErr) c ms sg ix pid c') (fits : n < 2 ^ 64 := by decide) :
    ∃ x v new, Saw x c ms sg ix pid ∧ (∀ p ∈ h.specs, p.2.Sat x p.1) ∧ h.read.eval x = .ok v ∧
      (h.compute v c.slot).eval = .ok new ∧ x.key h.first ≠ x.key h.second ∧
      Wrote c c' pid [(x.key h.first, (h.fields₁ v c.slot new).words),
        (x.key h.second, (h.fields₂ v c.slot new).words)] := by
  obtain ⟨st, post, same, stack, now, run, rfl⟩ := ran
  obtain ⟨count, enabled, accts⟩ := h.holds_of_ok safe bound dupErr bounds same stack now run fits
  have saw := Saw.of_inputs (c := c) (sg := sg) (ix := ix) (pid := pid) count
  generalize Query.inputs c ms sg ix pid (prefixIndex n count) = x at enabled accts saw
  change (Query.Update2.contract (x.key h.first) (x.key h.second) (h.toUpdate2.eval x c.slot)).Enabled _ _ _
    at enabled
  change ∀ k, (commitIx c ms sg post).accts k = if metaIsWritable ms k then
    some ((Query.Update2.contract (x.key h.first) (x.key h.second) (h.toUpdate2.eval x c.slot)).apply
      c.acctOrEmpty k) else c.accts k at accts
  cases eq : h.toUpdate2.eval x c.slot with
  | error e =>
    rw [eq] at enabled
    simp [Query.Update2.contract, Contract.Enabled] at enabled
  | ok fields =>
    obtain ⟨fields₁, fields₂⟩ := fields
    rw [eq] at accts
    obtain ⟨distinct, writable, owned, _, writable', owned', _⟩ := safe x c.slot fields₁ fields₂ eq
    obtain ⟨_, v, read, new, compute, rfl, rfl⟩ := (Query.Update2.eval_ok ..).mp eq
    obtain ⟨sat, _, read⟩ := (guardedRead_eval_ok_iff _ _ _ _ x v).mp read
    exact ⟨x, v, new, saw, sat, read, compute, distinct, Wrote.of_two distinct (saw.writable _ ▸ writable)
      (saw.writable _ ▸ writable') (saw.acct _ ▸ saw.program ▸ owned) (saw.acct _ ▸ saw.program ▸ owned')
      accts rfl⟩

/-- One written account and an event. -/
theorem DslEvent.VerifiedHandlerEv.did {n : Nat} (h : DslEvent.VerifiedHandlerEv (Fin n) len α β)
    (safe : h.toUpdateEv.Safe) (bound : h.toUpdateEv.Bounded) {dupErr : UInt64} (bounds : AgaveTxBounds c ms sg ix)
    (ran : Ran (h.entry getClockSlot dupErr) c ms sg ix pid c') (fits : n < 2 ^ 64 := by decide) :
    ∃ x v new, Saw x c ms sg ix pid ∧ (∀ p ∈ h.specs, p.2.Sat x p.1) ∧ h.read.eval x = .ok v ∧
      (h.compute v c.slot).eval = .ok new ∧ Wrote c c' pid [(x.key h.target, (h.fields v c.slot new).words)] := by
  obtain ⟨st, post, same, stack, now, run, rfl⟩ := ran
  obtain ⟨count, enabled, accts⟩ := h.holds_of_ok safe bound dupErr bounds same stack now run fits
  have saw := Saw.of_inputs (c := c) (sg := sg) (ix := ix) (pid := pid) count
  generalize Query.inputs c ms sg ix pid (prefixIndex n count) = x at enabled accts saw
  change (Query.Update.contract (x.key h.target) (h.toUpdateEv.evalWords x c.slot)).Enabled _ _ _ at enabled
  change ∀ k, (commitIx c ms sg post).accts k = if metaIsWritable ms k then
    some ((Query.Update.contract (x.key h.target) (h.toUpdateEv.evalWords x c.slot)).apply c.acctOrEmpty k)
    else c.accts k at accts
  cases eq : h.toUpdateEv.eval x c.slot with
  | error e =>
    rw [show h.toUpdateEv.evalWords x c.slot = .error e by simp only [DslEvent.UpdateEv.evalWords, eq]] at enabled
    simp [Query.Update.contract, Contract.Enabled] at enabled
  | ok result =>
    obtain ⟨fields, event⟩ := result
    rw [show h.toUpdateEv.evalWords x c.slot = .ok fields by simp only [DslEvent.UpdateEv.evalWords, eq]] at accts
    obtain ⟨writable, owned, _⟩ := safe x c.slot fields event eq
    obtain ⟨_, v, read, new, compute, rfl, _⟩ := (h.toUpdateEv.eval_ok_iff x c.slot fields event).mp eq
    obtain ⟨sat, _, read⟩ := (guardedRead_eval_ok_iff _ _ _ _ x v).mp read
    exact ⟨x, v, new, saw, sat, read, compute, Wrote.of_one (saw.writable _ ▸ writable)
      (saw.acct _ ▸ saw.program ▸ owned) accts rfl⟩

/-- `k` written accounts. -/
theorem DslMultiWrite.VerifiedHandlerN.did {k n : Nat} (h : DslMultiWrite.VerifiedHandlerN k (Fin n) len α β)
    (safe : h.toUpdateN.Safe) (bound : h.toUpdateN.Bounded) {dupErr : UInt64} (bounds : AgaveTxBounds c ms sg ix)
    (ran : Ran (h.entry getClockSlot dupErr) c ms sg ix pid c') (fits : n < 2 ^ 64 := by decide) :
    ∃ x v new, Saw x c ms sg ix pid ∧ (∀ p ∈ h.specs, p.2.Sat x p.1) ∧ h.read.eval x = .ok v ∧
      (h.compute v c.slot).eval = .ok new ∧ (∀ i j : Fin k, i ≠ j → x.key (h.targets i) ≠ x.key (h.targets j)) ∧
      Wrote c c' pid (List.ofFn fun i => (x.key (h.targets i), (h.fields i v c.slot new).words)) := by
  obtain ⟨st, post, same, stack, now, run, rfl⟩ := ran
  obtain ⟨count, enabled, accts⟩ := h.holds_of_ok safe bound dupErr bounds same stack now run fits
  have saw := Saw.of_inputs (c := c) (sg := sg) (ix := ix) (pid := pid) count
  generalize Query.inputs c ms sg ix pid (prefixIndex n count) = x at enabled accts saw
  change (DslMultiWrite.UpdateN.contract (fun i => x.key (h.targets i))
    (h.toUpdateN.eval x c.slot)).Enabled _ _ _ at enabled
  change ∀ a, (commitIx c ms sg post).accts a = if metaIsWritable ms a then
    some ((DslMultiWrite.UpdateN.contract (fun i => x.key (h.targets i))
      (h.toUpdateN.eval x c.slot)).apply c.acctOrEmpty a) else c.accts a at accts
  cases eq : h.toUpdateN.eval x c.slot with
  | error e =>
    rw [eq] at enabled
    simp [DslMultiWrite.UpdateN.contract, Contract.Enabled] at enabled
  | ok fields =>
    rw [eq] at accts
    obtain ⟨distinct, each⟩ := safe x c.slot fields eq
    obtain ⟨_, v, read, new, compute, rfl⟩ := (h.toUpdateN.eval_ok x c.slot fields).mp eq
    obtain ⟨sat, _, read⟩ := (guardedRead_eval_ok_iff _ _ _ _ x v).mp read
    exact ⟨x, v, new, saw, sat, read, compute, distinct, Wrote.of_many distinct
      (fun i => saw.writable _ ▸ (each i).1) (fun i => saw.acct _ ▸ saw.program ▸ (each i).2.1) accts rfl⟩

/-- `k` written accounts and an event. -/
theorem DslMultiWrite.VerifiedHandlerNEv.did {k n : Nat} (h : DslMultiWrite.VerifiedHandlerNEv k (Fin n) len α β)
    (safe : h.toUpdateNEv.Safe) (bound : h.toUpdateNEv.Bounded) {dupErr : UInt64} (bounds : AgaveTxBounds c ms sg ix)
    (ran : Ran (h.entry getClockSlot dupErr) c ms sg ix pid c') (fits : n < 2 ^ 64 := by decide) :
    ∃ x v new, Saw x c ms sg ix pid ∧ (∀ p ∈ h.specs, p.2.Sat x p.1) ∧ h.read.eval x = .ok v ∧
      (h.compute v c.slot).eval = .ok new ∧ (∀ i j : Fin k, i ≠ j → x.key (h.targets i) ≠ x.key (h.targets j)) ∧
      Wrote c c' pid (List.ofFn fun i => (x.key (h.targets i), (h.fields i v c.slot new).words)) := by
  obtain ⟨st, post, same, stack, now, run, rfl⟩ := ran
  obtain ⟨count, enabled, accts⟩ := h.holds_of_ok safe bound dupErr bounds same stack now run fits
  have saw := Saw.of_inputs (c := c) (sg := sg) (ix := ix) (pid := pid) count
  generalize Query.inputs c ms sg ix pid (prefixIndex n count) = x at enabled accts saw
  change (DslMultiWrite.UpdateN.contract (fun i => x.key (h.targets i))
    (h.toUpdateNEv.evalWords x c.slot)).Enabled _ _ _ at enabled
  change ∀ a, (commitIx c ms sg post).accts a = if metaIsWritable ms a then
    some ((DslMultiWrite.UpdateN.contract (fun i => x.key (h.targets i))
      (h.toUpdateNEv.evalWords x c.slot)).apply c.acctOrEmpty a) else c.accts a at accts
  cases eq : h.toUpdateNEv.eval x c.slot with
  | error e =>
    rw [show h.toUpdateNEv.evalWords x c.slot = .error e by
      simp only [DslMultiWrite.UpdateNEv.evalWords, eq]] at enabled
    simp [DslMultiWrite.UpdateN.contract, Contract.Enabled] at enabled
  | ok result =>
    obtain ⟨fields, event⟩ := result
    rw [show h.toUpdateNEv.evalWords x c.slot = .ok fields by
      simp only [DslMultiWrite.UpdateNEv.evalWords, eq]] at accts
    obtain ⟨distinct, each⟩ := safe x c.slot fields event eq
    obtain ⟨_, v, read, new, compute, rfl, _⟩ := (h.toUpdateNEv.eval_ok_iff x c.slot fields event).mp eq
    obtain ⟨sat, _, read⟩ := (guardedRead_eval_ok_iff _ _ _ _ x v).mp read
    exact ⟨x, v, new, saw, sat, read, compute, distinct, Wrote.of_many distinct
      (fun i => saw.writable _ ▸ (each i).1) (fun i => saw.acct _ ▸ saw.program ▸ (each i).2.1) accts rfl⟩

/-! ### Accounts of other programs -/

/-- Every successful run of `entry` leaves the accounts of other programs their owner and data. Their lamports can
    only grow. -/
def KeepsForeign (entry : Ptr → SolanaM Unit) (pid : Pubkey) : Prop :=
  ∀ c ms sg ix c', AgaveTxBounds c ms sg ix → Ran entry c ms sg ix pid c' →
    ∀ k a, c.accts k = some a → a.owner ≠ pid →
      ∃ lamports, a.lamports.toNat ≤ lamports.toNat ∧ c'.accts k = some { a with lamports }

theorem KeepsForeign.rows {rows : CheckedDispatch.OpcodeRows} {bad : UInt64}
    (each : ∀ row ∈ rows, KeepsForeign row.2 pid) (unique : (rows.map Prod.fst).Nodup := by decide) :
    KeepsForeign (CheckedDispatch.dispatchRows rows bad) pid := by
  intro c ms sg ix c' bounds ran k a get other
  obtain ⟨_, handler, member, done⟩ := ran.row bounds unique
  exact each _ member c ms sg ix c' bounds done k a get other

/-- `KeptKeeping.other_record` for a program that leaves the accounts of other programs as they are: nothing is left
    to show about our own instructions. -/
theorem KeptKeeping.foreign_record {d : Deployment} {other key : Pubkey} {keeps : Chain → Chain → Prop} {size : Nat}
    {P : Nat → ByteArray → Prop} {allowed : List TxAccMeta → List Pubkey → ByteArray → Prop} {Given : Chain → Prop}
    (base : KeptKeeping d other keeps allowed Given) (third : other ≠ d.progId)
    (later : ∀ s s' data, s ≤ s' → P s data → P s' data)
    (follows : ∀ c c', keeps c c' → KeepsRecord other key size P c c')
    (foreign : KeepsForeign d.entrypoint d.progId) :
    KeptKeeping d other keeps allowed (fun c => Given c ∧ Record other key size P c) := by
  refine base.other_record third later follows fun c ms sg ix calls c' _ _ record step => ?_
  obtain ⟨bounds, ran⟩ := step.ran
  obtain ⟨a, get, own, sized, lam, holds⟩ := record
  obtain ⟨more, grew, now⟩ := foreign c ms sg ix c' bounds ran key a get (own ▸ third)
  refine ⟨_, now, own, sized, fun empty => lam (UInt64.toNat_inj.mp ?_), step.slot_eq ▸ holds⟩
  change more = 0 at empty
  rw [empty] at grew
  exact Nat.le_zero.mp grew

end LeanSVM.Verify
