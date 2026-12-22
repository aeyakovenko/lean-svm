import LeanSVM.Verify.CheckedDispatch
import LeanSVM.Verify.DispatchFrameTactic
import LeanSVM.Verify.TransactionDsl

/-!
# Records that every transaction keeps (`lean-svm#196`)

A `Record` is an account of the program with a given size, lamports, and a property `P` of its data. An entry point
`EntryKeeps` it if every successful run does. Then all transactions keep it (`Transactions.keeps_record`): other
programs, the removal of empty accounts and the passing of time are dealt with here. An entry point with several
handlers is put together by `dispatchRows_keeps`, and for a DSL handler only the step about the program is left.
-/

set_option autoImplicit false

namespace LeanSVM.Verify
open LeanSVM LeanSVM.Verify HandlerContract
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler

variable {d : Deployment} {c c' : Chain} {pid key : Pubkey} {size : Nat} {P : Nat → ByteArray → Prop}
  {allowed : List TxAccMeta → List Pubkey → ByteArray → Prop}

/-- `key` is an account of `pid` with this size, with lamports, whose data satisfies `P` at the current slot.
    `P` sees the data and the slot only: a promise about the number of lamports needs something else. -/
def Record (pid key : Pubkey) (size : Nat) (P : Nat → ByteArray → Prop) (c : Chain) : Prop :=
  ∃ a, c.accts key = some a ∧ a.owner = pid ∧ a.data.size = size ∧ a.lamports ≠ 0 ∧ P c.slot.toNat a.data

/-- Every successful run of the entry point `run` of `pid`, on accounts, signers and data that are `allowed`,
    keeps the record. -/
def EntryKeeps (pid key : Pubkey) (size : Nat) (P : Nat → ByteArray → Prop) (run : Ptr → SolanaM Unit)
    (allowed : List TxAccMeta → List Pubkey → ByteArray → Prop := fun _ _ _ => True) : Prop :=
  ∀ (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (st post : SvmState),
    Record pid key size P c → allowed ms sg ix → AgaveTxBounds c ms sg ix →
    st.mem = (serializeTx c ms sg ix pid).mem → st.stackSp = STACK_MEM_HI → st.slot = c.slot →
    run ACC_MEM_LO st = .ok () post → Record pid key size P (commitIx c ms sg post)

/-- `EntryKeeps` while something else is `known` of the chain before the instruction. -/
def EntryKeepsGiven (known : Chain → Prop) (pid key : Pubkey) (size : Nat) (P : Nat → ByteArray → Prop)
    (run : Ptr → SolanaM Unit)
    (allowed : List TxAccMeta → List Pubkey → ByteArray → Prop := fun _ _ _ => True) : Prop :=
  ∀ (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (st post : SvmState),
    known c → Record pid key size P c → allowed ms sg ix → AgaveTxBounds c ms sg ix →
    st.mem = (serializeTx c ms sg ix pid).mem → st.stackSp = STACK_MEM_HI → st.slot = c.slot →
    run ACC_MEM_LO st = .ok () post → Record pid key size P (commitIx c ms sg post)

theorem EntryKeepsGiven.entryKeeps {run : Ptr → SolanaM Unit}
    (keeps : EntryKeepsGiven (fun _ => True) pid key size P run allowed) : EntryKeeps pid key size P run allowed :=
  fun c ms sg ix st post => keeps c ms sg ix st post trivial

/-- What a handler step may use of `known`: the chain its accounts were read from has it. -/
def Known {ι : Type} (known : Chain → Prop) (x : Query.Inputs ι) (slot : UInt64) : Prop :=
  ∃ c, known c ∧ c.slot = slot ∧ ∀ i, x.acct i = c.acctOrEmpty (x.key i)

/-- An instruction of this program is `allowed`. Entries of other programs always are. -/
def TxEntry.Allowed (allowed : List TxAccMeta → List Pubkey → ByteArray → Prop) : TxEntry → Prop
  | .ours ms sg ix _ => allowed ms sg ix
  | .other _ => True

theorem TxEntry.all_allowed (e : TxEntry) : e.Allowed (fun _ _ _ => True) := by
  cases e
  all_goals exact True.intro

/-- One entry keeps the record. -/
theorem EntryStep.keeps_record (later : ∀ s s' data, s ≤ s' → P s data → P s' data)
    (keeps : EntryKeeps d.progId key size P d.entrypoint allowed) {e : TxEntry} (step : EntryStep d c e c')
    (ok : e.Allowed allowed) (record : Record d.progId key size P c) : Record d.progId key size P c' := by
  cases step with
  | ours _ _ bounds _ run _ =>
    exact keeps c _ _ _ _ _ record ok bounds (by exact rfl) (by exact rfl) (by exact rfl) run
  | other notOurs rules _ =>
    obtain ⟨a, get, own, sized, lam, holds⟩ := record
    obtain ⟨lam', more, get'⟩ := rules.ownerRule key a get (by
      rw [own]
      exact fun h => notOurs h.symm)
    refine ⟨_, get', own, sized, fun z => lam (UInt64.toNat_inj.mp ?_), later _ _ _ rules.slotMono holds⟩
    change lam' = 0 at z
    rw [z] at more
    exact Nat.le_zero.mp more

/-- If the entry point keeps the record, then so does every history in which each instruction of the program is
    `allowed`. `P` has to stay true as time passes. -/
theorem Transactions.keeps_record (later : ∀ s s' data, s ≤ s' → P s data → P s' data)
    (keeps : EntryKeeps d.progId key size P d.entrypoint allowed) {history : List (List TxEntry)}
    (run : Transactions d c c' history) (start : Record d.progId key size P c)
    (ok : ∀ e ∈ history.flatten, e.Allowed allowed := by exact fun e _ => TxEntry.all_allowed e) :
    Record d.progId key size P c' := by
  refine Transactions.induct (d := d)
    (fun done x => (∀ e ∈ done, e.Allowed allowed) → Record d.progId key size P x)
    ?_ ?_ ?_ run (fun _ => start) ok
  · intro done s e s' kept step all
    exact step.keeps_record later keeps (all e (List.mem_append_right _ List.mem_cons_self))
      (kept fun x member => all x (List.mem_append_left _ member))
  · intro _ _ kept all
    obtain ⟨a, get, own, sized, lam, holds⟩ := kept all
    exact ⟨a, reapZeroLamportAccounts_accts_some.mpr ⟨get, lam⟩, own, sized, lam, holds⟩
  · intro _ _ _ slot accts kept all
    obtain ⟨a, get, own, sized, lam, holds⟩ := kept all
    exact ⟨a, accts ▸ get, own, sized, lam, later _ _ _ slot holds⟩

/-! ### Several handlers -/

/-- Nothing to show for a handler that `allowed` never lets run. -/
theorem EntryKeeps.excluded {run : Ptr → SolanaM Unit} (never : ∀ ms sg ix, allowed ms sg ix → False) :
    EntryKeeps pid key size P run allowed :=
  fun _ ms sg ix _ _ _ ok => (never ms sg ix ok).elim

/-- When a dispatch table succeeds on an instruction with a first data byte, the row with that tag ran. -/
theorem dispatchRows_row {rows : CheckedDispatch.OpcodeRows} {bad : UInt64} {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {st post : SvmState} (bounds : AgaveTxBounds c ms sg ix)
    (same : st.mem = (serializeTx c ms sg ix pid).mem)
    (run : CheckedDispatch.dispatchRows rows bad ACC_MEM_LO st = .ok () post)
    (unique : (rows.map Prod.fst).Nodup := by decide) :
    0 < ix.size ∧ ∃ handler, (byteArrayRead ix 0, handler) ∈ rows ∧ handler ACC_MEM_LO st = .ok () post := by
  have valid : ValidSerializedInput st ACC_MEM_LO (txAccSpecs c ms sg) (UInt64.ofNat ix.size) :=
    validSerializedInput_of_mem_eq same (serializeTx_valid_input_of_bounds c ms sg ix pid bounds)
  obtain ⟨long, chosen⟩ := DispatchFrameTactic.dispatch_opcode_peel
    (body := fun _ _ _ _ op => CheckedDispatch.selectOp rows bad op ACC_MEM_LO) valid run
  have short := bounds.2.2
  have nonEmpty : 0 < ix.size := by
    refine Nat.pos_of_ne_zero fun none => ?_
    rw [none] at long
    exact absurd long (by decide)
  have byte : st.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8) = byteArrayRead ix 0 := by
    have h := serializeTx_ix_byte c ms sg ix pid short nonEmpty
    rw [show (UInt64.ofNat 0 : UInt64) = 0 from rfl, u64_add_0] at h
    exact (congrFun same _).trans h
  rw [byte] at chosen
  exact ⟨nonEmpty, (CheckedDispatch.selectOp_iff unique).mp chosen⟩

/-- An entry point that routes on the first data byte keeps the record if every handler does. Each handler may
    use that the first byte is its tag. -/
theorem dispatchRows_keeps (rows : CheckedDispatch.OpcodeRows) (bad : UInt64)
    (each : ∀ row ∈ rows, EntryKeeps pid key size P row.2
      (fun ms sg ix => allowed ms sg ix ∧ 0 < ix.size ∧ byteArrayRead ix 0 = row.1))
    (unique : (rows.map Prod.fst).Nodup := by decide) :
    EntryKeeps pid key size P (CheckedDispatch.dispatchRows rows bad) allowed := by
  intro c ms sg ix st post record ok bounds same stack now run
  obtain ⟨nonEmpty, handler, member, done⟩ := dispatchRows_row bounds same run unique
  exact each _ member c ms sg ix st post record ⟨ok, nonEmpty, rfl⟩ bounds same stack now done

/-! ### What the DSL handlers leave to the author -/

/-- The data of `a` after the words `fields` are written into it. -/
def afterWrites (a : ChainAcct) (fields : Contract.Words) : ByteArray :=
  ((Contract.words Pubkey.zero fields).apply (fun _ => a) Pubkey.zero).data

private theorem words_apply_at (k k' : Pubkey) (fs : Contract.Words) (db db' : AccountDb) (same : db k = db' k') :
    (Contract.words k fs).apply db k = (Contract.words k' fs).apply db' k' := by
  induction fs generalizing db db' with
  | nil => exact same
  | cons f rest ih =>
    refine ih _ _ ?_
    simp only [Contract.apply, ↓reduceIte, same]

/-- Writing words to `t` keeps `P` of the account at `key`, if it does so when `t` is `key`. -/
private theorem words_keeps {s : Nat} {t : Pubkey} {fields : Contract.Words} {db : AccountDb} {a : ChainAcct}
    (at_ : db key = a) (holds : P s a.data) (step : t = key → P s (afterWrites a fields)) :
    P s ((Contract.words t fields).apply db key).data := by
  by_cases same : t = key
  · subst same
    rw [words_apply_at t Pubkey.zero fields db (fun _ => a) at_]
    exact step rfl
  · rw [Query.Update2.words_other _ _ _ _ (Ne.symm same), at_]
    exact holds

private theorem record_of_apply {a : ChainAcct} {ms : List TxAccMeta} {contract : Contract}
    (get : c.accts key = some a) (own : a.owner = pid) (sized : a.data.size = size) (lam : a.lamports ≠ 0)
    (holds : P c.slot.toNat a.data) (slot : c'.slot = c.slot)
    (accts : c'.accts key = if metaIsWritable ms key then some (contract.apply c.acctOrEmpty key) else c.accts key)
    (lamports : (contract.apply c.acctOrEmpty key).lamports = a.lamports)
    (data : P c.slot.toNat (contract.apply c.acctOrEmpty key).data) : Record pid key size P c' := by
  have acct : c.acctOrEmpty key = a := by simp [Chain.acctOrEmpty, get]
  have meta_ := contract.metadata c.acctOrEmpty key
  unfold Record
  rw [accts, slot]
  split
  · exact ⟨_, rfl, meta_.2.1.trans (acct ▸ own), meta_.2.2.2.trans (acct ▸ sized), lamports ▸ lam, data⟩
  · exact ⟨a, get, own, sized, lam, holds⟩

private theorem keys_of_prefix {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {n : Nat}
    (count : n ≤ ms.length) :
    (ms.take n).map TxAccMeta.key = List.ofFn (Query.inputs c ms sg ix pid (prefixIndex n count)).key := by
  refine List.ext_getElem (by simp [Nat.min_eq_left count]) fun i _ _ => ?_
  simp only [List.getElem_map, List.getElem_take, List.getElem_ofFn]
  rfl

namespace VerifiedHandler.VerifiedHandler

variable {ι α β : Type} {len : UInt64}

/-- `entryKeeps` for `EntryKeepsGiven`: each step may also use `Known known x slot`. -/
theorem entryKeepsGiven {n : Nat} {known : Chain → Prop} (h : VerifiedHandler (Fin n) len α β) (safe : h.toUpdate.Safe)
    (bound : h.toUpdate.Bounded) (dupErr : UInt64)
    (step : ∀ (ms : List TxAccMeta) (sg : List Pubkey) (x : Query.Inputs (Fin n)) (slot : UInt64) (v : α) (new : β),
      Known known x slot → allowed ms sg x.ix → (ms.take n).map TxAccMeta.key = List.ofFn x.key →
        (∀ p ∈ h.specs, p.2.Sat x p.1) →
      h.read.eval x = .ok v → (h.compute v slot).eval = .ok new → x.key h.target = key →
      (x.acct h.target).data.size = size → P slot.toNat (x.acct h.target).data →
      P slot.toNat (afterWrites (x.acct h.target) (h.fields v slot new).words))
    (fits : n < 2 ^ 64 := by decide) :
    EntryKeepsGiven known pid key size P (h.entry getClockSlot dupErr) allowed := by
  intro c ms sg ix st post kn ⟨a, get, own, sized, lam, holds⟩ ok bounds same stack now run
  obtain ⟨count, enabled, accts⟩ := h.holds_of_ok safe bound dupErr bounds same stack now run fits
  have acct : c.acctOrEmpty key = a := by simp [Chain.acctOrEmpty, get]
  have keys := keys_of_prefix (c := c) (sg := sg) (ix := ix) (pid := pid) count
  have written := accts key
  generalize inputs : Query.inputs c ms sg ix pid (prefixIndex n count) = x at enabled written keys
  have look : ∀ i, x.acct i = c.acctOrEmpty (x.key i) := by
    subst inputs
    exact fun _ => rfl
  have data : x.ix = ix := by
    subst inputs
    rfl
  change (Query.Update.contract (x.key h.target) (h.toUpdate.eval x c.slot)).Enabled _ _ _ at enabled
  change (commitIx c ms sg post).accts key = if metaIsWritable ms key then
    some ((Query.Update.contract (x.key h.target) (h.toUpdate.eval x c.slot)).apply c.acctOrEmpty key)
    else c.accts key at written
  cases eq : h.toUpdate.eval x c.slot with
  | error e =>
    rw [eq] at enabled
    simp [Query.Update.contract, Contract.Enabled] at enabled
  | ok fields =>
    rw [eq] at written
    obtain ⟨_, v, read, new, compute, rfl⟩ := (Query.Update.eval_ok ..).mp eq
    obtain ⟨sat, _, read⟩ := (guardedRead_eval_ok_iff _ _ _ _ x v).mp read
    refine record_of_apply get own sized lam holds rfl written
      (by rw [Query.Update.contract, Contract.words_lamports, acct]) (words_keeps acct holds fun target => ?_)
    have old : x.acct h.target = a := by rw [look, target, acct]
    exact old ▸ step ms sg x c.slot v new ⟨c, kn, rfl, look⟩ (data.symm ▸ ok)
      keys sat read compute target (old.symm ▸ sized)
      (old.symm ▸ holds)

/-- A DSL handler keeps the record if, run with the record as its target, what it writes still satisfies `P`. -/
theorem entryKeeps {n : Nat} (h : VerifiedHandler (Fin n) len α β) (safe : h.toUpdate.Safe)
    (bound : h.toUpdate.Bounded) (dupErr : UInt64)
    (step : ∀ (ms : List TxAccMeta) (sg : List Pubkey) (x : Query.Inputs (Fin n)) (slot : UInt64) (v : α) (new : β),
      allowed ms sg x.ix → (ms.take n).map TxAccMeta.key = List.ofFn x.key → (∀ p ∈ h.specs, p.2.Sat x p.1) →
      h.read.eval x = .ok v → (h.compute v slot).eval = .ok new → x.key h.target = key →
      (x.acct h.target).data.size = size → P slot.toNat (x.acct h.target).data →
      P slot.toNat (afterWrites (x.acct h.target) (h.fields v slot new).words))
    (fits : n < 2 ^ 64 := by decide) :
    EntryKeeps pid key size P (h.entry getClockSlot dupErr) allowed :=
  (h.entryKeepsGiven safe bound dupErr (known := fun _ => True)
    (fun ms sg x slot v new _ => step ms sg x slot v new) fits).entryKeeps

end VerifiedHandler.VerifiedHandler

namespace VerifiedHandler.VerifiedHandler2

variable {ι α β : Type} {len : UInt64}

/-- `entryKeeps` for `EntryKeepsGiven`: each step may also use `Known known x slot`. -/
theorem entryKeepsGiven {n : Nat} {known : Chain → Prop} (h : VerifiedHandler2 (Fin n) len α β)
  (safe : h.toUpdate2.Safe)
    (bound : h.toUpdate2.Bounded) (dupErr : UInt64)
    (first : ∀ (ms : List TxAccMeta) (sg : List Pubkey) (x : Query.Inputs (Fin n)) (slot : UInt64) (v : α) (new : β),
      Known known x slot → allowed ms sg x.ix → (ms.take n).map TxAccMeta.key = List.ofFn x.key →
        (∀ p ∈ h.specs, p.2.Sat x p.1) →
      h.read.eval x = .ok v → (h.compute v slot).eval = .ok new → x.key h.first = key →
      (x.acct h.first).data.size = size → P slot.toNat (x.acct h.first).data →
      P slot.toNat (afterWrites (x.acct h.first) (h.fields₁ v slot new).words))
    (second : ∀ (ms : List TxAccMeta) (sg : List Pubkey) (x : Query.Inputs (Fin n)) (slot : UInt64) (v : α) (new : β),
      Known known x slot → allowed ms sg x.ix → (ms.take n).map TxAccMeta.key = List.ofFn x.key →
        (∀ p ∈ h.specs, p.2.Sat x p.1) →
      h.read.eval x = .ok v → (h.compute v slot).eval = .ok new → x.key h.second = key →
      (x.acct h.second).data.size = size → P slot.toNat (x.acct h.second).data →
      P slot.toNat (afterWrites (x.acct h.second) (h.fields₂ v slot new).words))
    (fits : n < 2 ^ 64 := by decide) :
    EntryKeepsGiven known pid key size P (h.entry getClockSlot dupErr) allowed := by
  intro c ms sg ix st post kn ⟨a, get, own, sized, lam, holds⟩ ok bounds same stack now run
  obtain ⟨count, enabled, accts⟩ := h.holds_of_ok safe bound dupErr bounds same stack now run fits
  have acct : c.acctOrEmpty key = a := by simp [Chain.acctOrEmpty, get]
  have keys := keys_of_prefix (c := c) (sg := sg) (ix := ix) (pid := pid) count
  have written := accts key
  generalize inputs : Query.inputs c ms sg ix pid (prefixIndex n count) = x at enabled written keys
  have look : ∀ i, x.acct i = c.acctOrEmpty (x.key i) := by
    subst inputs
    exact fun _ => rfl
  have data : x.ix = ix := by
    subst inputs
    rfl
  change (Query.Update2.contract (x.key h.first) (x.key h.second) (h.toUpdate2.eval x c.slot)).Enabled _ _ _
    at enabled
  change (commitIx c ms sg post).accts key = if metaIsWritable ms key then
    some ((Query.Update2.contract (x.key h.first) (x.key h.second) (h.toUpdate2.eval x c.slot)).apply
      c.acctOrEmpty key) else c.accts key at written
  cases eq : h.toUpdate2.eval x c.slot with
  | error e =>
    rw [eq] at enabled
    simp [Query.Update2.contract, Contract.Enabled] at enabled
  | ok fields =>
    obtain ⟨fields₁, fields₂⟩ := fields
    rw [eq] at written
    have distinct := (safe x c.slot fields₁ fields₂ eq).1
    change x.key h.first ≠ x.key h.second at distinct
    obtain ⟨_, v, read, new, compute, rfl, rfl⟩ := (Query.Update2.eval_ok ..).mp eq
    obtain ⟨sat, _, read⟩ := (guardedRead_eval_ok_iff _ _ _ _ x v).mp read
    have old : ∀ i, x.key i = key → x.acct i = a := fun i target => by rw [look, target, acct]
    refine record_of_apply get own sized lam holds rfl written
      (by simp only [Query.Update2.contract, Contract.apply, Contract.words_lamports, acct]) ?_
    simp only [Query.Update2.contract, Contract.apply]
    dsimp only [VerifiedHandler2.toUpdate2]
    refine words_keeps (a := (Contract.words (x.key h.first) _ |>.apply c.acctOrEmpty) key) rfl
      (words_keeps acct holds fun target => ?_) fun target => ?_
    · exact old _ target ▸ first ms sg x c.slot v new ⟨c, kn, rfl, look⟩ (data.symm ▸ ok) keys sat read compute target
        ((old _ target).symm ▸ sized) ((old _ target).symm ▸ holds)
    · have other : key ≠ x.key h.first := fun e => distinct (e.symm.trans target.symm)
      rw [show afterWrites ((Contract.words (x.key h.first) (h.fields₁ v c.slot new).words).apply c.acctOrEmpty key)
          (h.fields₂ v c.slot new).words = afterWrites a (h.fields₂ v c.slot new).words by
        rw [Query.Update2.words_other _ _ _ _ other, acct]]
      exact old _ target ▸ second ms sg x c.slot v new ⟨c, kn, rfl, look⟩ (data.symm ▸ ok) keys sat read compute target
        ((old _ target).symm ▸ sized) ((old _ target).symm ▸ holds)

/-- As `VerifiedHandler.entryKeeps`, with one question for each of the two written accounts. -/
theorem entryKeeps {n : Nat} (h : VerifiedHandler2 (Fin n) len α β) (safe : h.toUpdate2.Safe)
    (bound : h.toUpdate2.Bounded) (dupErr : UInt64)
    (first : ∀ (ms : List TxAccMeta) (sg : List Pubkey) (x : Query.Inputs (Fin n)) (slot : UInt64) (v : α) (new : β),
      allowed ms sg x.ix → (ms.take n).map TxAccMeta.key = List.ofFn x.key → (∀ p ∈ h.specs, p.2.Sat x p.1) →
      h.read.eval x = .ok v → (h.compute v slot).eval = .ok new → x.key h.first = key →
      (x.acct h.first).data.size = size → P slot.toNat (x.acct h.first).data →
      P slot.toNat (afterWrites (x.acct h.first) (h.fields₁ v slot new).words))
    (second : ∀ (ms : List TxAccMeta) (sg : List Pubkey) (x : Query.Inputs (Fin n)) (slot : UInt64) (v : α) (new : β),
      allowed ms sg x.ix → (ms.take n).map TxAccMeta.key = List.ofFn x.key → (∀ p ∈ h.specs, p.2.Sat x p.1) →
      h.read.eval x = .ok v → (h.compute v slot).eval = .ok new → x.key h.second = key →
      (x.acct h.second).data.size = size → P slot.toNat (x.acct h.second).data →
      P slot.toNat (afterWrites (x.acct h.second) (h.fields₂ v slot new).words))
    (fits : n < 2 ^ 64 := by decide) :
    EntryKeeps pid key size P (h.entry getClockSlot dupErr) allowed :=
  (h.entryKeepsGiven safe bound dupErr (known := fun _ => True)
    (fun ms sg x slot v new _ => first ms sg x slot v new)
    (fun ms sg x slot v new _ => second ms sg x slot v new) fits).entryKeeps

end VerifiedHandler.VerifiedHandler2

namespace VerifiedCpiHandler.VerifiedCloseHandler

variable {ι α β : Type} {len : UInt64}

/-- `entryKeeps` for `EntryKeepsGiven`: each step may also use `Known known x slot`. -/
theorem entryKeepsGiven {n : Nat} {known : Chain → Prop} (h : VerifiedCpiHandler.VerifiedCloseHandler (Fin n) len α β)
  (safe : h.toClose.Safe)
    (bound : h.toClose.Bounded) (dupErr : UInt64)
    (never : ∀ (ms : List TxAccMeta) (sg : List Pubkey) (x : Query.Inputs (Fin n)) (slot : UInt64) (v : α) (new : β),
      Known known x slot → allowed ms sg x.ix → (ms.take n).map TxAccMeta.key = List.ofFn x.key →
        (∀ p ∈ h.specs, p.2.Sat x p.1) →
      h.read.eval x = .ok v → (h.compute v slot).eval = .ok new → x.key h.target = key →
      (x.acct h.target).data.size = size → P slot.toNat (x.acct h.target).data → False)
    (fits : n < 2 ^ 64 := by decide) :
    EntryKeepsGiven known pid key size P (h.entry getClockSlot dupErr) allowed := by
  intro c ms sg ix st post kn ⟨a, get, own, sized, lam, holds⟩ ok bounds same stack now run
  obtain ⟨value, w, time, slot, _⟩ := TxForward.fwd_getClockSlot st
    (by unfold MathSpecs.StackRoom
        rw [stack]
        decide)
    (by rw [stack]
        decide)
  obtain rfl : value = c.slot := slot.trans now
  obtain ⟨count, enabled, accts⟩ := h.holds_of_ok safe bound dupErr bounds same time run fits
  obtain ⟨fields, eq, closed⟩ := h.closed_of_model safe count enabled accts
  have acct : c.acctOrEmpty key = a := by simp [Chain.acctOrEmpty, get]
  have keys := keys_of_prefix (c := c) (sg := sg) (ix := ix) (pid := pid) count
  generalize inputs : Query.inputs c ms sg ix pid (prefixIndex n count) = x at eq closed keys
  have look : ∀ i, x.acct i = c.acctOrEmpty (x.key i) := by
    subst inputs
    exact fun _ => rfl
  have data : x.ix = ix := by
    subst inputs
    rfl
  have nowSlot : (commitIx c ms sg post).slot = c.slot := rfl
  unfold Record
  rw [nowSlot]
  by_cases target : x.key h.target = key
  · obtain ⟨_, _, v, read, new, compute, _⟩ := (Query.Close.eval_ok ..).mp eq
    obtain ⟨sat, _, read⟩ := (guardedRead_eval_ok_iff _ _ _ _ x v).mp read
    have old : x.acct h.target = a := by rw [look, target, acct]
    exact (never ms sg x c.slot v new ⟨c, kn, rfl, look⟩ (data.symm ▸ ok)
      keys sat read compute target (old.symm ▸ sized)
      (old.symm ▸ holds)).elim
  by_cases paid : x.key h.dest = key
  · have sum := closed.noOverflow
    have get' := closed.paid
    rw [paid] at sum get'
    rw [acct] at sum get'
    refine ⟨_, get', own, sized, fun zero => lam (UInt64.toNat_inj.mp ?_), holds⟩
    have total := congrArg UInt64.toNat zero
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt sum] at total
    exact Nat.eq_zero_of_add_eq_zero_right total
  · have same' := closed.others key (Ne.symm target) (Ne.symm paid)
    rw [acct] at same'
    refine ⟨a, ?_, own, sized, lam, holds⟩
    unfold Chain.acctOrEmpty at same'
    split at same'
    · next found => exact found.trans (congrArg some same')
    · exact absurd (congrArg ChainAcct.lamports same').symm lam

/-- A closing handler keeps the record if the record is never the account it closes. Receiving the lamports
    changes nothing that `Record` sees. -/
theorem entryKeeps {n : Nat} (h : VerifiedCpiHandler.VerifiedCloseHandler (Fin n) len α β) (safe : h.toClose.Safe)
    (bound : h.toClose.Bounded) (dupErr : UInt64)
    (never : ∀ (ms : List TxAccMeta) (sg : List Pubkey) (x : Query.Inputs (Fin n)) (slot : UInt64) (v : α) (new : β),
      allowed ms sg x.ix → (ms.take n).map TxAccMeta.key = List.ofFn x.key → (∀ p ∈ h.specs, p.2.Sat x p.1) →
      h.read.eval x = .ok v → (h.compute v slot).eval = .ok new → x.key h.target = key →
      (x.acct h.target).data.size = size → P slot.toNat (x.acct h.target).data → False)
    (fits : n < 2 ^ 64 := by decide) :
    EntryKeeps pid key size P (h.entry getClockSlot dupErr) allowed :=
  (h.entryKeepsGiven safe bound dupErr (known := fun _ => True)
    (fun ms sg x slot v new _ => never ms sg x slot v new) fits).entryKeeps

end VerifiedCpiHandler.VerifiedCloseHandler

namespace DslEvent.VerifiedHandlerEv

variable {ι α β : Type} {len : UInt64}

/-- `entryKeeps` for `EntryKeepsGiven`: each step may also use `Known known x slot`. -/
theorem entryKeepsGiven {n : Nat} {known : Chain → Prop} (h : DslEvent.VerifiedHandlerEv (Fin n) len α β)
  (safe : h.toUpdateEv.Safe)
    (bound : h.toUpdateEv.Bounded) (dupErr : UInt64)
    (step : ∀ (ms : List TxAccMeta) (sg : List Pubkey) (x : Query.Inputs (Fin n)) (slot : UInt64) (v : α) (new : β),
      Known known x slot → allowed ms sg x.ix → (ms.take n).map TxAccMeta.key = List.ofFn x.key →
        (∀ p ∈ h.specs, p.2.Sat x p.1) →
      h.read.eval x = .ok v → (h.compute v slot).eval = .ok new → x.key h.target = key →
      (x.acct h.target).data.size = size → P slot.toNat (x.acct h.target).data →
      P slot.toNat (afterWrites (x.acct h.target) (h.fields v slot new).words))
    (fits : n < 2 ^ 64 := by decide) :
    EntryKeepsGiven known pid key size P (h.entry getClockSlot dupErr) allowed := by
  intro c ms sg ix st post kn ⟨a, get, own, sized, lam, holds⟩ ok bounds same stack now run
  obtain ⟨count, enabled, accts⟩ := h.holds_of_ok safe bound dupErr bounds same stack now run fits
  have acct : c.acctOrEmpty key = a := by simp [Chain.acctOrEmpty, get]
  have keys := keys_of_prefix (c := c) (sg := sg) (ix := ix) (pid := pid) count
  have written := accts key
  generalize inputs : Query.inputs c ms sg ix pid (prefixIndex n count) = x at enabled written keys
  have look : ∀ i, x.acct i = c.acctOrEmpty (x.key i) := by
    subst inputs
    exact fun _ => rfl
  have data : x.ix = ix := by
    subst inputs
    rfl
  change (Query.Update.contract (x.key h.target) (h.toUpdateEv.evalWords x c.slot)).Enabled _ _ _ at enabled
  change (commitIx c ms sg post).accts key = if metaIsWritable ms key then
    some ((Query.Update.contract (x.key h.target) (h.toUpdateEv.evalWords x c.slot)).apply c.acctOrEmpty key)
    else c.accts key at written
  cases eq : h.toUpdateEv.eval x c.slot with
  | error e =>
    rw [show h.toUpdateEv.evalWords x c.slot = .error e by simp only [DslEvent.UpdateEv.evalWords, eq]] at enabled
    simp [Query.Update.contract, Contract.Enabled] at enabled
  | ok result =>
    obtain ⟨fields, event⟩ := result
    rw [show h.toUpdateEv.evalWords x c.slot = .ok fields by simp only [DslEvent.UpdateEv.evalWords, eq]] at written
    obtain ⟨_, v, read, new, compute, rfl, _⟩ := (h.toUpdateEv.eval_ok_iff x c.slot fields event).mp eq
    obtain ⟨sat, _, read⟩ := (guardedRead_eval_ok_iff _ _ _ _ x v).mp read
    refine record_of_apply get own sized lam holds rfl written
      (by rw [Query.Update.contract, Contract.words_lamports, acct]) (words_keeps acct holds fun target => ?_)
    have old : x.acct h.target = a := by rw [look, target, acct]
    exact old ▸ step ms sg x c.slot v new ⟨c, kn, rfl, look⟩ (data.symm ▸ ok)
      keys sat read compute target (old.symm ▸ sized)
      (old.symm ▸ holds)

/-- As `VerifiedHandler.entryKeeps`, for a handler with an event. -/
theorem entryKeeps {n : Nat} (h : DslEvent.VerifiedHandlerEv (Fin n) len α β) (safe : h.toUpdateEv.Safe)
    (bound : h.toUpdateEv.Bounded) (dupErr : UInt64)
    (step : ∀ (ms : List TxAccMeta) (sg : List Pubkey) (x : Query.Inputs (Fin n)) (slot : UInt64) (v : α) (new : β),
      allowed ms sg x.ix → (ms.take n).map TxAccMeta.key = List.ofFn x.key → (∀ p ∈ h.specs, p.2.Sat x p.1) →
      h.read.eval x = .ok v → (h.compute v slot).eval = .ok new → x.key h.target = key →
      (x.acct h.target).data.size = size → P slot.toNat (x.acct h.target).data →
      P slot.toNat (afterWrites (x.acct h.target) (h.fields v slot new).words))
    (fits : n < 2 ^ 64 := by decide) :
    EntryKeeps pid key size P (h.entry getClockSlot dupErr) allowed :=
  (h.entryKeepsGiven safe bound dupErr (known := fun _ => True)
    (fun ms sg x slot v new _ => step ms sg x slot v new) fits).entryKeeps

end DslEvent.VerifiedHandlerEv

/-! ### Handlers with `k` written accounts -/

private theorem contractNGo_data :
    ∀ (k : Nat) (ks : Fin k → Pubkey) (fs : Fin k → Contract.Words) (acc : Contract) (db : AccountDb),
    (∀ i j : Fin k, i ≠ j → ks i ≠ ks j) → ∀ i : Fin k,
    ((DslMultiWrite.contractNGo k ks fs acc).apply db (ks i)).data = afterWrites (acc.apply db (ks i)) (fs i)
  | 0, _, _, _, _, _, i => i.elim0
  | k + 1, ks, fs, acc, db, distinct, i => by
    dsimp only [DslMultiWrite.contractNGo]
    induction i using Fin.cases with
    | zero =>
      rw [DslMultiWrite.contractNGo_other k (fun i => ks i.succ) (fun i => fs i.succ) _ db
        fun j => distinct 0 j.succ (Fin.succ_ne_zero j).symm]
      exact congrArg ChainAcct.data (words_apply_at (ks 0) Pubkey.zero (fs 0) (acc.apply db)
        (fun _ => acc.apply db (ks 0)) rfl)
    | succ i =>
      rw [contractNGo_data k (fun i => ks i.succ) (fun i => fs i.succ) _ db
        (fun a b ne => distinct a.succ b.succ fun e => ne (Fin.succ_inj.mp e)) i]
      exact congrArg (fun a => afterWrites a (fs i.succ))
        (Query.Update2.words_other (ks 0) (ks i.succ) (fs 0) (acc.apply db) (distinct i.succ 0 (Fin.succ_ne_zero i)))

private theorem contractNGo_lamports (x : Pubkey) :
    ∀ (k : Nat) (ks : Fin k → Pubkey) (fs : Fin k → Contract.Words) (acc : Contract) (db : AccountDb),
    ((DslMultiWrite.contractNGo k ks fs acc).apply db x).lamports = (acc.apply db x).lamports
  | 0, _, _, _, _ => rfl
  | k + 1, ks, fs, acc, db => by
    dsimp only [DslMultiWrite.contractNGo]
    rw [contractNGo_lamports x k]
    exact Contract.words_lamports _ _ _ _

private theorem contractN_keeps {s : Nat} {k : Nat} {ks : Fin k → Pubkey} {fs : Fin k → Contract.Words}
    {db : AccountDb} {a : ChainAcct} (distinct : ∀ i j : Fin k, i ≠ j → ks i ≠ ks j) (at_ : db key = a)
    (holds : P s a.data) (step : ∀ i, ks i = key → P s (afterWrites a (fs i))) :
    P s ((DslMultiWrite.contractN k ks fs).apply db key).data := by
  by_cases written : ∃ i, ks i = key
  · obtain ⟨i, rfl⟩ := written
    rw [DslMultiWrite.contractN, contractNGo_data k ks fs _ db distinct i]
    show P s (afterWrites (db (ks i)) (fs i))
    rw [at_]
    exact step i rfl
  · rw [DslMultiWrite.contractN_other fun i same => written ⟨i, same.symm⟩, at_]
    exact holds

namespace DslMultiWrite.VerifiedHandlerN

variable {k : Nat} {ι α β : Type} {len : UInt64}

/-- `entryKeeps` for `EntryKeepsGiven`: each step may also use `Known known x slot`. -/
theorem entryKeepsGiven {n : Nat} {known : Chain → Prop} (h : DslMultiWrite.VerifiedHandlerN k (Fin n) len α β)
  (safe : h.toUpdateN.Safe)
    (bound : h.toUpdateN.Bounded) (dupErr : UInt64)
    (step : ∀ (ms : List TxAccMeta) (sg : List Pubkey) (x : Query.Inputs (Fin n)) (slot : UInt64) (v : α) (new : β)
      (i : Fin k), Known known x slot → allowed ms sg x.ix → (ms.take n).map TxAccMeta.key = List.ofFn x.key →
      (∀ p ∈ h.specs, p.2.Sat x p.1) → h.read.eval x = .ok v → (h.compute v slot).eval = .ok new →
      x.key (h.targets i) = key → (x.acct (h.targets i)).data.size = size →
      P slot.toNat (x.acct (h.targets i)).data →
      P slot.toNat (afterWrites (x.acct (h.targets i)) (h.fields i v slot new).words))
    (fits : n < 2 ^ 64 := by decide) :
    EntryKeepsGiven known pid key size P (h.entry getClockSlot dupErr) allowed := by
  intro c ms sg ix st post kn ⟨a, get, own, sized, lam, holds⟩ ok bounds same stack now run
  obtain ⟨count, enabled, accts⟩ := h.holds_of_ok safe bound dupErr bounds same stack now run fits
  have acct : c.acctOrEmpty key = a := by simp [Chain.acctOrEmpty, get]
  have keys := keys_of_prefix (c := c) (sg := sg) (ix := ix) (pid := pid) count
  have written := accts key
  generalize inputs : Query.inputs c ms sg ix pid (prefixIndex n count) = x at enabled written keys
  have look : ∀ i, x.acct i = c.acctOrEmpty (x.key i) := by
    subst inputs
    exact fun _ => rfl
  have data : x.ix = ix := by
    subst inputs
    rfl
  change (DslMultiWrite.UpdateN.contract (fun i => x.key (h.targets i))
    (h.toUpdateN.eval x c.slot)).Enabled _ _ _ at enabled
  change (commitIx c ms sg post).accts key = if metaIsWritable ms key then
    some ((DslMultiWrite.UpdateN.contract (fun i => x.key (h.targets i))
      (h.toUpdateN.eval x c.slot)).apply c.acctOrEmpty key)
    else c.accts key at written
  cases eq : h.toUpdateN.eval x c.slot with
  | error e =>
    rw [eq] at enabled
    simp [DslMultiWrite.UpdateN.contract, Contract.Enabled] at enabled
  | ok fields =>
    rw [eq] at written
    have distinct := (safe x c.slot fields eq).1
    obtain ⟨_, v, read, new, compute, rfl⟩ := (h.toUpdateN.eval_ok x c.slot fields).mp eq
    obtain ⟨sat, _, read⟩ := (guardedRead_eval_ok_iff _ _ _ _ x v).mp read
    refine record_of_apply get own sized lam holds rfl written ?_ ?_
    · simp only [DslMultiWrite.UpdateN.contract, DslMultiWrite.contractN]
      rw [contractNGo_lamports]
      exact congrArg ChainAcct.lamports acct
    refine contractN_keeps distinct acct holds fun i target => ?_
    have old : x.acct (h.targets i) = a := by rw [look, target, acct]
    exact old ▸ step ms sg x c.slot v new i ⟨c, kn, rfl, look⟩ (data.symm ▸ ok)
      keys sat read compute target (old.symm ▸ sized)
      (old.symm ▸ holds)

/-- As `VerifiedHandler.entryKeeps`, with the question asked for each written account. -/
theorem entryKeeps {n : Nat} (h : DslMultiWrite.VerifiedHandlerN k (Fin n) len α β) (safe : h.toUpdateN.Safe)
    (bound : h.toUpdateN.Bounded) (dupErr : UInt64)
    (step : ∀ (ms : List TxAccMeta) (sg : List Pubkey) (x : Query.Inputs (Fin n)) (slot : UInt64) (v : α) (new : β)
      (i : Fin k), allowed ms sg x.ix → (ms.take n).map TxAccMeta.key = List.ofFn x.key →
      (∀ p ∈ h.specs, p.2.Sat x p.1) → h.read.eval x = .ok v → (h.compute v slot).eval = .ok new →
      x.key (h.targets i) = key → (x.acct (h.targets i)).data.size = size →
      P slot.toNat (x.acct (h.targets i)).data →
      P slot.toNat (afterWrites (x.acct (h.targets i)) (h.fields i v slot new).words))
    (fits : n < 2 ^ 64 := by decide) :
    EntryKeeps pid key size P (h.entry getClockSlot dupErr) allowed :=
  (h.entryKeepsGiven safe bound dupErr (known := fun _ => True)
    (fun ms sg x slot v new i _ => step ms sg x slot v new i) fits).entryKeeps

end DslMultiWrite.VerifiedHandlerN

namespace DslMultiWrite.VerifiedHandlerNEv

variable {k : Nat} {ι α β : Type} {len : UInt64}

/-- `entryKeeps` for `EntryKeepsGiven`: each step may also use `Known known x slot`. -/
theorem entryKeepsGiven {n : Nat} {known : Chain → Prop} (h : DslMultiWrite.VerifiedHandlerNEv k (Fin n) len α β)
  (safe : h.toUpdateNEv.Safe)
    (bound : h.toUpdateNEv.Bounded) (dupErr : UInt64)
    (step : ∀ (ms : List TxAccMeta) (sg : List Pubkey) (x : Query.Inputs (Fin n)) (slot : UInt64) (v : α) (new : β)
      (i : Fin k), Known known x slot → allowed ms sg x.ix → (ms.take n).map TxAccMeta.key = List.ofFn x.key →
      (∀ p ∈ h.specs, p.2.Sat x p.1) → h.read.eval x = .ok v → (h.compute v slot).eval = .ok new →
      x.key (h.targets i) = key → (x.acct (h.targets i)).data.size = size →
      P slot.toNat (x.acct (h.targets i)).data →
      P slot.toNat (afterWrites (x.acct (h.targets i)) (h.fields i v slot new).words))
    (fits : n < 2 ^ 64 := by decide) :
    EntryKeepsGiven known pid key size P (h.entry getClockSlot dupErr) allowed := by
  intro c ms sg ix st post kn ⟨a, get, own, sized, lam, holds⟩ ok bounds same stack now run
  obtain ⟨count, enabled, accts⟩ := h.holds_of_ok safe bound dupErr bounds same stack now run fits
  have acct : c.acctOrEmpty key = a := by simp [Chain.acctOrEmpty, get]
  have keys := keys_of_prefix (c := c) (sg := sg) (ix := ix) (pid := pid) count
  have written := accts key
  generalize inputs : Query.inputs c ms sg ix pid (prefixIndex n count) = x at enabled written keys
  have look : ∀ i, x.acct i = c.acctOrEmpty (x.key i) := by
    subst inputs
    exact fun _ => rfl
  have data : x.ix = ix := by
    subst inputs
    rfl
  change (DslMultiWrite.UpdateN.contract (fun i => x.key (h.targets i))
    (h.toUpdateNEv.evalWords x c.slot)).Enabled _ _ _ at enabled
  change (commitIx c ms sg post).accts key = if metaIsWritable ms key then
    some ((DslMultiWrite.UpdateN.contract (fun i => x.key (h.targets i))
      (h.toUpdateNEv.evalWords x c.slot)).apply c.acctOrEmpty key)
    else c.accts key at written
  cases eq : h.toUpdateNEv.eval x c.slot with
  | error e =>
    rw [show h.toUpdateNEv.evalWords x c.slot = .error e by simp only [DslMultiWrite.UpdateNEv.evalWords, eq]]
      at enabled
    simp [DslMultiWrite.UpdateN.contract, Contract.Enabled] at enabled
  | ok result =>
    obtain ⟨fields, event⟩ := result
    rw [show h.toUpdateNEv.evalWords x c.slot = .ok fields by simp only [DslMultiWrite.UpdateNEv.evalWords, eq]]
      at written
    have distinct := (safe x c.slot fields event eq).1
    obtain ⟨_, v, read, new, compute, rfl, _⟩ := (h.toUpdateNEv.eval_ok_iff x c.slot fields event).mp eq
    obtain ⟨sat, _, read⟩ := (guardedRead_eval_ok_iff _ _ _ _ x v).mp read
    refine record_of_apply get own sized lam holds rfl written ?_ ?_
    · simp only [DslMultiWrite.UpdateN.contract, DslMultiWrite.contractN]
      rw [contractNGo_lamports]
      exact congrArg ChainAcct.lamports acct
    refine contractN_keeps distinct acct holds fun i target => ?_
    have old : x.acct (h.targets i) = a := by rw [look, target, acct]
    exact old ▸ step ms sg x c.slot v new i ⟨c, kn, rfl, look⟩ (data.symm ▸ ok)
      keys sat read compute target (old.symm ▸ sized)
      (old.symm ▸ holds)

/-- As `VerifiedHandler.entryKeeps`, with the question asked for each written account. -/
theorem entryKeeps {n : Nat} (h : DslMultiWrite.VerifiedHandlerNEv k (Fin n) len α β) (safe : h.toUpdateNEv.Safe)
    (bound : h.toUpdateNEv.Bounded) (dupErr : UInt64)
    (step : ∀ (ms : List TxAccMeta) (sg : List Pubkey) (x : Query.Inputs (Fin n)) (slot : UInt64) (v : α) (new : β)
      (i : Fin k), allowed ms sg x.ix → (ms.take n).map TxAccMeta.key = List.ofFn x.key →
      (∀ p ∈ h.specs, p.2.Sat x p.1) → h.read.eval x = .ok v → (h.compute v slot).eval = .ok new →
      x.key (h.targets i) = key → (x.acct (h.targets i)).data.size = size →
      P slot.toNat (x.acct (h.targets i)).data →
      P slot.toNat (afterWrites (x.acct (h.targets i)) (h.fields i v slot new).words))
    (fits : n < 2 ^ 64 := by decide) :
    EntryKeeps pid key size P (h.entry getClockSlot dupErr) allowed :=
  (h.entryKeepsGiven safe bound dupErr (known := fun _ => True)
    (fun ms sg x slot v new i _ => step ms sg x slot v new i) fits).entryKeeps

end DslMultiWrite.VerifiedHandlerNEv

end LeanSVM.Verify
